/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.TangentialEquation

/-! # Coefficient freezing for tangential difference quotients -/

@[expose] public section
noncomputable section
open Metric EllipticPdes.Extension
open scoped NNReal
namespace EllipticPdes.Regularity

/-- Apply the mean value theorem to the increment itself. Its derivative
costs one factor of the translation length, cancelling the denominator. -/
theorem increment_lipschitz {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : X → Y}
    (hd : Differentiable ℝ A) {K : Set X} {L : ℝ≥0}
    (hl : LipschitzOnWith L (fderiv ℝ A) K)
    {U : Set X} (hu : Convex ℝ U) (hk : U ⊆ K)
    {v : X} (hv : ∀ y ∈ U, y + v ∈ K) {x z : X} (hx : x ∈ U) (hz : z ∈ U) :
    ‖(A (x + v) - A x) - (A (z + v) - A z)‖ ≤ L * ‖v‖ * ‖x - z‖ := by
  let F := fun y => A (y + v) - A y
  have hf (y : X) : HasFDerivAt F (fderiv ℝ A (y + v) - fderiv ℝ A y) y :=
    ((hd (y + v)).hasFDerivAt.comp y ((hasFDerivAt_id y).add_const v)).sub
      (hd y).hasFDerivAt
  refine hu.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hf y).differentiableAt) (fun y hy => ?_) hz hx
  rw [(hf y).fderiv, ← dist_eq_norm]
  simpa using hl.dist_le_mul _ (hv y hy) _ (hk hy)

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))
local notation "Mat" => Fin (d + 1) → Fin (d + 1) → ℝ

/-- Each matrix entry and each difference quotient freezes to its
centre value with error at most Lr on a ball of radius r. -/
theorem chart_scale (c : CkChart (d + 1) 3) {K : Set E} (hk : IsCompact K) :
    let A := shearMatrix c.dir c.graph
    ∃ L : ℝ≥0, ∀ (z : E) (r : ℝ), ball z r ⊆ K →
      ∀ (k : Fin d) (h : ℝ), (∀ y ∈ ball z r, y + hshift k.succ h ∈ K) →
      ∀ x ∈ ball z r, ∀ i j,
        let v := hshift k.succ h
        |A (x + v) i j - A z i j| ≤ L * (r + |h|) ∧
        |(A (x + v) i j - A x i j) / h| ≤ L ∧
        |(A (x + v) i j - A x i j) / h -
          (A (z + v) i j - A z i j) / h| ≤ L * r := by
  intro A
  obtain ⟨L, ha, hl⟩ := shearMatrix_lipschitz c hk
  refine ⟨L, ?_⟩
  intro z r hb k h hs x hx i j v
  have hr := dist_nonneg.trans_lt (mem_ball.mp hx)
  have hz : z ∈ ball z r := mem_ball_self hr
  have hv : ‖v‖ = |h| := by simp [v, hshift, norm_smul]
  have entry (D : Mat) : |D i j| ≤ ‖D‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (D i) j).trans (norm_le_pi_norm D i)
  have he (y w : E) (hy : y ∈ K) (hw : w ∈ K) :
      |A y i j - A w i j| ≤ L * dist y w := by
    refine (entry (A y - A w)).trans ?_
    rw [← dist_eq_norm]
    exact ha.dist_le_mul _ hy _ hw
  refine ⟨(he _ _ (hs x hx) (hb hz)).trans ?_, ?_, ?_⟩
  · have hdist := dist_triangle (x + v) x z
    rw [dist_self_add_left, hv] at hdist
    exact mul_le_mul_of_nonneg_left (by linarith [mem_ball.mp hx]) L.coe_nonneg
  · by_cases h0 : h = 0
    · simp [h0]
    rw [abs_div, div_le_iff₀ (abs_pos.mpr h0)]
    have hh := he (x + v) x (hs x hx) (hb hx)
    rwa [dist_self_add_left, hv] at hh
  · by_cases h0 : h = 0
    · simpa [h0] using mul_nonneg L.coe_nonneg hr.le
    rw [← sub_div, abs_div, div_le_iff₀ (abs_pos.mpr h0)]
    have ht := increment_lipschitz ((shearMatrix_smooth c).differentiable (by norm_num))
      hl (convex_ball z r) hb hs hx hz
    refine (entry ((A (x + v) - A x) - (A (z + v) - A z))).trans (ht.trans ?_)
    rw [hv, ← dist_eq_norm, mul_right_comm]
    gcongr
    exact (mem_ball.mp hx).le

/-- After freezing the principal matrix, subtract the constant flux
given by the coefficient quotient at the centre times a reference
gradient. This leaves only small coefficient terms and gradient
oscillation. The reference can be the patch average. -/
theorem frozen_flux_remainder {A : E → Mat} {x z v : E} {h r L : ℝ}
    (j : Fin (d + 1)) (G : E → Fin (d + 1) → ℝ) (b : Fin (d + 1) → ℝ)
    (ha : ∀ i, |A (x + v) i j - A z i j| ≤ L * (r + |h|) ∧
      |(A (x + v) i j - A x i j) / h| ≤ L ∧
      |(A (x + v) i j - A x i j) / h - (A (z + v) i j - A z i j) / h| ≤ L * r) :
    |((∑ i, A (x + v) i j * G (x + v) i) - (∑ i, A x i j * G x i)) / h -
      (∑ i, A z i j * ((G (x + v) i - G x i) / h)) -
      (∑ i, (A (z + v) i j - A z i j) / h * b i)| ≤
      L * (r + |h|) * (∑ i, |(G (x + v) i - G x i) / h|) +
      L * (∑ i, |G x i - b i|) + L * r * (∑ i, |b i|) := by
  simp only [← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨h₁, h₂, h₃⟩ := ha i
  let a := (A (x + v) i j - A z i j) * ((G (x + v) i - G x i) / h)
  let e := (A (x + v) i j - A x i j) / h * (G x i - b i)
  let f := ((A (x + v) i j - A x i j) / h - (A (z + v) i j - A z i j) / h) * b i
  have he : (A (x + v) i j * G (x + v) i - A x i j * G x i) / h -
      A z i j * ((G (x + v) i - G x i) / h) - (A (z + v) i j - A z i j) / h * b i =
      a + e + f := by unfold a e f; ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ?_ ?_)) ?_)
  · unfold a
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
  · unfold e
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)
  · unfold f
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h₃ (abs_nonneg _)

end EllipticPdes.Regularity
