/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.Localisation
public import EllipticPdes.Regularity.Boundary.HalfBall

/-! # Physical energy in a normalised chart -/

@[expose] public section
noncomputable section
open MeasureTheory Metric EllipticPdes.Sobolev EllipticPdes.Extension
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

open scoped NNReal

/-- Each tangential slope squared is a summand of the normal diagonal
entry of the coefficient matrix. The normal slope vanishes. -/
theorem slope_sq_bound {γ : E → ℝ} (hd : Differentiable ℝ γ) (hi : IndepCoord 0 γ)
    {ρ : ℝ} {L : ℝ≥0} (hl : LipschitzOnWith L (shearMatrix 0 γ) (closedBall 0 ρ))
    (hn : shearMatrix 0 γ 0 0 0 = 1) (x : E) (hx : x ∈ ball 0 ρ) (i : Fin (d+1)) :
    (partialD i γ x)^2 ≤ 1 + L * ρ := by
  have hr := dist_nonneg.trans_lt (mem_ball.mp hx)
  by_cases h : i = 0
  · rw [h, partialD_eq_zero_of_indepCoord hd hi, zero_pow (by decide)]
    positivity
  let A := shearMatrix 0 γ
  have hm : |A x 0 0 - A 0 0 0| ≤ L * ρ := by
    have he := hl.dist_le_mul x (ball_subset_closedBall hx) 0 (mem_closedBall_self hr.le)
    rw [dist_eq_norm] at he
    rw [← Real.norm_eq_abs]
    exact ((norm_le_pi_norm ((A x - A 0) 0) 0).trans (norm_le_pi_norm (A x - A 0) 0)).trans
      (he.trans (mul_le_mul_of_nonneg_left (mem_ball.mp hx).le L.coe_nonneg))
  have ha : A x 0 0 ≤ 1 + L * ρ := by
    change A 0 0 0 = 1 at hn
    linarith [(le_abs_self _).trans hm]
  refine le_trans ?_ ha
  let b := fun k => (if k = (0 : Fin (d+1)) then (1 : ℝ) else 0) - partialD k γ x
  have hs := Finset.single_le_sum (f := fun k => b k ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  simpa [b, h, A, shearMatrix, sq] using hs

/-- Bound each transformed component by the physical component energies
without a separate estimate on the derivatives of the graph. -/
theorem physical_energy {γ : E → ℝ} (hd : Differentiable ℝ γ) (hi : IndepCoord 0 γ)
    {ρ : ℝ} {L : ℝ≥0} (hl : LipschitzOnWith L (shearMatrix 0 γ) (closedBall 0 ρ))
    (hn : shearMatrix 0 γ 0 0 0 = 1) (hr : 0 < ρ)
    {Ω : Set E} (hp : halfBall d (ρ/2) ⊆ shear 0 γ ⁻¹' Ω)
    {g : Fin (d+1) → E → ℝ} (hg : ∀ i, MemLp (g i) 2 (volume.restrict Ω))
    {H : ℝ} (he : ∀ i, (∫ y in Ω, (g i y)^2) ≤ H) (i : Fin (d+1)) :
    (∫ x in halfBall d (ρ/2), (shearGrad 0 γ g i x)^2) ≤ 2 * (H + (1 + L * ρ) * H) := by
  let S := shear 0 γ
  let U := S ⁻¹' Ω
  let K := 1 + (L : ℝ) * ρ
  have hk : 0 ≤ K := by unfold K; positivity
  let f := fun k x => (g k (S x))^2
  have hm := measurePreserving_shear hd hi
  have emb := measurableEmbedding_shear hd.continuous hi
  have hf (k) : IntegrableOn (f k) U volume :=
    ((hm.restrict_preimage_emb emb Ω).integrable_comp (hg k).integrable_sq.1).mpr
      (hg k).integrable_sq
  have hb (k) : (∫ x in U, f k x) ≤ H :=
    (hm.setIntegral_preimage_emb emb (fun y => (g k y)^2) Ω).le.trans (he k)
  have ht := ((hf i).add ((hf 0).const_mul K)).const_mul (2 : ℝ)
  have hu := setIntegral_mono_set ht (Filter.Eventually.of_forall fun x =>
    show 0 ≤ 2 * (f i x + K * f 0 x) from by unfold f; positivity) hp.eventuallyLE
  refine le_trans ?_ (hu.trans ?_)
  · apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (ht.mono_measure (Measure.restrict_mono hp le_rfl))
    filter_upwards [ae_restrict_mem (measurableSet_halfBall d _)] with x hx
    have hz := slope_sq_bound hd hi hl hn x (ball_subset_ball (half_le_self hr.le) hx.1) i
    change (g i (S x) + g 0 (S x) * partialD i γ x)^2 ≤ 2 * (f i x + K * f 0 x)
    unfold f K
    nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg (g 0 (S x))),
      sq_nonneg (g i (S x) - g 0 (S x) * partialD i γ x)]
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (hf i) ((hf 0).const_mul K), integral_const_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hb i)
      (mul_le_mul_of_nonneg_left (hb 0) hk)) (by norm_num)

end EllipticPdes.Regularity
