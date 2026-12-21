/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.CoefficientScale

/-! # Local energy of the frozen flux error -/

@[expose] public section
noncomputable section
open MeasureTheory Metric EllipticPdes.Extension
open scoped NNReal
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- Freeze the actual chart flux and remove the constant vector coming
from the reference gradient. For steps of size at most r the quotient
energy enters with a factor r². The integration set may be a half-ball. -/
theorem chart_error_energy (c : CkChart (d + 1) 3) (hc : c.dir = 0)
    {K : Set E} (hk : IsCompact K) :
    let A := shearMatrix 0 c.graph
    ∃ L : ℝ≥0, ∀ (z : E) (r : ℝ), ball z r ⊆ K →
      ∀ (k : Fin d) (h : ℝ), |h| ≤ r →
      ∀ (g : Fin (d + 1) → E → ℝ) (b : Fin (d + 1) → ℝ) (j : Fin (d + 1)),
      let v := hshift k.succ h
      let G := fun x i => shearGrad 0 c.graph g i x
      let Q := fun x => ∑ i, |(G (x + v) i - G x i) / h|
      let O := fun x => ∑ i, |G x i - b i|
      let B := ∑ i, |b i|
      let F := chartFlux c.graph g j
      let D := fun x => (F (x + v) - F x) / h -
        (∑ i, A z i j * ((G (x + v) i - G x i) / h)) -
        (∑ i, (A (z + v) i j - A z i j) / h * b i)
      (∀ y ∈ ball z r, y + v ∈ K) →
      ∀ U : Set E, MeasurableSet U → U ⊆ ball z r →
      MemLp Q 2 (volume.restrict U) → MemLp O 2 (volume.restrict U) →
      AEStronglyMeasurable D (volume.restrict U) →
      MemLp D 2 (volume.restrict U) ∧
      (∫ x in U, D x ^ 2) ≤ 3 * (L : ℝ) ^ 2 *
        (4 * r ^ 2 * (∫ x in U, Q x ^ 2) + (∫ x in U, O x ^ 2) +
          r ^ 2 * B ^ 2 * volume.real U) := by
  intro A
  have hs := chart_scale c hk
  rw [hc] at hs
  obtain ⟨L, hl⟩ := hs
  refine ⟨L, ?_⟩
  intro z r hr k h hh g b j v G Q O B F D hv U hu hu' hq ho hd
  let μ := volume.restrict U
  have ht : volume U < ⊤ := (measure_mono hu').trans_lt measure_ball_lt_top
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using ht⟩
  have he : ∀ᵐ x ∂μ, |D x| ≤ (L : ℝ) * (2 * r * Q x + O x + r * B) := by
    filter_upwards [ae_restrict_mem hu] with x hx
    refine (frozen_flux_remainder (A := A) (x := x) (z := z) (v := v)
      (h := h) (r := r) (L := L) j G b (fun i => hl z r hr k h hv x (hu' hx) i j)).trans ?_
    change (L : ℝ) * (r + |h|) * Q x + L * O x + L * r * B ≤ _
    have hp : 0 ≤ Q x := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith [mul_nonneg (mul_nonneg L.coe_nonneg (sub_nonneg.mpr hh)) hp]
  have hm : MemLp D 2 μ :=
    (((hq.const_mul (2 * r)).add ho |>.add (memLp_const (r * B) (μ := μ))).const_mul
      (L : ℝ)).mono hd (by
        filter_upwards [he] with x hx
        exact hx.trans (le_abs_self _))
  refine ⟨hm, ?_⟩
  have hi := ((hq.integrable_sq.const_mul (4 * r ^ 2)).add ho.integrable_sq).add
    (integrable_const (μ := μ) (r ^ 2 * B ^ 2))
  refine (integral_mono_ae hm.integrable_sq (hi.const_mul (3 * (L : ℝ) ^ 2)) ?_).trans ?_
  · filter_upwards [he] with x hx
    simp only [Pi.add_apply]
    have hh' := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hh'
    refine hh'.trans ?_
    rw [mul_pow]
    have ha : (2 * r * Q x + O x + r * B) ^ 2 ≤
        3 * (4 * r ^ 2 * Q x ^ 2 + O x ^ 2 + r ^ 2 * B ^ 2) := by
      linarith [sq_nonneg (2 * r * Q x - O x), sq_nonneg (2 * r * Q x - r * B),
        sq_nonneg (O x - r * B)]
    exact (mul_le_mul_of_nonneg_left ha (sq_nonneg (L : ℝ))).trans_eq (by ring)
  · simp only [Pi.add_apply, μ]
    have hab : Integrable (fun x => 4 * r ^ 2 * Q x ^ 2 + O x ^ 2) μ :=
      (hq.integrable_sq.const_mul _).add ho.integrable_sq
    rw [integral_const_mul, integral_add hab
      (integrable_const (μ := μ) _), integral_add (hq.integrable_sq.const_mul _) ho.integrable_sq,
      integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (volume.real U)]

end EllipticPdes.Regularity
