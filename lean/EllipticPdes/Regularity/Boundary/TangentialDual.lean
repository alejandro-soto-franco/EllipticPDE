/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.TangentialEquation
public import EllipticPdes.Regularity.DiffQuotientBound

/-! # A local dual estimate for the tangential flux difference -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticPdes.Sobolev Metric
open scoped RealInnerProductSpace
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- The dual estimate needs only containment of the test and its translate. -/
theorem flux_dual_on {U V : Set E} (k : Fin (d+1)) (h c : ℝ)
    (hsub : U ⊆ V) (hshifted : ∀ x ∈ U, x + hshift k h ∈ V)
    {F : Fin (d + 1) → E → ℝ} {f : E → ℝ}
    (hw : ∀ ψ, IsTestFn V ψ →
      ∫ x, ∑ i, F i x * partialD i ψ x = ∫ x, f x * ψ x)
    (hf : MemLp (V.indicator (fun x => f x - c)) 2 volume)
    {φ : E → ℝ} (hφ : IsTestFn U φ) :
    |((∫ x, ∑ i, F i (x + hshift k h) * partialD i φ x) -
      (∫ x, ∑ i, F i x * partialD i φ x)) / h| ≤
      ‖hf.toLp _‖ * ‖((hφ.continuous_partialD k).memLp_of_hasCompactSupport
        (μ := volume) (p := 2) (hφ.hasCompactSupport_partialD k)).toLp _‖ := by
  let v := hshift k h
  have hsmall : IsTestFn V φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hsub⟩
  rw [flux_translate_on hshifted hw hφ, hw _ hsmall]
  let z := hf.toLp _
  have hm : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hd : MemLp (partialD k φ) 2 volume :=
    (hφ.continuous_partialD k).memLp_of_hasCompactSupport
      (hφ.hasCompactSupport_partialD k)
  have hi : Integrable (fun x => f x * φ x) volume := by
    have he := (hf.integrable_mul hm).add (hφ.1.continuous.integrable_of_hasCompactSupport
      hφ.2.1 |>.const_mul c)
    refine he.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, Pi.add_apply]
    by_cases hx : φ x = 0
    · simp [hx]
    rw [Set.indicator_of_mem (hsmall.2.2 (subset_tsupport _ hx))]
    ring
  have hj : Integrable (fun x => f (x + v) * φ x) volume := by
    have he := ((hf.comp_measurePreserving (measurePreserving_add_right volume v)).integrable_mul
      hm).add ((hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1).const_mul c)
    refine he.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply]
    by_cases hx : φ x = 0
    · simp [hx]
    have hx' : x + v ∈ V :=
      hshifted x (hφ.2.2 (subset_tsupport _ hx))
    rw [Set.indicator_of_mem hx']
    ring
  have he : ((∫ x, f (x + v) * φ x) - ∫ x, f x * φ x) / h =
      ⟪diffQuot k h z, hm.toLp φ⟫ := by
    rw [← integral_sub hj hi, ← integral_div, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_diffQuot k h z, hm.coeFn_toLp, hf.coeFn_toLp,
      (measurePreserving_add_right volume v).quasiMeasurePreserving.ae_eq_comp
        hf.coeFn_toLp] with x hx hφx hz hz'
    rw [RCLike.inner_apply, conj_trivial, hx, hφx]
    by_cases h0 : φ x = 0
    · simp [h0]
    have hx' : x + v ∈ V :=
      hshifted x (hφ.2.2 (subset_tsupport _ h0))
    change z (x + v) = _ at hz'
    change z x = _ at hz
    rw [hz', hz, Function.comp_apply, Set.indicator_of_mem hx',
      Set.indicator_of_mem (hsmall.2.2 (subset_tsupport _ h0))]
    ring
  rw [he, diffQuot_inner_adjoint, abs_neg]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (norm_diffQuot_le_of_contDiff _ _ _ hφ.1 hφ.2.1 hm hd) (norm_nonneg z))

/-- Test the translated equation against a compactly supported function
in the smaller half-ball. Subtracting a constant before extending the
forcing by zero makes the estimate sensitive to its local oscillation. -/
theorem tangential_flux_dual {r R : ℝ} (k : Fin d) (h c : ℝ)
    (hr : r + ‖hshift k.succ h‖ ≤ R)
    {F : Fin (d + 1) → E → ℝ} {f : E → ℝ}
    (hw : ∀ ψ, IsTestFn (halfBall d R) ψ →
      ∫ x, ∑ i, F i x * partialD i ψ x = ∫ x, f x * ψ x)
    (hf : MemLp ((halfBall d R).indicator (fun x => f x - c)) 2 volume)
    {φ : E → ℝ} (hφ : IsTestFn (halfBall d r) φ) :
    |((∫ x, ∑ i, F i (x + hshift k.succ h) * partialD i φ x) -
      (∫ x, ∑ i, F i x * partialD i φ x)) / h| ≤
      ‖hf.toLp _‖ * ‖((hφ.continuous_partialD k.succ).memLp_of_hasCompactSupport
        (μ := volume) (p := 2) (hφ.hasCompactSupport_partialD k.succ)).toLp _‖ := by
  apply flux_dual_on k.succ h c _ _ hw hf hφ
  · intro x hx
    exact ⟨ball_subset_ball ((le_add_of_nonneg_right (norm_nonneg _)).trans hr) hx.1, hx.2⟩
  · intro x hx
    refine ⟨mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt ?_), ?_⟩
    · linarith [mem_ball_zero_iff.mp hx.1]
    · have hz : hshift k.succ h 0 = 0 := by simp [hshift, PiLp.smul_apply]
      simpa [PiLp.add_apply, hz] using hx.2

open EllipticPdes.Extension

/-- On a graph patch the dual norm costs at most the forcing oscillation
times the square root of the patch volume, uniformly in the shift.
For Hölder forcing one may take B equal to the Hölder constant times
the radius raised to the Hölder exponent in flattened coordinates. -/
theorem chart_flux_dual {r R : ℝ} (k : Fin d) (h c : ℝ)
    (hr : r + ‖hshift k.succ h‖ ≤ R)
    {Ω : Set E} {γ : E → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hind : IndepCoord 0 γ) (hpatch : halfBall d R ⊆ shear 0 γ ⁻¹' Ω)
    {g : Fin (d + 1) → E → ℝ} {f : E → ℝ}
    (hw : ∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x in Ω, ∑ i, g i x * partialD i ψ x = ∫ x in Ω, f x * ψ x)
    (hf : AEStronglyMeasurable (f ∘ shear 0 γ) volume)
    {B : ℝ} (hb : 0 ≤ B) (ho : ∀ x ∈ halfBall d R, |f (shear 0 γ x) - c| ≤ B)
    {φ : E → ℝ} (hφ : IsTestFn (halfBall d r) φ) :
    |((∫ x, ∑ i, chartFlux γ g i (x + hshift k.succ h) * partialD i φ x) -
      (∫ x, ∑ i, chartFlux γ g i x * partialD i φ x)) / h| ≤
      B * Real.sqrt (volume.real (halfBall d R)) *
      ‖((hφ.continuous_partialD k.succ).memLp_of_hasCompactSupport
        (μ := volume) (p := 2) (hφ.hasCompactSupport_partialD k.succ)).toLp _‖ := by
  have hs := measurableSet_halfBall d R
  have ht : volume (halfBall d R) ≠ ⊤ :=
    (measure_mono (show halfBall d R ⊆ ball (0 : E) R from Set.inter_subset_left)
      |>.trans_lt measure_ball_lt_top).ne
  have hB := memLp_indicator_const 2 hs.nullMeasurableSet B (Or.inr ht)
  have hm : MemLp ((halfBall d R).indicator (fun x => (f ∘ shear 0 γ) x - c)) 2 volume := by
    apply hB.mono ((hf.sub aestronglyMeasurable_const).indicator hs)
    filter_upwards with x
    by_cases hx : x ∈ halfBall d R
    · simpa [hx, Real.norm_eq_abs, abs_of_nonneg hb] using ho x hx
    · simp [hx]
  refine (tangential_flux_dual k h c hr (chart_flux_weak hγ hind hpatch hw) hm hφ).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hn : ‖hm.toLp _‖ ≤ 1 * ‖hB.toLp _‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hm.coeFn_toLp, hB.coeFn_toLp] with x hx hy
    rw [hx, hy, one_mul]
    by_cases hz : x ∈ halfBall d R
    · simpa [hz, Real.norm_eq_abs, abs_of_nonneg hb] using ho x hz
    · simp [hz]
  rw [one_mul, Lp.norm_toLp _ hB, eLpNorm_indicator_const hs.nullMeasurableSet
    (by norm_num) (by norm_num), ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg hb] at hn
  simpa [Real.sqrt_eq_rpow, Measure.real] using hn

end EllipticPdes.Regularity
