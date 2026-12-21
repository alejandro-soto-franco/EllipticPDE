/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Dyadic

/-! # Global energy and local cancellation in the dyadic decomposition -/

@[expose] public section
noncomputable section
open MeasureTheory Set EllipticPdes.Analysis.FrechetKolmogorov
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Replace the input on each stopping cube by its mean. The good
part is globally bounded and has quadratic energy at most the
threshold times the parent volume ratio times the input mass. -/
theorem dyadic_good_part (hd : 0 < d) {f : E → ℝ} (hc : Continuous f)
    (hf : Integrable f volume) {t : ℝ} (ht : 0 < t) :
    ∃ T ⊆ dyadicGrid d, T.Countable ∧ T.PairwiseDisjoint id ∧
    ∃ g : E → ℝ, Measurable g ∧ MemLp g 2 volume ∧
      (∀ x, |g x| ≤ 2 ^ d * t) ∧ (∀ x ∉ ⋃₀ T, g x = f x) ∧
      (∫ x, g x ^ 2) ≤ 2 ^ d * t * (∫ x, |f x|) ∧
      ∀ a ∈ T, t * volume.real a < ∫ x in a, |f x| ∧
        (∫ x in a, f x - g x) = 0 ∧
        (∫ x in a, |f x - g x|) ≤ 2 * ∫ x in a, |f x| := by
  obtain ⟨T, hsub, hcount, hdis, hout, hmass⟩ := dyadic_stopping hd hc hf ht
  have : Countable T := hcount.to_subtype
  let A := fun a : T => a.val
  have hm (a : T) : MeasurableSet (A a) := by
    obtain ⟨p, hp⟩ := hsub a.property
    unfold A
    rw [← hp]
    exact measurableSet_cube _ _
  have hv (a : T) : 0 < volume.real (A a) := by
    obtain ⟨p, hp⟩ := hsub a.property
    unfold A
    rw [← hp, volume_real_cube (by positivity)]
    positivity
  have hd' : Pairwise (Function.onFun Disjoint A) :=
    fun a b hn => hdis a.property b.property (fun he => hn (Subtype.ext he))
  let M := 2 ^ d * t
  have hp : 0 < M := by unfold M; positivity
  choose c hb he hi hz hl using fun a : T =>
    split_cell (hv a) hf.integrableOn (M := M) (hmass _ a.property).2
  let U := ⋃ a, A a
  have hu : MeasurableSet U := MeasurableSet.iUnion hm
  have hu' : U = ⋃₀ T := by ext; simp [U, A]
  let g := fun x => Uᶜ.indicator f x + ∑' a, (A a).indicator (fun _ => c a) x
  have hg : Measurable g := (hc.measurable.indicator hu.compl).add
    (Measurable.tsum fun a => measurable_const.indicator (hm a))
  have hcell (a : T) {x} (hx : x ∈ A a) : g x = c a := by
    have hx' : x ∈ U := mem_iUnion.mpr ⟨a, hx⟩
    unfold g
    rw [indicator_of_notMem (notMem_compl_iff.mpr hx'), zero_add, tsum_eq_single a,
      indicator_of_mem hx]
    exact fun b hn => indicator_of_notMem (fun h => disjoint_left.mp (hd' hn) h hx) _
  have hoff (x) (hx : x ∉ U) : g x = f x := by
    have h (a : T) : x ∉ A a := fun h' => hx (mem_iUnion.mpr ⟨a,h'⟩)
    simp [g, hx, h]
  have hbound (x) : |g x| ≤ M := by
    by_cases hx : x ∈ U
    · obtain ⟨a, ha⟩ := mem_iUnion.mp hx
      rw [hcell a ha]
      exact hb a
    rw [hoff x hx]
    exact (hout x (hu' ▸ hx)).trans (le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num)))
  have hright := hf.abs.const_mul M
  have hn : ∀ᵐ x ∂volume, 0 ≤ M * |f x| :=
    Filter.Eventually.of_forall fun _ => mul_nonneg hp.le (abs_nonneg _)
  have hsq : ∀ᵐ x ∂volume, 0 ≤ g x ^ 2 := Filter.Eventually.of_forall fun _ => sq_nonneg _
  have hle : (∫⁻ x, ENNReal.ofReal (g x ^ 2)) ≤ ∫⁻ x, ENNReal.ofReal (M * |f x|) := by
    rw [← lintegral_add_compl _ hu, ← lintegral_add_compl (fun x => ENNReal.ofReal (M * |f x|)) hu]
    apply add_le_add
    · unfold U
      rw [lintegral_iUnion hm hd', lintegral_iUnion hm hd']
      apply ENNReal.tsum_le_tsum
      intro a
      have ht' : volume (A a) ≠ ⊤ := by
        intro h
        simpa [Measure.real, h] using hv a
      have hcon : (fun x => ENNReal.ofReal (g x ^ 2)) =ᵐ[volume.restrict (A a)]
          (fun _ => ENNReal.ofReal (c a ^ 2)) := by
        filter_upwards [ae_restrict_mem (hm a)] with x hx
        rw [hcell a hx]
      rw [lintegral_congr_ae hcon, ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_const (C := c a ^ 2) ht') (Filter.Eventually.of_forall fun _ => sq_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hright.integrableOn (ae_restrict_of_ae hn),
        integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (he a)
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hu.compl] with x hx
      apply ENNReal.ofReal_le_ofReal
      rw [← sq_abs, sq, ← hoff x hx]
      exact mul_le_mul_of_nonneg_right (hbound x) (abs_nonneg _)
  have hgi : Integrable (fun x => g x ^ 2) volume :=
    ⟨(hg.pow_const _).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hsq).mpr
      (hle.trans_lt ((hasFiniteIntegral_iff_ofReal hn).mp hright.2))⟩
  refine ⟨T, hsub, hcount, hdis, g, hg, (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    hgi, hbound, hu' ▸ hoff, ?_, ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal hgi hsq,
      ← ofReal_integral_eq_lintegral_ofReal hright hn, integral_const_mul] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  · intro a ha
    let b : T := ⟨a, ha⟩
    have h : ∀ᵐ x ∂volume.restrict a, g x = c b := by
      filter_upwards [ae_restrict_mem (hm b)] with x hx
      exact hcell b hx
    refine ⟨(hmass a ha).1, (integral_congr_ae ?_).trans (hz b),
      le_trans (le_of_eq (integral_congr_ae ?_)) (hl b)⟩
    all_goals filter_upwards [h] with x hx; simp [hx]

end EllipticPdes.Regularity
