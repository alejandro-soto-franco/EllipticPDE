/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.Layercake

/-! # Distribution estimates between weak L¹ and strong L² -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace EllipticPdes.Regularity

/-- Weighted contributions of the large and small values at level t. -/
def splitWeight (p a t : ℝ) : ℝ≥0∞ :=
  (Iic a).indicator (fun s => ENNReal.ofReal (a * s ^ (p - 2))) t +
  (Ioi a).indicator (fun s => ENNReal.ofReal (a ^ 2 * s ^ (p - 3))) t

theorem split_integral {a p : ℝ} (ha : 0 ≤ a) (hp : 1 < p) (hq : p < 2) :
    (∫⁻ t in Ioi (0 : ℝ), splitWeight p a t) =
      ENNReal.ofReal ((1 / (p - 1) + 1 / (2 - p)) * a ^ p) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [splitWeight, Real.zero_rpow (show p ≠ 0 by linarith)]
  have hi : IntegrableOn (fun s : ℝ => s ^ (p - 2)) (Ioc 0 a) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hj := integrableOn_Ioi_rpow_of_lt (show p - 3 < -1 by linarith) ha
  unfold splitWeight
  rw [lintegral_add_left (Measurable.indicator (by fun_prop) measurableSet_Iic),
    setLIntegral_indicator measurableSet_Iic, setLIntegral_indicator measurableSet_Ioi,
    inter_eq_self_of_subset_left (Ioi_subset_Ioi ha.le : Ioi a ⊆ Ioi 0),
    show Iic a ∩ Ioi 0 = Ioc 0 a by ext; simp [and_comm],
    ← ofReal_integral_eq_lintegral_ofReal (hi.const_mul a) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have := ht.1
      positivity),
    ← ofReal_integral_eq_lintegral_ofReal (hj.const_mul (a ^ 2)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have := ha.trans ht
      positivity),
    integral_const_mul, integral_const_mul, ← intervalIntegral.integral_of_le ha.le,
    integral_rpow (Or.inl (by linarith)), integral_Ioi_rpow_of_lt (by linarith) ha,
    Real.zero_rpow (by linarith : p - 2 + 1 ≠ 0), sub_zero]
  have h₁ : a * (a ^ (p - 2 + 1) / (p - 2 + 1)) = 1 / (p - 1) * a ^ p := by
    rw [← mul_div_assoc, mul_comm a, ← Real.rpow_add_one ha.ne', show p - 2 + 1 + 1 = p by ring]
    ring_nf
  have h₂ : a ^ 2 * (-a ^ (p - 3 + 1) / (p - 3 + 1)) = 1 / (2 - p) * a ^ p := by
    rw [← mul_div_assoc, mul_neg, ← Real.rpow_natCast a 2, ← Real.rpow_add ha,
      show (2 : ℕ) + (p - 3 + 1) = p by push_cast; ring,
      show p - 3 + 1 = -(2 - p) by ring, neg_div_neg_eq]
    ring
  have hl : 0 < p - 1 := by linarith
  have hu : 0 < 2 - p := by linarith
  rw [h₁, h₂, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Integrate the weighted tail inequality. The same proof works for
arbitrary sigma-finite measure spaces, including infinite volume. -/
theorem interpolate_split {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {f g : X → ℝ} (hf : Measurable f) (hg : AEMeasurable g μ)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    {p : ℝ} (hp : 1 < p) (hq : p < 2) {K : ℝ≥0∞}
    (h : ∀ t : ℝ, 0 < t → μ {x | t < g x} * ENNReal.ofReal (t ^ (p - 1)) ≤
      K * ∫⁻ x, splitWeight p (f x) t ∂μ) :
    (∫⁻ x, ENNReal.ofReal (g x ^ p / p) ∂μ) ≤
      K * (ENNReal.ofReal (1 / (p - 1) + 1 / (2 - p)) *
        ∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ) := by
  have hw : Measurable (Function.uncurry (fun t x => splitWeight p (f x) t)) := by
    simp only [splitWeight, indicator, mem_Iic, mem_Ioi]
    apply Measurable.add
    · exact Measurable.ite (measurableSet_le measurable_fst (hf.comp measurable_snd))
        (by fun_prop) measurable_const
    · exact Measurable.ite (measurableSet_lt (hf.comp measurable_snd) measurable_fst)
        (by fun_prop) measurable_const
  have he := lintegral_comp_eq_lintegral_meas_lt_mul (g := fun t : ℝ => t ^ (p - 1))
    μ (Filter.Eventually.of_forall hg₀) hg
    (fun _ _ => intervalIntegral.intervalIntegrable_rpow' (by linarith)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (le_of_lt ht) _)
  simp only [integral_rpow (r := p - 1) (Or.inl (by linarith)), sub_add_cancel,
    Real.zero_rpow (show p ≠ 0 by linarith), sub_zero] at he
  rw [he]
  refine (lintegral_mono_ae (ae_restrict_mem measurableSet_Ioi |>.mono
    (fun t ht => h t ht))).trans ?_
  rw [lintegral_const_mul _ (Measurable.lintegral_prod_right hw),
    lintegral_lintegral_swap hw.aemeasurable]
  simp_rw [fun x => split_integral (hf₀ x) hp hq]
  have hl : 0 < p - 1 := by linarith
  have hu : 0 < 2 - p := by linarith
  simp_rw [ENNReal.ofReal_mul (show 0 ≤ 1 / (p - 1) + 1 / (2 - p) by positivity)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Split the input at t. A weak L¹ bound on large values and a
quadratic tail bound on small values suffice for the strong estimate. -/
theorem interpolate_tails {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {f g : X → ℝ} (hf : Measurable f) (hg : AEMeasurable g μ)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    {p : ℝ} (hp : 1 < p) (hq : p < 2) {K : ℝ≥0∞}
    (h : ∀ t : ℝ, 0 < t → μ {x | t < g x} ≤ K *
      ∫⁻ x, ENNReal.ofReal (if t ≤ f x then f x / t else (f x / t) ^ 2) ∂μ) :
    (∫⁻ x, ENNReal.ofReal (g x ^ p / p) ∂μ) ≤
      K * (ENNReal.ofReal (1 / (p - 1) + 1 / (2 - p)) *
        ∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ) := by
  apply interpolate_split hf hg hf₀ hg₀ hp hq
  intro t ht
  refine (mul_le_mul_left (h t ht) _).trans ?_
  rw [mul_assoc, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply le_of_eq
  congr 1
  apply lintegral_congr
  intro x
  have hx := hf₀ x
  by_cases ha : t ≤ f x
  · simp only [splitWeight, indicator, mem_Iic, mem_Ioi, ha, ite_true,
      not_lt.mpr ha, ite_false, add_zero]
    rw [← ENNReal.ofReal_mul (by positivity), show p - 1 = p - 2 + 1 by ring,
      Real.rpow_add_one ht.ne']
    congr 1
    field_simp
  · simp only [splitWeight, indicator, mem_Iic, mem_Ioi, ha, ite_false,
      lt_of_not_ge ha, ite_true, zero_add]
    rw [← ENNReal.ofReal_mul (by positivity), show p - 1 = p - 3 + 2 by ring,
      Real.rpow_add ht, Real.rpow_two]
    congr 1
    field_simp

end EllipticPdes.Regularity
