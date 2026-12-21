/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.HessianDuality
public import EllipticPdes.Regularity.TruncatedWeak
public import EllipticPdes.Regularity.Subquadratic

/-! # Subquadratic moments of the Poisson Hessian -/

@[expose] public section
noncomputable section
open MeasureTheory Set EllipticPdes.Sobolev EllipticPdes.Classical
open scoped ENNReal
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The small values include the level set. At equality the linear
and quadratic weights coincide. -/
theorem split_poisson_tail (T : EucL2 d →L[ℝ] EucL2 d) (hn : ‖T‖ ≤ 1)
    {f : E → ℝ} (hc : Continuous f) (hi : Integrable f volume) (hf : MemLp f 2 volume)
    {t : ℝ} (ht : 0 < t) {C : ℝ≥0∞}
    (hw : ∀ v : EucL2 d, ⇑v =ᵐ[volume] {x | t < |f x|}.indicator f →
        ENNReal.ofReal t * volume {x | 2 * t < |T v x|} ≤
          C * ENNReal.ofReal (∫ x in {x | t < |f x|}, |f x|)) :
    volume {x | t < |T (hf.toLp f) x| / 3} ≤ (C + 1) *
      ∫⁻ x, ENNReal.ofReal (if t ≤ |f x| then |f x| / t else (|f x| / t) ^ 2) := by
  let A := {x | t < |f x|}
  have ha : MeasurableSet A := (isOpen_lt continuous_const hc.abs).measurableSet
  let F := hf.toLp f
  let v := (hf.indicator ha.nullMeasurableSet).toLp _
  let u := F - v
  have hv : ⇑v =ᵐ[volume] A.indicator f := MemLp.coeFn_toLp _
  have hu : ⇑u =ᵐ[volume] Aᶜ.indicator f := by
    filter_upwards [Lp.coeFn_sub F v, hf.coeFn_toLp, hv] with x he hx hy
    change F x = _ at hx
    unfold u
    rw [he, Pi.sub_apply, hx, hy]
    by_cases h : x ∈ A <;> simp [h]
  let w := fun x => ENNReal.ofReal (if t ≤ |f x| then |f x| / t else (|f x| / t) ^ 2)
  let I := ∫⁻ x, w x
  have hbig : volume {x | 2 * t < |T v x|} ≤ C * I := by
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ht).ne'
      ENNReal.ofReal_ne_top).mp
    refine (hw v hv).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_right
    rw [ofReal_integral_eq_lintegral_ofReal hi.abs.integrableOn
      (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
    unfold I
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (setLIntegral_le_lintegral A _)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem ha] with x hx
    change t < |f x| at hx
    simp only [w, ite_eq_left hx.le, ← ENNReal.ofReal_mul ht.le, mul_div_cancel₀ _ ht.ne']
    exact le_rfl
  have hsmall : volume {x | t < |T u x|} ≤ I := by
    have hs : ‖T u‖ ≤ ‖u‖ := (T.le_opNorm u).trans
      (by simpa using mul_le_mul_of_nonneg_right hn (norm_nonneg u))
    have hsq : (∫ x, (T u x / t)^2) ≤ ∫ x, (u x / t)^2 := by
      simp_rw [div_pow, integral_div, ← L2.norm_sq_eq_integral_sq]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hs 2) (sq_nonneg _)
    have eq (z : EucL2 d) : ENNReal.ofReal (∫ x, (z x / t)^2) =
        ∫⁻ x, ENNReal.ofReal ((z x / t)^2) :=
      ofReal_integral_eq_lintegral_ofReal (by simp_rw [div_pow]; exact (Lp.memLp z).integrable_sq.div_const _)
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    have he := ENNReal.ofReal_le_ofReal hsq
    rw [eq, eq] at he
    refine le_trans ?_ (he.trans ?_)
    · let B := {x | t < |T u x|}
      have hb : MeasurableSet B :=
        measurableSet_lt measurable_const (Lp.stronglyMeasurable (T u)).measurable.norm
      refine le_trans ?_ (setLIntegral_le_lintegral B _)
      rw [← one_mul (volume B), ← setLIntegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hb] with x hx
      apply ENNReal.one_le_ofReal.mpr
      rw [← sq_abs, abs_div, abs_of_pos ht]
      exact one_le_pow₀ ((one_le_div ht).mpr (le_of_lt hx))
    · apply lintegral_mono_ae
      filter_upwards [hu] with x hx
      rw [hx]
      by_cases h : t < |f x|
      · simp [A, h]
      rw [indicator_of_mem (show x ∈ Aᶜ from h)]
      unfold w
      rw [div_pow, ← sq_abs, ← div_pow]
      split
      · have heq : |f x| = t := le_antisymm (le_of_not_gt h) (by assumption)
        simp [heq, ht.ne']
      · exact le_rfl
  rw [add_mul, one_mul]
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add hbig hsmall))
  have he : T F = T v + T u := by simp [u]
  filter_upwards [Lp.coeFn_add (T v) (T u)] with x hx h
  change t < |T F x| / 3 at h
  rw [he, hx, Pi.add_apply] at h
  change 2 * t < |T v x| ∨ t < |T u x|
  by_contra! hh
  linarith [abs_add_le (T v x) (T u x)]

/-- Strong subquadratic moment estimate with the same solver at all
exponents. The factor three comes from splitting the output at 2t and t. -/
theorem poisson_subquadratic (i j : Fin d) :
    ∃ (S : EucL2 d →L[ℝ] EucL2 d) (C : ℝ), ‖S‖ ≤ 1 ∧ 0 ≤ C ∧
      (∀ (f : EucL2 d) (φ : E → ℝ), IsTestFn Set.univ φ →
        -(∫ x, S f x * laplacianSum φ x) = ∫ x, f x * partialD i (partialD j φ) x) ∧
      ∀ {f : E → ℝ}, Continuous f → Integrable f volume → ∀ (hf : MemLp f 2 volume)
        {p : ℝ}, 1 < p → p < 2 →
        (∫⁻ x, ENNReal.ofReal ((|ContinuousLinearMap.adjoint S (hf.toLp f) x| / 3) ^ p / p)) ≤
          (ENNReal.ofReal C + 1) * (ENNReal.ofReal (1 / (p - 1) + 1 / (2 - p)) *
            ∫⁻ x, ENNReal.ofReal (|f x| ^ p)) := by
  obtain ⟨S, C, hs, hc, he, hw⟩ := poisson_weak_truncated i j
  refine ⟨S, C, hs, hc, he, ?_⟩
  intro f hcont hi hf p hp hq
  let T := ContinuousLinearMap.adjoint S
  have hn : ‖T‖ ≤ 1 := by unfold T; rwa [ContinuousLinearMap.adjoint.norm_map]
  apply interpolate_tails (f := fun x => |f x|) (g := fun x => |T (hf.toLp f) x| / 3)
    hcont.abs.measurable (by fun_prop) (fun _ => abs_nonneg _) (fun _ => by positivity) hp hq
  exact fun t ht => split_poisson_tail T hn hcont hi hf ht (hw hcont hi hf t t ht)

open WholeSpace
open scoped RealInnerProductSpace

private theorem test_pair (z : EucL2 d) (u : tests d) :
    ⟪z, cls 2 u⟫ = ∫ x, z x * u.val x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cls_ae 2 u] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

/-- Calderón–Zygmund estimate on compactly supported smooth functions
for each mixed Hessian entry in the subquadratic range. -/
theorem subquadratic_entry_bound {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p.toReal) (hq : p.toReal < 2) (i j : Fin d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : tests d,
      ‖cls p (deriv i (deriv j u))‖ ≤ B * ‖cls p (lap d u)‖ := by
  obtain ⟨S, C, _, hc, he, hm⟩ := poisson_subquadratic i j
  let q := p.toReal
  have hq0 : 0 < q := zero_lt_one.trans hp
  have h0 : p ≠ 0 := by intro h; simp [q, h] at hq0
  have ht : p ≠ ∞ := by intro h; simp [q, h] at hq0
  let D := ENNReal.ofReal (3 ^ q * q) * ((ENNReal.ofReal C + 1) *
    ENNReal.ofReal (1 / (q - 1) + 1 / (2 - q)))
  have hd : D ≠ ∞ := by unfold D; finiteness
  let I := fun u : tests d => ∫⁻ x, ENNReal.ofReal (|u.val x| ^ q)
  have norm_eq (u : tests d) : ‖cls p u‖ = (I u ^ (1 / q)).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (cls_ae p u),
      eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ht (test u).1.continuous.aestronglyMeasurable]
    simp only [I, q, Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg]
  refine ⟨(D ^ (1 / q)).toReal, ENNReal.toReal_nonneg, fun u => ?_⟩
  let a := lap d u
  let b := deriv i (deriv j u)
  have hadj : ContinuousLinearMap.adjoint S (cls 2 a) = -cls 2 b := by
    apply ext_inner_left ℝ
    intro z
    rw [ContinuousLinearMap.adjoint_inner_right, inner_neg_right, test_pair, test_pair]
    simp only [a, lap_apply]
    exact neg_injective (by rw [neg_neg]; exact he z u.val (test u))
  have hcoef : ⇑(ContinuousLinearMap.adjoint S (cls 2 a)) =ᵐ[volume] -b.val := by
    rw [hadj]
    exact (Lp.coeFn_neg _).trans (cls_ae 2 b).neg
  have hcont := (test a).1.continuous
  have hcs := (test a).2.1
  have h := hm hcont (hcont.integrable_of_hasCompactSupport hcs)
    (hcont.memLp_of_hasCompactSupport hcs) hp hq
  have hi : I b ≤ D * I a := by
    unfold D
    rw [mul_assoc, mul_assoc]
    refine le_trans ?_ (mul_le_mul_right h _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hcoef] with x hx
    change _ ≤ ENNReal.ofReal (3 ^ q * q) *
      ENNReal.ofReal ((|ContinuousLinearMap.adjoint S (cls 2 a) x| / 3) ^ q / q)
    rw [hx, Pi.neg_apply, abs_neg, ← ENNReal.ofReal_mul (by positivity),
      Real.div_rpow (abs_nonneg _) (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    field_simp
    exact le_rfl
  rw [norm_eq, norm_eq, ← ENNReal.toReal_mul, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  have ha : I a ^ (1 / q) ≠ ∞ := by
    have hh := (Lp.memLp (cls p a)).ne
    rw [eLpNorm_congr_ae (cls_ae p a),
      eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ht (test a).1.continuous.aestronglyMeasurable] at hh
    simpa only [I, q, Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg] using hh
  apply ENNReal.toReal_mono _ (ENNReal.rpow_le_rpow hi (by positivity))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hd) ha

/-- The mixed Hessian estimate for all finite exponents above one. -/
theorem all_entry_bound {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (ht : p ≠ ∞)
    (i j : Fin d) : ∃ B : ℝ, 0 ≤ B ∧ ∀ u : tests d,
      ‖cls p (deriv i (deriv j u))‖ ≤ B * ‖cls p (lap d u)‖ := by
  rcases lt_trichotomy p 2 with hl | rfl | hl
  · exact subquadratic_entry_bound
      (by simpa using (ENNReal.toReal_lt_toReal (by simp) ht).mpr hp)
      (by simpa using (ENNReal.toReal_lt_toReal ht (by simp)).mpr hl) i j
  · exact ⟨1, zero_le_one, fun u => by simpa using entry_bound i j u⟩
  let q := p.conjExponent
  let : p.HolderConjugate q := .conjExponent hp.le
  have hq := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp ht.lt_top
  have hqt := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).mpr hp.ne'
  let : Fact (1 ≤ q) := ⟨hq.le⟩
  have h2 : 2 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal (by simp) ht).mpr hl
  have hsmall : q.toReal < 2 := by
    unfold q ENNReal.conjExponent
    rw [ENNReal.toReal_add (by simp) (by simpa using (tsub_pos_of_lt hp).ne'),
      ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hp.le ht,
      ENNReal.toReal_one]
    linarith [inv_lt_one_of_one_lt₀ (show 1 < p.toReal - 1 by linarith)]
  obtain ⟨B, hb, he⟩ := subquadratic_entry_bound (p := q)
    (by simpa using (ENNReal.toReal_lt_toReal (by simp) hqt).mpr hq) hsmall i j
  exact ⟨B, hb, conjugate_entry_bound hq hqt i j hb he⟩

/-- The whole-space operator sending a test Laplacian to its mixed
Hessian entry extends uniquely to Lᵖ, with no assumed test estimate. -/
theorem whole_space_solver {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (ht : p ≠ ∞)
    (i j : Fin d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃! S : Lp ℝ p (volume : Measure E) →L[ℝ] Lp ℝ p (volume : Measure E),
      (∀ u : tests d, S (cls p (lap d u)) = cls p (deriv i (deriv j u))) ∧
      ∀ f, ‖S f‖ ≤ B * ‖f‖ := by
  obtain ⟨B, hb, he⟩ := all_entry_bound hp ht i j
  exact ⟨B, hb, unique_poisson_lp hp ht i j he⟩

open EllipticPdes.Analysis

/-- The extension solves the differentiated equation on all Lᵖ data,
with the convention Δu = f. -/
theorem solver_distribution {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (ht : p ≠ ∞)
    (i j : Fin d) (S : Lp ℝ p (volume : Measure E) →L[ℝ] Lp ℝ p (volume : Measure E))
    (hs : ∀ u : tests d, S (cls p (lap d u)) = cls p (deriv i (deriv j u)))
    (f : Lp ℝ p (volume : Measure E)) {φ : E → ℝ} (hφ : IsTestFn Set.univ φ) :
    (∫ x, S f x * laplacianSum φ x) = ∫ x, f x * partialD i (partialD j φ) x := by
  let q := p.conjExponent
  let : p.HolderConjugate q := .conjExponent hp.le
  let : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let v : tests d := ⟨φ, hφ⟩
  let T := lpDualMap (volume : Measure E) p q
  have he : T (cls q (deriv i (deriv j v))) = (T (cls q (lap d v))).comp S := by
    apply DFunLike.coe_injective
    apply (dense_laplacians (Nat.zero_lt_of_lt i.isLt) hp ht).equalizer
      (T _).continuous ((T _).comp S).continuous
    funext u
    change T _ (cls p (lap d u)) = T _ (S (cls p (lap d u)))
    rw [hs]
    exact pair_hessian i j v u
  have hpair (w : tests d) (g : Lp ℝ p (volume : Measure E)) :
      T (cls q w) g = ∫ x, g x * w.val x := by
    unfold T
    rw [lpDualMap_apply]
    apply integral_congr_ae
    filter_upwards [cls_ae q w] with x hx
    rw [hx]
  have h := DFunLike.congr_fun he f
  rw [ContinuousLinearMap.comp_apply, hpair, hpair] at h
  simp only [lap_apply] at h
  exact h.symm

end EllipticPdes.Regularity
