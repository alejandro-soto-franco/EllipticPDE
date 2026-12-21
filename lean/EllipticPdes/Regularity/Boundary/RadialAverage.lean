/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

public import EllipticPdes.Regularity.LaplacianDensity
public import EllipticPdes.Regularity.Boundary.KernelSlope

/-! # Radial averages of weakly harmonic functions -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticPdes.Sobolev EllipticPdes.Classical Metric
open scoped Topology Convolution
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "multR" => ContinuousLinearMap.lsmul ℝ ℝ

private theorem radius_line (t : ℝ) (x : E) (i : Fin d) :
    HasDerivAt (fun s : ℝ => t ^ 2 * ‖x + s • EuclideanSpace.single i (1 : ℝ)‖ ^ 2)
      (t ^ 2 * (2 * x i)) 0 := by
  simpa [EuclideanSpace.inner_single_right] using
    ((((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
      ).norm_sq.const_mul (t ^ 2))

private theorem radial_partial {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (t : ℝ) (i : Fin d) :
    partialD i (fun x : E => a (t ^ 2 * ‖x‖ ^ 2)) =
      fun x => deriv a (t ^ 2 * ‖x‖ ^ 2) * (t ^ 2 * (2 * x i)) := by
  funext x
  have hd := ha.differentiable (by simp)
  have hu := hd.comp (differentiable_const (t ^ 2) |>.mul
    (show Differentiable ℝ (fun y : E => ‖y‖ ^ 2) from
      fun _ => DifferentiableAt.norm_sq ℝ differentiableAt_id))
  erw [partialD_eq_lineDeriv (hu x), lineDeriv]
  simpa [Function.comp_def] using (((hd _).hasDerivAt).comp 0 (radius_line t x i)).deriv

private theorem radial_second {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (t : ℝ) (i : Fin d) (x : E) :
    partialD i (partialD i (fun y : E => a (t ^ 2 * ‖y‖ ^ 2))) x =
      deriv (deriv a) (t ^ 2 * ‖x‖ ^ 2) * (t ^ 2 * (2 * x i)) ^ 2 +
      deriv a (t ^ 2 * ‖x‖ ^ 2) * (2 * t ^ 2) := by
  have hd := (contDiff_infty_iff_deriv.mp ha).2.differentiable (by simp)
  have hi : HasDerivAt (fun s : ℝ => (x + s • EuclideanSpace.single i (1 : ℝ)) i) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_add (x i)
  have hu := hd.comp (differentiable_const (t ^ 2) |>.mul
    (show Differentiable ℝ (fun y : E => ‖y‖ ^ 2) from
      fun _ => DifferentiableAt.norm_sq ℝ differentiableAt_id))
  have hv := hu.mul ((differentiable_const (t ^ 2)).mul ((differentiable_const (2 : ℝ)).mul
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).differentiable))
  erw [radial_partial ha, partialD_eq_lineDeriv (hv x), lineDeriv]
  have h := ((hd _).hasDerivAt.comp 0 (radius_line t x i)).fun_mul
    ((hi.const_mul 2).const_mul (t ^ 2))
  simp only [Function.comp_apply] at h
  erw [h.deriv]
  simp
  ring

/-- Differentiation in inverse radius gives a Laplacian in space. -/
theorem radial_scale_derivative {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun r : ℝ => r ^ d * deriv a (r ^ 2 * ‖x‖ ^ 2))
      (t ^ d / (2 * t ^ 3) * laplacianSum (fun y : E => a (t ^ 2 * ‖y‖ ^ 2)) x) t := by
  have hd := (contDiff_infty_iff_deriv.mp ha).2.differentiable (by simp)
  have h := ((hasDerivAt_id' t).pow d).fun_mul
    ((hd _).hasDerivAt.comp t (((hasDerivAt_id' t).pow 2).mul_const (‖x‖ ^ 2)))
  convert h using 1
  · rfl
  unfold laplacianSum
  simp_rw [radial_second ha, mul_pow, ← mul_assoc]
  rw [Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  cases d with
  | zero => simp; field_simp
  | succ n => simp; field_simp; ring

/-- Differentiate the radius parameter while holding the centre fixed.
Uniform compact support is only required on the open parameter interval. -/
private theorem kernel_param {u : E → ℝ} (hu : LocallyIntegrable u volume)
    {g : ℝ → E → ℝ} (hg : ContDiff ℝ 1 ↿g)
    {s : Set ℝ} (hs : IsOpen s) {K : Set E} (hk : IsCompact K)
    (hz : ∀ t y, t ∈ s → y ∉ K → g t y = 0)
    {t : ℝ} (ht : t ∈ s) {v : E → ℝ}
    (hv : ∀ y, HasDerivAt (fun z => g z y) (v y) t) (x : E) :
    HasDerivAt (fun z => (u ⋆[multR, volume] g z) x)
      ((u ⋆[multR, volume] v) x) t := by
  let D := fun y => fderiv ℝ ↿g (t, y)
  have hd : Continuous D := (hg.continuous_fderiv (by simp)).comp
    (continuous_const.prodMk continuous_id)
  have hdc : HasCompactSupport D := by
    apply HasCompactSupport.intro hk
    intro y hy
    apply (hasFDerivAt_zero_of_eventually_const (0 : ℝ) ?_).fderiv
    rw [nhds_prod_eq]
    filter_upwards [Filter.prod_mem_prod (hs.mem_nhds ht)
      (hk.isClosed.isOpen_compl.mem_nhds (show y ∈ Kᶜ from hy))]
    exact fun z h => hz _ _ h.1 h.2
  have hline (y : E) : HasDerivAt (fun z : ℝ => (z, y)) (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  have hD : (fun y => D y (1, 0)) = v := by
    funext y
    have h := (hg.differentiable one_ne_zero (t, y)).hasFDerivAt
    have hy : HasDerivAt (fun z => g z y) (D y (1, 0)) t :=
      HasFDerivAt.comp_hasDerivAt (l := ↿g) (l' := D y) t h (hline y)
    exact hy.unique (hv y)
  have h := hasFDerivAt_convolution_right_with_param multR hs hk hz hu hg.contDiffOn
    (t, x) ht
  have hc := h.comp_hasDerivAt t (hline x)
  have he := convolution_precompR_apply (𝕜 := ℝ) (L := multR) hu hdc hd x (1, 0)
  rw [hD] at he
  exact he ▸ hc

open WholeSpace

/-- The radial profile a vanishes beyond squared radius one. Its
derivative defines the averaging kernel. No normalisation is needed
to compare two scales. -/
def radialAverage (a : ℝ → ℝ) (u : E → ℝ) (t : ℝ) :=
  u ⋆[multR, volume] (fun y => t ^ d * deriv a (t ^ 2 * ‖y‖ ^ 2))

private theorem radial_outside {R t : ℝ} (hr : 0 < R) (ht : 2 / R < t)
    {y : E} (hy : y ∉ closedBall (0 : E) (R / 2)) : 1 < t ^ 2 * ‖y‖ ^ 2 := by
  rw [mem_closedBall, dist_zero_right, not_le] at hy
  have h : 1 < t * ‖y‖ := by
    have hpos := (show 0 < 2 / R by positivity).trans ht
    nlinarith [(div_lt_iff₀ hr).mp ht]
  rw [← mul_pow]
  nlinarith

/-- A weak harmonic equation on a ball makes all smaller radial
averages agree at its centre. The parameter is the inverse radius. -/
theorem harmonic_average_eq {u : E → ℝ} (hu : LocallyIntegrable u volume)
    {x : E} {R : ℝ} (hr : 0 < R)
    (hw : ∀ ψ, IsTestFn (ball x R) ψ → ∫ y, u y * laplacianSum ψ y = 0)
    {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hz : ∀ z, 1 < z → a z = 0)
    {t r : ℝ} (ht : 2 / R < t) (hr' : 2 / R < r) :
    radialAverage a u t x = radialAverage a u r x := by
  let g := fun (s : ℝ) (y : E) => s ^ d * deriv a (s ^ 2 * ‖y‖ ^ 2)
  have hg : ContDiff ℝ 1 ↿g := by
    have hd : ContDiff ℝ 1 (deriv a) := (contDiff_infty_iff_deriv.mp ha).2.of_le (by simp)
    exact (contDiff_fst.pow d).mul (hd.comp
      ((contDiff_fst.pow 2).mul (ContDiff.norm_sq ℝ contDiff_snd)))
  have hgz (s : ℝ) (y : E) (hs : s ∈ Set.Ioi (2 / R))
      (hy : y ∉ closedBall (0 : E) (R / 2)) : g s y = 0 := by
    have he : a =ᶠ[𝓝 (s ^ 2 * ‖y‖ ^ 2)] fun _ => 0 :=
      (lt_mem_nhds (radial_outside hr hs hy)).mono fun z h => hz z h
    simp [g, he.deriv_eq]
  have hd (s : ℝ) (hs : s ∈ Set.Ioi (2 / R)) :
      HasDerivAt (fun z => radialAverage a u z x) 0 s := by
    have hpos := (show 0 < 2 / R by positivity).trans (Set.mem_Ioi.mp hs)
    let b := fun y : E => a (s ^ 2 * ‖y‖ ^ 2)
    have hb : ContDiff ℝ (⊤ : ℕ∞) b :=
      ha.comp (contDiff_const.mul (ContDiff.norm_sq ℝ contDiff_id))
    have hsub : tsupport b ⊆ closedBall (0 : E) (R / 2) := by
      refine closure_minimal (fun y hy => ?_) isClosed_closedBall
      exact by_contra fun h => hy (hz _ (radial_outside hr hs h))
    let v : tests d := ⟨b, hb, (isCompact_closedBall _ _).of_isClosed_subset
      (isClosed_tsupport _) hsub, Set.subset_univ _⟩
    have hk : IsTestFn (ball x R) (kernel v x).val := by
      refine ⟨(test _).1, (test _).2.1, ?_⟩
      change tsupport (b ∘ Homeomorph.subLeft x) ⊆ _
      rw [EllipticPdes.Embedding.tsupport_comp_homeomorph]
      intro y hy
      have h : x - y ∈ closedBall (0 : E) (R / 2) := hsub hy
      rw [mem_closedBall, dist_zero_right] at h
      rw [mem_ball, dist_comm, dist_eq_norm]
      linarith
    have he (y : E) : laplacianSum (kernel v x).val y = laplacianSum b (x - y) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun z : tests d => z.val y) (kernel_second v x i)
    have h := kernel_param hu hg isOpen_Ioi (isCompact_closedBall _ _) hgz hs
      (radial_scale_derivative ha hpos) x
    have hzero : (u ⋆[multR, volume] (fun y => s ^ d / (2 * s ^ 3) * laplacianSum b y)) x = 0 := by
      rw [convolution_def]
      refine Eq.trans ?_ ((congrArg (fun z => s ^ d / (2 * s ^ 3) * z) (hw _ hk)).trans
        (mul_zero _))
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      change u y * (_ * laplacianSum b (x - y)) = _ * (u y * laplacianSum _ y)
      rw [he, mul_left_comm]
    rw [hzero] at h
    exact h
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi _).isPreconnected
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun {s} hs => (hd s hs).deriv) ht hr'

open Filter

/-- Compactly supported kernels of integral one recover the value at
almost every Lebesgue point. The profile may change sign. -/
theorem radial_average_ae {u : E → ℝ} (hu : LocallyIntegrable u volume)
    {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hz : ∀ z, 1 < z → a z = 0)
    (hm : (∫ y : E, deriv a (‖y‖ ^ 2)) = 1) :
    ∀ᵐ x ∂volume, Tendsto (fun t => radialAverage a u t x) atTop (𝓝 (u x)) := by
  let b := fun y : E => deriv a (‖y‖ ^ 2)
  have hb : Continuous b := (contDiff_infty_iff_deriv.mp ha).2.continuous.comp
    (continuous_norm.pow 2)
  have hzero (y : E) (hy : 1 < ‖y‖) : b y = 0 := by
    have he : a =ᶠ[𝓝 (‖y‖ ^ 2)] fun _ => 0 :=
      (lt_mem_nhds (show 1 < ‖y‖ ^ 2 by nlinarith)).mono fun z h => hz z h
    simp [b, he.deriv_eq]
  have hc : HasCompactSupport b := HasCompactSupport.intro (isCompact_closedBall 0 1)
    fun y hy => hzero y (by simpa [mem_closedBall] using hy)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hb
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub hu] with x hx
  have hlim := (hx.comp (Besicovitch.tendsto_filterAt volume x)).comp
    (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))
  let g := fun (t : ℝ) (y : E) => t ^ d * b (t • (x - y))
  have h : Tendsto (fun t => ∫ y, g t y • u y) atTop (𝓝 (u x)) := by
    apply tendsto_integral_smul_of_tendsto_average_norm_sub
      (C * volume.real (ball (0 : E) 1)) hlim
    · exact Eventually.of_forall fun _ => hu.integrableOn_isCompact (isCompact_closedBall _ _)
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      change 1 = ∫ y, t ^ d * b (t • (x - y))
      rw [integral_const_mul, integral_sub_left_eq_self (fun y => b (t • y)),
        Measure.integral_comp_smul_of_nonneg volume b t (hR := ht.le),
        finrank_euclideanSpace_fin, smul_eq_mul, show (∫ y, b y) = 1 from hm]
      field_simp
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      intro y hy
      change dist y x ≤ t⁻¹
      by_contra! h
      apply hy
      have he : 1 < ‖t • (x - y)‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.le, ← dist_eq_norm, dist_comm]
        simpa only [mul_comm t] using (inv_lt_iff_one_lt_mul₀ ht).mp h
      simp [g, hzero _ he]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht y
      change |t ^ d * b (t • (x - y))| ≤ _ / volume.real (closedBall x t⁻¹)
      rw [Measure.addHaar_real_closedBall _ _ (by positivity), finrank_euclideanSpace_fin,
        inv_pow, abs_mul, abs_of_pos (pow_pos ht d)]
      have hvol : 0 < volume.real (ball (0 : E) 1) :=
        ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
      rw [mul_div_mul_right _ _ hvol.ne', div_inv_eq_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [radialAverage, convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [g, b, norm_smul, mul_pow, mul_comm]

/-- A fixed radial average represents a distributional harmonic function
on every patch where balls of radius 3R are available. The energy of u
can be localised by zero extension outside the larger patch. -/
theorem harmonic_representative {u : E → ℝ} (hu : MemLp u 2 volume)
    {U : Set E} (hU : MeasurableSet U) {R : ℝ} (hr : 0 < R)
    (hw : ∀ x ∈ U, ∀ ψ, IsTestFn (ball x (3 * R)) ψ → ∫ y, u y * laplacianSum ψ y = 0)
    {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hz : ∀ z, 1 < z → a z = 0)
    (hm : (∫ y : E, deriv a (‖y‖ ^ 2)) = 1) :
    let b := fun y : E => deriv a (‖y‖ ^ 2)
    ∃ w : E → ℝ, w =ᵐ[volume.restrict U] u ∧ ContDiff ℝ (⊤ : ℕ∞) w ∧
      ∀ x, ‖fderiv ℝ w x‖ ≤ (eLpNorm u 2 volume).toReal *
        (eLpNorm (fderiv ℝ b) 2 volume).toReal / (R * Real.sqrt (R ^ d)) := by
  intro b
  have hs : ContDiff ℝ (⊤ : ℕ∞) b :=
    (contDiff_infty_iff_deriv.mp ha).2.comp (ContDiff.norm_sq ℝ contDiff_id)
  have hc : HasCompactSupport b := by
    refine HasCompactSupport.intro (isCompact_closedBall 0 1) fun y hy => ?_
    have h : 1 < ‖y‖ := by simpa [mem_closedBall] using hy
    have he : a =ᶠ[𝓝 (‖y‖ ^ 2)] fun _ => 0 :=
      (lt_mem_nhds (show 1 < ‖y‖ ^ 2 by nlinarith)).mono fun z h => hz z h
    simp [b, he.deriv_eq]
  have hl := hu.locallyIntegrable (by norm_num)
  let w := fun z => (R ^ d)⁻¹ * (u ⋆[multR, volume] (fun y => b (R⁻¹ • y))) z
  refine ⟨w, ?_, ?_, scaled_convolution_slope hu (hs.of_le (by simp)) hc hr⟩
  · filter_upwards [ae_restrict_mem hU, ae_restrict_of_ae (radial_average_ae hl ha hz hm)]
      with x hx he
    have ht : 2 / (3 * R) < R⁻¹ := by field_simp; norm_num
    have hlim : Tendsto (fun t => radialAverage a u t x) atTop (𝓝 (w x)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (2 / (3 * R))] with t h
      rw [← harmonic_average_eq hl (by positivity) (hw x hx) ha hz ht h]
      simp only [w, radialAverage, convolution_def, ContinuousLinearMap.lsmul_apply,
        smul_eq_mul, b, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, mul_pow,
        inv_pow, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)
    exact tendsto_nhds_unique hlim he
  · exact contDiff_const.mul ((hc.comp_smul (inv_ne_zero hr.ne')).contDiff_convolution_right
      multR hl (hs.comp (show ContDiff ℝ (⊤ : ℕ∞) (fun y : E => R⁻¹ • y) by fun_prop)))

/-- Integrate a smooth cutoff backwards from one and divide by its
Euclidean mass. This supplies a normalised profile in every dimension. -/
theorem exists_radial_profile (d : ℕ) :
    ∃ a : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) a ∧ (∀ z, 1 < z → a z = 0) ∧
      (∫ y : EuclideanSpace ℝ (Fin d), deriv a (‖y‖ ^ 2)) = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let k := fun y : EuclideanSpace ℝ (Fin d) => b (‖y‖ ^ 2)
  let M := ∫ y, k y
  have hz (z : ℝ) (h : 1 ≤ z) : b z = 0 := b.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; exact h)
  have hc : HasCompactSupport k := by
    refine HasCompactSupport.intro (isCompact_closedBall 0 1) fun y hy => ?_
    have h : 1 < ‖y‖ := by simpa [mem_closedBall] using hy
    exact hz _ (by nlinarith)
  have hm : 0 < M := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (b.continuous.comp (continuous_norm.pow 2)) hc (fun _ => b.nonneg) (x := 0)
    simp [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)]
  let a := fun z => M⁻¹ * ∫ s in (1 : ℝ)..z, b s
  have hd (z : ℝ) : HasDerivAt a (M⁻¹ * b z) z :=
    (intervalIntegral.integral_hasDerivAt_right (b.continuous.intervalIntegrable 1 z)
      b.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      b.continuous.continuousAt).const_mul _
  have he : deriv a = fun z => M⁻¹ * b z := funext fun z => (hd z).deriv
  refine ⟨a, contDiff_infty_iff_deriv.mpr ⟨fun z => (hd z).differentiableAt, ?_⟩, ?_, ?_⟩
  · rw [he]
    exact contDiff_const.mul b.contDiff
  · intro z h
    have h0 : Set.EqOn (⇑b) (fun _ => (0 : ℝ)) (Set.uIcc 1 z) := by
      rw [Set.uIcc_of_le h.le]
      exact fun y hy => hz y hy.1
    unfold a
    rw [intervalIntegral.integral_congr h0]
    simp
  · rw [he, integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'

/-- A dimension-only constant controls the smooth representative
throughout U. The weak equation is tested on balls of radius 3R. -/
theorem harmonic_slope (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ}, MemLp u 2 volume →
      ∀ {U}, MeasurableSet U → ∀ {R : ℝ}, 0 < R →
      (∀ x ∈ U, ∀ ψ, IsTestFn (ball x (3 * R)) ψ → ∫ y, u y * laplacianSum ψ y = 0) →
      ∃ w, w =ᵐ[volume.restrict U] u ∧ ContDiff ℝ (⊤ : ℕ∞) w ∧
        ∀ x, ‖fderiv ℝ w x‖ ≤ (eLpNorm u 2 volume).toReal * C /
          (R * Real.sqrt (R ^ d)) := by
  obtain ⟨a, ha, hz, hm⟩ := exists_radial_profile d
  exact ⟨_, ENNReal.toReal_nonneg, fun {_} hu {_} hU {_} hr hw =>
    harmonic_representative hu hU hr hw ha hz hm⟩

open EllipticPdes.Extension EllipticPdes.Campanato.Haar

/-- Decay on a smaller concentric ball for a distributional harmonic
field. The outer data may be cut off beyond the ball of radius 4R. -/
theorem harmonic_ball_decay (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}, MemLp u 2 volume →
      ∀ {x} {R r : ℝ}, 0 < r → r ≤ R →
      (∀ ψ, IsTestFn (ball x (4 * R)) ψ → ∫ y, u y * laplacianSum ψ y = 0) →
      (∫ y in ball x r, (u y - ballAverage u x r) ^ 2) ≤
        C * (eLpNorm u 2 volume).toReal ^ 2 * (r / R) ^ (n + 1 + 2) := by
  obtain ⟨A, ha, hs⟩ := harmonic_slope (n + 1)
  let V := volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hv : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨2 * A ^ 2 * V, by positivity, ?_⟩
  intro u hu x R r hr hR hw
  have hp := hr.trans_le hR
  obtain ⟨w, he, hd, hb⟩ := hs hu (measurableSet_ball (x := x) (ε := R)) hp (by
    intro z hz ψ hψ
    refine hw ψ ⟨hψ.1, hψ.2.1, fun y hy => ?_⟩
    exact mem_ball.mpr ((dist_triangle y z x).trans_lt
      (by linarith [mem_ball.mp (hψ.2.2 hy), mem_ball.mp hz])))
  let M := (eLpNorm u 2 volume).toReal
  let B := M * A / (R * Real.sqrt (R ^ (n + 1)))
  have hm : 0 ≤ M := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := by unfold B; positivity
  have hsl (y) (hy : y ∈ ball x r) : |w y - w x| ≤ B * r := by
    have h := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd.differentiable (by simp) z) (fun z _ => hb z) (mem_ball_self hr) hy
    rw [Real.norm_eq_abs, ← dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le hB)
  have he' : w =ᵐ[volume.restrict (ball x r)] u :=
    ae_mono (Measure.restrict_mono (ball_subset_ball hR) le_rfl) he
  have h := oscillation_comparison (hu.restrict (ball x r))
    ((hu.restrict (ball x r)).ae_eq he'.symm) hsl
  have hz : (∫ y in ball x r, (u y - w y)^2) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [he'] with y hy
    simp [hy]
  have hvol : volume.real (ball x r) = r ^ (n+1) * V := by
    rw [Measure.real, Measure.addHaar_ball _ _ hr.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
    rfl
  rw [hz, mul_zero, zero_add, hvol] at h
  refine h.trans_eq ?_
  change 2 * (B * r)^2 * (r ^ (n + 1) * V) = 2 * A ^ 2 * V * M ^ 2 * _
  unfold B
  rw [mul_pow, div_pow, mul_pow R, Real.sq_sqrt (by positivity), div_pow,
    pow_add r (n + 1), pow_add R (n + 1)]
  ring

/-- Dirichlet decay across the flat boundary in transposition form.
The field need only be integrable and square-integrable on the upper side. -/
theorem odd_harmonic_decay (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {j : Fin (n + 1)},
      IntegrableOn u (halfSpace j) volume → MemLp u 2 (volume.restrict (halfSpace j)) →
      ∀ {x : EuclideanSpace ℝ (Fin (n + 1))}, x j = 0 → ∀ {R r : ℝ}, 0 < r → r ≤ R →
      (∀ ψ, IsTestFn (ball x (4 * R)) ψ → (∀ y, y j = 0 → ψ y = 0) →
        (∑ k, ∫ y in halfSpace j, u y * partialD k (partialD k ψ) y) = 0) →
      let v := signedExt j (-1) u
      (∫ y in ball x r, (v y - ballAverage v x r) ^ 2) ≤
        C * (eLpNorm v 2 volume).toReal ^ 2 * (r / R) ^ (n + 1 + 2) := by
  obtain ⟨C, hc, h⟩ := harmonic_ball_decay n
  refine ⟨C, hc, ?_⟩
  intro u j hi hu x hx R r hr hR hw v
  have hv : MemLp v 2 volume :=
    (eLpNorm_signedExt_le (by norm_num) (by norm_num) hu.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top (by norm_num) hu)
  apply h hv hr hR
  intro ψ ht
  simp only [laplacianSum, Finset.mul_sum]
  rw [integral_finsetSum]
  · exact odd_harmonic_ball hx hi hw ht
  · intro k _
    have htest := (ht.partialD k).partialD k
    have ht' : IntegrableOn (fun y => v y * partialD k (partialD k ψ) y) Set.univ volume :=
      (integrable_signedExt (s := -1) hi).integrableOn.mul_of_hasCompactSupport
        htest.1.continuous htest.2.1
    exact integrableOn_univ.mp ht'

end EllipticPdes.Regularity
