/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Extension.CkBoundary
public import EllipticPdes.Extension.ShearWeakGrad
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Localisation of boundary estimates

The rigid motion and graph shear preserve volume. Restricting both
measures to corresponding patches preserves this identity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric EllipticPdes.Extension
open scoped NNReal ENNReal

namespace EllipticPdes.Regularity

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Coordinates from the flat half space to the curved domain. -/
def unflatten (c : C1Chart d) : E ≃ₜ E :=
  (shearHomeomorph c.graph_contDiff.continuous c.graph_indep).trans
    c.motion.symm.toHomeomorph

/-- The chart preserves Lebesgue volume even when its slope is large. -/
theorem unflatten_volume (c : C1Chart d) :
    MeasurePreserving (unflatten c) volume volume :=
  c.motion.symm.measurePreserving.comp
    (measurePreserving_shear (c.graph_contDiff.differentiable one_ne_zero) c.graph_indep)

/-- The preimage of a boundary patch is cut out by the flat half space. -/
theorem unflatten_patch {c : C1Chart d} {x : E} (hc : c.Fits Ω x)
    {U : Set E} (hu : U ⊆ ball x c.radius) :
    unflatten c ⁻¹' (Ω ∩ U) = halfSpace c.dir ∩ (unflatten c ⁻¹' U) := by
  ext y
  change (unflatten c y ∈ Ω ∧ unflatten c y ∈ U) ↔ (y ∈ halfSpace c.dir ∧ unflatten c y ∈ U)
  by_cases h : unflatten c y ∈ U
  · have hb := hu h
    have he : unflatten c y ∈ Ω ↔ c.motion (unflatten c y) ∈ c.region := by
      simpa only [mem_inter_iff, hb, and_true, mem_preimage] using
        Set.ext_iff.mp (c.fits_ball hc) (unflatten c y)
    have hm : c.motion (unflatten c y) = shear c.dir c.graph y :=
      c.motion.apply_symm_apply _
    rw [he, hm, ← preimage_shear_aboveGraph c.graph_indep]
    rfl
  · simp [h]

/-- Exact transport of all Lᵖ norms on a chart, including the essential supremum. -/
theorem chart_lp {c : C1Chart d} {x : E} (hc : c.Fits Ω x) (ho : IsOpen Ω)
    {U : Set E} (hu : U ⊆ ball x c.radius) (hm : MeasurableSet U)
    {f : E → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ω ∩ U))) (p : ℝ≥0∞) :
    eLpNorm (f ∘ unflatten c) p (volume.restrict (halfSpace c.dir ∩ (unflatten c ⁻¹' U))) =
      eLpNorm f p (volume.restrict (Ω ∩ U)) := by
  rw [← unflatten_patch hc hu]
  exact eLpNorm_comp_measurePreserving hf
    ((unflatten_volume c).restrict_preimage (ho.measurableSet.inter hm))

/-- A compact cover gives a global power integral estimate. Overlaps only
increase the upper bound. The cover can contain both interior and boundary patches. -/
theorem global_power_integral {ι : Type*} (hb : Bornology.IsBounded Ω)
    (U : ι → Set E) (ho : ∀ i, IsOpen (U i)) (hU : closure Ω ⊆ ⋃ i, U i) :
    ∃ F : Finset ι, ∀ (f : E → ℝ) (p : ℝ) (A : ι → ℝ≥0∞),
      (∀ i ∈ F, ∫⁻ x in Ω ∩ U i, ‖f x‖ₑ ^ p ≤ A i) →
      ∫⁻ x in Ω, ‖f x‖ₑ ^ p ≤ ∑ i ∈ F, A i := by
  classical
  obtain ⟨F, hF⟩ := hb.isCompact_closure.elim_finite_subcover U ho hU
  refine ⟨F, fun f p A ha => ?_⟩
  have hcov : Ω ⊆ ⋃ i : F, Ω ∩ U i := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hF (subset_closure hx))
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx, hxi⟩
  refine (lintegral_mono_set hcov).trans ((lintegral_iUnion_le _ _).trans ?_)
  rw [tsum_fintype]
  calc
    _ ≤ ∑ i : F, A i := Finset.sum_le_sum fun i _ => ha i i.property
    _ = _ := F.sum_attach A

/-- Local Hölder bounds on a finite open cover give a bound on the closure.
For distant pairs the oscillation is controlled by the uniform norm. -/
theorem global_holder {ι : Type*} [Fintype ι] {K : Set E} (hk : IsCompact K)
    (U : ι → Set E) (ho : ∀ i, IsOpen (U i)) (hU : K ⊆ ⋃ i, U i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : E → ℝ) (α M : ℝ≥0) (C : ι → ℝ≥0),
      (∀ x ∈ K, ‖f x‖ ≤ M) → (∀ i, HolderOnWith (C i) α f (K ∩ U i)) →
      HolderOnWith (max (Finset.univ.sup C) (Real.toNNReal (2 * M / δ ^ (α : ℝ)))) α f K := by
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hk ho hU
  refine ⟨δ, hδ, fun f α M C hm hloc => ?_⟩
  let L := max (Finset.univ.sup C) (Real.toNNReal (2 * M / δ ^ (α : ℝ)))
  intro x hx y hy
  by_cases h : dist y x < δ
  · obtain ⟨i, hi⟩ := hball x hx
    have hle : C i ≤ L := (Finset.le_sup (f := C) (Finset.mem_univ i)).trans (le_max_left _ _)
    exact ((hloc i).mono_const hle).edist_le ⟨hx, hi (mem_ball_self hδ)⟩ ⟨hy, hi h⟩
  · have hdist : δ ≤ dist x y := by rw [dist_comm]; exact le_of_not_gt h
    have hb : 2 * (M : ℝ) / δ ^ (α : ℝ) ≤ L :=
      (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (le_max_right _ _))
    have he : dist (f x) (f y) ≤ L * dist x y ^ (α : ℝ) := by
      calc
        _ ≤ ‖f x‖ + ‖f y‖ := dist_le_norm_add_norm _ _
        _ ≤ 2 * (M : ℝ) := by linarith [hm x hx, hm y hy]
        _ ≤ L * δ ^ (α : ℝ) := (div_le_iff₀ (by positivity)).mp hb
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hδ.le hdist α.coe_nonneg) L.coe_nonneg
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal he

open EllipticPdes.Sobolev

/-- Inverse transpose of the shear Jacobian acting on gradient coordinates. -/
def unshearGrad (j : Fin d) (a ξ : Fin d → ℝ) (k : Fin d) := ξ k - ξ j * a k

/-- The flattened quadratic form is uniformly elliptic on patches of bounded slope. -/
theorem unshear_coercive (j : Fin d) (a ξ : Fin d → ℝ) (ha : a j = 0)
    {M : ℝ} (hm : ∑ i, a i ^ 2 ≤ M) :
    ∑ i, ξ i ^ 2 ≤ (2 + 2 * M) * ∑ i, unshearGrad j a ξ i ^ 2 := by
  let w := unshearGrad j a ξ
  have hj : ξ j ^ 2 ≤ ∑ i, w i ^ 2 := by
    have h := Finset.single_le_sum (f := fun i => w i ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
    simpa [w, unshearGrad, ha] using h
  have hm0 := (Finset.sum_nonneg (fun i _ => sq_nonneg (a i))).trans hm
  calc
    _ ≤ ∑ i, (2 * w i ^ 2 + 2 * ξ j ^ 2 * a i ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold w unshearGrad
      nlinarith [sq_nonneg (ξ i - 2 * ξ j * a i)]
    _ = 2 * (∑ i, w i ^ 2) + 2 * ξ j ^ 2 * ∑ i, a i ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by
      have hl := mul_le_mul hm hj (sq_nonneg _) hm0
      change _ ≤ (2 + 2 * M) * ∑ i, w i ^ 2
      linarith

/-- Change variables in the Poisson weak identity on a graph patch.
The test on the original patch only needs one continuous derivative. -/
theorem poisson_shear {j : Fin d} {γ : E → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hind : IndepCoord j γ) {g : Fin d → E → ℝ} {f : E → ℝ}
    (hw : ∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x in Ω, ∑ i, g i x * partialD i ψ x = ∫ x in Ω, f x * ψ x)
    {φ : E → ℝ} (hφ : IsTestFn (shear j γ ⁻¹' Ω) φ) :
    ∫ y in shear j γ ⁻¹' Ω, ∑ i,
      unshearGrad j (fun k => partialD k γ y) (fun k => shearGrad j γ g k y) i *
      unshearGrad j (fun k => partialD k γ y) (fun k => partialD k φ y) i =
    ∫ y in shear j γ ⁻¹' Ω, f (shear j γ y) * φ y := by
  obtain ⟨ψ, hψ, hs, ht, he⟩ := exists_shear_pullback hγ hind hφ.1 hφ.2.1 hφ.2.2
  have hd := hγ.differentiable one_ne_zero
  have hc (k : Fin d) (y : E) :
      partialD k φ y = partialD k ψ (shear j γ y) +
        partialD j ψ (shear j γ y) * partialD k γ y := by
    simpa only [show (fun z => ψ (shear j γ z)) = φ from funext he] using
      partialD_comp_shear (j := j) hd (hψ.differentiable one_ne_zero) k y
  have hcv (F : E → ℝ) : ∫ y in shear j γ ⁻¹' Ω, F (shear j γ y) = ∫ x in Ω, F x :=
    (measurePreserving_shear hd hind).setIntegral_preimage_emb
      (measurableEmbedding_shear hγ.continuous hind) F Ω
  have h := hw ψ hψ hs ht
  rw [← hcv, ← hcv] at h
  simpa only [unshearGrad, shearGrad, hc, partialD_eq_zero_of_indepCoord hd hind,
    mul_zero, add_zero, add_sub_cancel_right, he] using h

/-- Combine local Lᵖ bounds with the p-sum of their constants. The finite
subcover is chosen before the function, exponent and bounds. -/
theorem global_lp {ι : Type*} (hb : Bornology.IsBounded Ω)
    (U : ι → Set E) (ho : ∀ i, IsOpen (U i)) (hU : closure Ω ⊆ ⋃ i, U i) :
    ∃ F : Finset ι, ∀ (f : E → ℝ) (p : ℝ≥0∞) (A : ι → ℝ≥0∞),
      p ≠ 0 → p ≠ ⊤ → AEStronglyMeasurable f (volume.restrict Ω) →
      (∀ i ∈ F, eLpNorm f p (volume.restrict (Ω ∩ U i)) ≤ A i) →
      eLpNorm f p (volume.restrict Ω) ≤ (∑ i ∈ F, A i ^ p.toReal) ^ (1 / p.toReal) := by
  obtain ⟨F, hF⟩ := global_power_integral hb U ho hU
  refine ⟨F, fun f p A hp ht hf hA => ?_⟩
  have hpos := ENNReal.toReal_pos hp ht
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht hf]
  refine ENNReal.rpow_le_rpow (hF f p.toReal _ ?_) (by positivity)
  intro i hi
  have h := ENNReal.rpow_le_rpow (hA i hi) hpos.le
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht
    (hf.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)),
    one_div, ENNReal.rpow_inv_rpow hpos.ne'] at h
  exact h

/-- A Hölder estimate in flattened coordinates transfers to the curved patch.
The distortion constant is uniform over fields on the same compact patch. -/
theorem chart_holder (c : C1Chart d) {K : Set E} (hk : IsCompact K) :
    ∃ L : ℝ≥0, ∀ (f : E → ℝ) (C α : ℝ≥0),
      HolderOnWith C α (f ∘ unflatten c) (unflatten c ⁻¹' K) →
      HolderOnWith (C * L ^ (α : ℝ)) α f K := by
  have hd : ContDiff ℝ 1 (unflatten c).symm :=
    (contDiff_shear (j := c.dir) (n := 1) c.graph_contDiff.neg).comp
      c.motion.toContinuousLinearEquiv.contDiff
  obtain ⟨L, hL⟩ := hd.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  refine ⟨L, fun f C α h => ?_⟩
  have hmap : MapsTo (unflatten c).symm K (unflatten c ⁻¹' K) := by
    intro y hy
    simpa only [mem_preimage, Homeomorph.apply_symm_apply] using hy
  simpa [Function.comp_def] using h.comp (holderOnWith_one.mpr hL) hmap

/-- Matrix of the flattened Dirichlet form in the coordinate basis. -/
def shearMatrix (j : Fin d) (γ : E → ℝ) (x : E) (i l : Fin d) : ℝ :=
  ∑ k, ((if k = i then 1 else 0) - (if j = i then 1 else 0) * partialD k γ x) *
    ((if k = l then 1 else 0) - (if j = l then 1 else 0) * partialD k γ x)

/-- The coefficient matrix represents precisely the transformed energy pairing. -/
theorem shearMatrix_form (j : Fin d) (γ : E → ℝ) (x : E) (ξ η : Fin d → ℝ) :
    ∑ i, ∑ l, shearMatrix j γ x i l * ξ i * η l =
      ∑ k, unshearGrad j (fun m => partialD m γ x) ξ k *
        unshearGrad j (fun m => partialD m γ x) η k := by
  let B := fun k i : Fin d =>
    ((if k = i then 1 else 0) - (if j = i then 1 else 0) * partialD k γ x)
  have h (v : Fin d → ℝ) (k : Fin d) :
      unshearGrad j (fun m => partialD m γ x) v k = ∑ i, B k i * v i := by
    simpa [B, sub_mul, Finset.sum_sub_distrib, ite_mul, unshearGrad] using
      congrArg (fun t => v k - t) (mul_comm (v j) (partialD k γ x))
  simp_rw [h, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k i => ∑ l, B k i * ξ i * (B k l * η l))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (f := fun k l => B k i * ξ i * (B k l * η l))]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [shearMatrix, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by unfold B; ring

/-- C³ charts give a C² coefficient matrix. -/
theorem shearMatrix_smooth (c : CkChart d 3) :
    ContDiff ℝ 2 (shearMatrix c.dir c.graph) := by
  have hg (k : Fin d) : ContDiff ℝ 2 (partialD k c.graph) :=
    (c.graph_contDiff.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro l
  unfold shearMatrix
  fun_prop

/-- A single Lipschitz constant controls all coefficients on a compact patch.
The same statement for the derivative permits first order coefficient estimates. -/
theorem shearMatrix_lipschitz (c : CkChart d 3) {K : Set E} (hk : IsCompact K) :
    ∃ L : ℝ≥0, LipschitzOnWith L (shearMatrix c.dir c.graph) K ∧
      LipschitzOnWith L (fderiv ℝ (shearMatrix c.dir c.graph)) K := by
  have h := shearMatrix_smooth c
  have h₁ := h.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have h₂ := h.fderiv_right (m := 1) (by norm_num)
  obtain ⟨L, hL⟩ := h₁.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  obtain ⟨M, hM⟩ := h₂.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  exact ⟨max L M, hL.weaken (le_max_left _ _), hM.weaken (le_max_right _ _)⟩

/-- A common radius works for freezing the coefficients at every centre
of a compact patch, including centres on the boundary. -/
theorem shearMatrix_freeze (c : CkChart d 3) {K : Set E} (hk : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x ∈ K, ∀ y ∈ K ∩ ball x r, ∀ i j,
      |shearMatrix c.dir c.graph y i j - shearMatrix c.dir c.graph x i j| < ε := by
  obtain ⟨r, hr, h⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous (shearMatrix_smooth c).continuous.continuousOn) ε hε
  refine ⟨r, hr, fun x hx y hy i j => ?_⟩
  have hdist := h y hy.1 x hx (mem_ball.mp hy.2)
  rw [dist_eq_norm] at hdist
  let A := shearMatrix c.dir c.graph y - shearMatrix c.dir c.graph x
  rw [← Real.norm_eq_abs]
  exact lt_of_le_of_lt ((norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)) hdist

end EllipticPdes.Regularity
