/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.PatchPotential
public import EllipticPdes.Extension.Translate
public import EllipticPdes.Sobolev.H01Lattice

/-! # Admissible gradients at the flat boundary -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticPdes.Sobolev Metric
open scoped Topology
open Set Filter EllipticPdes.Extension EllipticPdes.Embedding
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- Extend a restricted function by zero when the representative
already vanishes outside the set. -/
private theorem extend_repr {U : Set E} (hm : MeasurableSet U) {v : L2D U}
    {f : E → ℝ} (he : ⇑v =ᵐ[volume.restrict U] f) (hz : ∀ x ∉ U, f x = 0) :
    ⇑(extendL2 hm v) =ᵐ[volume] f := by
  filter_upwards [coeFn_extendL2 hm v, (ae_restrict_iff' hm).mp he] with x hx hy
  rw [hx]
  by_cases hu : x ∈ U
  · rw [indicator_of_mem hu, hy hu]
  rw [indicator_of_notMem hu, hz x hu]

/-- The zero extension of the gradient of any H¹₀ function belongs
to the closed space used in the flux projection. -/
theorem patch_gradient_of_H01 {U : Set E} (hm : MeasurableSet U)
    {v : H1amb U} (hv : v ∈ H01 U) :
    WithLp.toLp 2 (fun i : Fin (d+1) => extendL2 hm (v i.succ)) ∈
      (patchGradients U).topologicalClosure := by
  let A : H1amb U →ₗ[ℝ] FluxL2 d :=
    { toFun := fun w => WithLp.toLp 2 fun i => extendL2 hm (w i.succ)
      map_add' := by intro x y; apply PiLp.ext; intro i; simp
      map_smul' := by intro a x; apply PiLp.ext; intro i; simp }
  have ha : Continuous A := by
    exact (PiLp.continuous_toLp 2 (fun _ : Fin (d+1) => EucL2 (d+1))).comp
      (continuous_pi fun i => (extendL2 hm).continuous.comp
        (PiLp.continuous_apply 2 (fun _ : Fin (d+2) => L2D U) i.succ))
  have hle : H01 U ≤ Submodule.comap A (patchGradients U).topologicalClosure := by
    apply Submodule.topologicalClosure_minimal
    · rw [Submodule.span_le]
      rintro _ ⟨φ,t,rfl⟩
      apply Submodule.le_topologicalClosure
      refine ⟨φ,t,?_⟩
      apply PiLp.ext
      intro i
      have hp : MemLp (partialD i φ) 2 volume :=
        (t.continuous_partialD i).memLp_of_hasCompactSupport (t.hasCompactSupport_partialD i)
      change hp.toLp _ = extendL2 hm (t.testGraph i.succ)
      rw [t.testGraph_succ]
      apply Lp.ext
      exact hp.coeFn_toLp.trans (extend_repr hm (t.coeFn_partialCls i) fun _ hx =>
        image_eq_zero_of_notMem_tsupport fun hy =>
          hx (t.2.2 (tsupport_partialD_subset i φ hy))).symm
    · exact (patchGradients U).isClosed_topologicalClosure.preimage ha
  exact hle hv

/-- Move a compactly supported potential strictly inside the patch.
The weak gradient translates with it. -/
private theorem shifted_patch {U : Set E} (hu : IsOpen U)
    {w : E → ℝ} {g : Fin (d+1) → E → ℝ} (hw : MemLp w 2 volume)
    (hg : ∀ i, MemLp (g i) 2 volume) (hd : HasWeakGradOn univ w g)
    {K : Set E} (hk : IsCompact K) (hs : ∀ x ∉ K, w x = 0 ∧ ∀ i, g i x = 0)
    (v : E) (hv : ∀ x : E, x + v ∈ K → x ∈ U) :
    WithLp.toLp 2 (fun i => transL2 v ((hg i).toLp _)) ∈
      (patchGradients U).topologicalClosure := by
  have hm := measurePreserving_add_right (volume : Measure E) v
  have ht := hasWeakGradOn_comp_translate hd v
  rw [preimage_univ] at ht
  let S := (fun x : E => x + v) ⁻¹' K
  have hc : IsCompact S := (Homeomorph.addRight v).isCompact_preimage.mpr hk
  have hsub : tsupport (fun x => w (x + v)) ⊆ S := by
    apply closure_minimal _ hc.isClosed
    exact fun x hx => by_contra fun hn => hx (hs _ hn).1
  have hq := mem_H01_of_hasCompactSupport hu ht (hw.comp_measurePreserving hm)
    (fun i => (hg i).comp_measurePreserving hm) (hc.of_isClosed_subset isClosed_closure hsub)
    (hsub.trans fun x => hv x)
  have ha := patch_gradient_of_H01 hu.measurableSet hq
  refine Eq.mpr (congrArg (fun z : FluxL2 d => z ∈ (patchGradients U).topologicalClosure) ?_) ha
  apply PiLp.ext
  intro i
  simp only [Fin.cons_succ]
  apply Lp.ext
  refine (coeFn_transLp volume v _).trans ?_
  refine (hm.quasiMeasurePreserving.ae_eq_comp (hg i).coeFn_toLp).trans ?_
  exact (extend_repr hu.measurableSet
    (((hg i).comp_measurePreserving hm).mono_measure Measure.restrict_le_self).coeFn_toLp
      fun x hx => (hs _ (mt (hv x) hx)).2 i).symm

/-- A whole-space weak potential supported on the closed upper side
may touch the flat face. Translate inward and pass to the L² limit. -/
theorem patch_gradient_at_plane {r : ℝ} {K : Set E} (hk : IsCompact K)
    (hb : K ⊆ ball 0 r) (hp : ∀ x ∈ K, 0 ≤ x 0)
    {w : EucL2 (d+1)} {G : FluxL2 d} (hd : ∀ i, HasWeakDeriv i w (G i))
    (hz : ∀ᵐ x ∂volume, x ∉ K → w x = 0 ∧ ∀ i, G i x = 0) :
    G ∈ (patchGradients (halfBall d r)).topologicalClosure := by
  let p := K.indicator (⇑w)
  let g := fun i => K.indicator (⇑(G i))
  have he : ⇑w =ᵐ[volume] p := by
    filter_upwards [hz] with x hx
    by_cases h : x ∈ K
    · exact (indicator_of_mem h _).symm
    · exact (hx h).1.trans (indicator_of_notMem h _).symm
  have hg (i) : ⇑(G i) =ᵐ[volume] g i := by
    filter_upwards [hz] with x hx
    by_cases h : x ∈ K
    · exact (indicator_of_mem h _).symm
    · exact ((hx h).2 i).trans (indicator_of_notMem h _).symm
  have hgrad : HasWeakGradOn univ (⇑w) (fun i => ⇑(G i)) := by
    intro φ hφ hs _ i
    simpa using hd i φ hφ hs
  have hpg : HasWeakGradOn univ p g :=
    hgrad.congr_ae (ae_restrict_of_ae he) (fun i => ae_restrict_of_ae (hg i))
  have hm (i) := (Lp.memLp (G i)).ae_eq (hg i)
  let v := fun t : ℝ => hshift (0 : Fin (d+1)) (-t)
  have hv : Tendsto v (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous v := by unfold v hshift; fun_prop
    exact (h.tendsto' 0 0 (by simp [v, hshift])).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t => WithLp.toLp 2 fun i => transL2 (v t) (G i))
      (𝓝[>] 0) (𝓝 G) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (d+1) => EucL2 (d+1))).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i => (tendsto_transL2_zero (G i)).comp hv)
  obtain ⟨s,hs,hsub⟩ := exists_lt_subset_ball hk.isClosed hb
  apply (patchGradients (halfBall d r)).isClosed_topologicalClosure.mem_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, hv.eventually (ball_mem_nhds 0 (sub_pos.mpr hs))]
    with t ht hsmall
  have hu (x : E) (hx : x + v t ∈ K) : x ∈ halfBall d r := by
    constructor
    · rw [mem_ball_zero_iff]
      have h := norm_sub_le (x + v t) (v t)
      rw [add_sub_cancel_right] at h
      linarith [mem_ball_zero_iff.mp (hsub hx), mem_ball_zero_iff.mp hsmall]
    · have h := hp _ hx
      simp [v, hshift, PiLp.add_apply, PiLp.smul_apply] at h
      change 0 < x 0
      linarith [show 0 < t from ht]
  have ha := shifted_patch (isOpen_halfBall d r) ((Lp.memLp w).ae_eq he) hm hpg hk
    (fun x hx => ⟨indicator_of_notMem hx _, fun i => indicator_of_notMem hx _⟩) (v t) hu
  have heq (i) : (hm i).toLp _ = G i := Lp.ext ((hm i).coeFn_toLp.trans (hg i).symm)
  simp only [heq] at ha
  exact ha

open scoped ENNReal

/-- Multiply a whole-space potential by a smooth cutoff and retain the
two terms of the weak product rule separately. -/
theorem cutoff_gradient {r : ℝ} {χ : E → ℝ} (hc : IsTestFn (ball 0 r) χ)
    {w : EucL2 (d+1)} {H : FluxL2 d} (hd : ∀ i, HasWeakDeriv i w (H i)) :
    ∃ (p : EucL2 (d+1)) (V Z : FluxL2 d), (∀ i, HasWeakDeriv i p (V i)) ∧
      (∀ᵐ x ∂volume, p x = χ x * w x) ∧
      (∀ i, ∀ᵐ x ∂volume, Z i x = partialD i χ x * w x) ∧
      (∀ i, ∀ᵐ x ∂volume, V i x = χ x * H i x + Z i x) := by
  have hm : MemLp χ ∞ volume := hc.1.continuous.memLp_of_hasCompactSupport hc.2.1
  have hz (i) : MemLp (fun x => partialD i χ x * w x) 2 volume :=
    ((hc.continuous_partialD i).memLp_of_hasCompactSupport (p := ∞)
      (hc.hasCompactSupport_partialD i)).fun_mul (Lp.memLp w)
  have hp : MemLp (fun x => χ x * w x) 2 volume := hm.fun_mul (Lp.memLp w)
  have hv (i) := (hz i).add (hm.fun_mul (Lp.memLp (H i)))
  let Z : FluxL2 d := WithLp.toLp 2 fun i => (hz i).toLp _
  let V : FluxL2 d := WithLp.toLp 2 fun i => (hv i).toLp _
  refine ⟨hp.toLp _, V, Z, ?_, hp.coeFn_toLp, fun i => (hz i).coeFn_toLp, ?_⟩
  · intro i
    let P := restrictL2 (Ω := (univ : Set E)) w
    let D := restrictL2 (Ω := (univ : Set E)) (H i)
    have he (z : EucL2 (d+1)) : ⇑(restrictL2 (Ω := (univ : Set E)) z) =ᵐ[volume] ⇑z := by
      simpa using coeFn_restrictL2 (Ω := (univ : Set E)) z
    have he' (z : EucL2 (d+1)) :
        ⇑(extendL2 MeasurableSet.univ (restrictL2 z)) =ᵐ[volume] ⇑z :=
      extend_repr MeasurableSet.univ (coeFn_restrictL2 z) (by simp)
    have hpd : HasWeakDerivOn univ i P D := by
      intro φ hφ hs _
      rw [setIntegral_univ, setIntegral_univ]
      refine Eq.trans (integral_congr_ae ?_) ((hd i φ hφ hs).trans (congrArg Neg.neg
        (integral_congr_ae ?_)))
      · filter_upwards [he w] with x hx
        simp only [P, hx]
      · filter_upwards [he (H i)] with x hx
        simp only [D, hx]
    have ht : IsTestFn univ χ := ⟨hc.1,hc.2.1,subset_univ _⟩
    apply hasWeakDeriv_extend_mulTest MeasurableSet.univ ht hpd
    · filter_upwards [hp.coeFn_toLp, he' w] with x hx hy
      simp only [P, hx, hy]
    · filter_upwards [(hv i).coeFn_toLp, he' w, he' (H i)] with x hx hy hy'
      change (hv i).toLp _ x = _
      simp only [P,D,hx,hy,hy',Pi.add_apply]
  · intro i
    filter_upwards [(hv i).coeFn_toLp, (hz i).coeFn_toLp] with x hx hy
    change (hv i).toLp _ x = _ + (hz i).toLp _ x
    rw [hx,hy,Pi.add_apply,add_comm]

/-- Construct the two cutoff gradients and estimate the cost of
differentiating the cutoff. The potential and gradient vanish below
the plane, so the squared cutoff is admissible on the half-ball. -/
theorem cutoff_pair {r : ℝ} {χ : E → ℝ} (hc : IsTestFn (ball 0 r) χ)
    {w : EucL2 (d+1)} {H : FluxL2 d} (hd : ∀ i, HasWeakDeriv i w (H i))
    (hz : ∀ᵐ x ∂volume, x 0 < 0 → w x = 0 ∧ ∀ i, H i x = 0) :
    ∃ V T Z : FluxL2 d, T ∈ (patchGradients (halfBall d r)).topologicalClosure ∧
      (∀ i, ∀ᵐ x ∂volume, V i x = χ x * H i x + Z i x) ∧
      (∀ i, ∀ᵐ x ∂volume, T i x = χ x * (V i x + Z i x)) ∧
      (∀ i, ∀ᵐ x ∂volume, Z i x = partialD i χ x * w x) ∧
      ‖Z‖ ≤ Real.sqrt (∑ i, (hc.partialSupNorm i)^2) * ‖w‖ := by
  obtain ⟨p,V,Z,hp,he,hz₁,hv⟩ := cutoff_gradient hc hd
  obtain ⟨q,T,Y,hq,hf,hy,ht⟩ := cutoff_gradient hc hp
  have hT (i) : ∀ᵐ x ∂volume, T i x = χ x * (V i x + Z i x) := by
    filter_upwards [ht i, hy i, he, hz₁ i] with x ha hb hd' hZ
    rw [ha,hb,hd',hZ]
    ring
  refine ⟨V,T,Z,?_,hv,hT,hz₁,?_⟩
  · let K := tsupport χ ∩ {x : E | 0 ≤ x 0}
    have hk : IsCompact K := hc.2.1.isCompact.inter_right (isClosed_le continuous_const
      (EuclideanSpace.proj (0 : Fin (d+1)) : E →L[ℝ] ℝ).continuous)
    apply patch_gradient_at_plane hk (inter_subset_left.trans hc.2.2) (fun _ hx => hx.2) hq
    filter_upwards [hf, he, ae_all_iff.mpr hT, ae_all_iff.mpr hv, ae_all_iff.mpr hz₁,
      hz] with x h₁ h₂ h₃ h₄ h₅ h₆ hx
    by_cases h : x ∈ tsupport χ
    · have ha := h₆ (lt_of_not_ge fun hn => hx ⟨h,hn⟩)
      simp only [h₁,h₂,h₃,h₄,h₅,ha.1,ha.2,mul_zero,add_zero,true_and,implies_true]
    · simp [h₁,h₃,image_eq_zero_of_notMem_tsupport h]
  · have hb (i) : ‖Z i‖ ≤ hc.partialSupNorm i * ‖w‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hz₁ i] with x hx
      rw [hx,norm_mul]
      exact mul_le_mul_of_nonneg_right (hc.abs_partialD_le i x) (norm_nonneg _)
    apply le_of_sq_le_sq _ (by positivity)
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb i) 2

/-- The cutoff cost for a tangential quotient is independent of the
step. The remaining term M measures the projected equation error. -/
theorem quotient_inner_energy {r : ℝ} (hr : 0 < r) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {u : EucL2 (d+1)} {Q : FluxL2 d},
      (∀ i, HasWeakDeriv i u (Q i)) →
      (∀ᵐ x ∂volume, x 0 < 0 → u x = 0 ∧ ∀ i, Q i x = 0) →
      ∀ (k : Fin d) (h M : ℝ),
      let H := quotientGradient Q k h
      (∀ (V T Z : FluxL2 d) (χ : E → ℝ),
        T ∈ (patchGradients (halfBall d r)).topologicalClosure →
        AEStronglyMeasurable χ volume → (∀ x, |χ x| ≤ 1) →
        (∀ i, ∀ᵐ x ∂volume, V i x = χ x * H i x + Z i x) →
        (∀ i, ∀ᵐ x ∂volume, T i x = χ x * (V i x + Z i x)) →
        ‖V‖ ≤ M + 3 * ‖Z‖) →
      (∑ i, ∫ x in halfBall d (r/2), (H i x)^2) ≤ (M + A * ‖Q k.succ‖)^2 := by
  obtain ⟨χ,hc,hone,_,hχ⟩ := exists_tangentialCutoff (d := d) hr
  let A := Real.sqrt (∑ i, (hc.partialSupNorm i)^2)
  refine ⟨3 * A, by unfold A; positivity, ?_⟩
  intro u Q hq hz k h M H htest
  let w := diffQuot k.succ h u
  let v := hshift k.succ h
  have hd (i) : HasWeakDeriv i w (H i) := weakDeriv_diffQuot (hq i) k.succ h
  have hw : ∀ᵐ x ∂volume, x 0 < 0 → w x = 0 ∧ ∀ i, H i x = 0 := by
    filter_upwards [hz, ae_comp_add_right v hz, coeFn_diffQuot k.succ h u,
      ae_all_iff.mpr (fun i => coeFn_diffQuot k.succ h (Q i))] with x hx hy hu hg ha
    have hv : v 0 = 0 := by simp [v, hshift, PiLp.smul_apply]
    have hb : (x + v) 0 < 0 := by simpa [PiLp.add_apply,hv] using ha
    constructor
    · exact hu.trans (by simp [← show v = hshift k.succ h from rfl, (hy hb).1, (hx ha).1])
    · intro i
      exact (hg i).trans (by simp [← show v = hshift k.succ h from rfl, (hy hb).2, (hx ha).2])
  obtain ⟨V,T,Z,hT,hV,hZ,he,hn⟩ := cutoff_pair hc hd hw
  have hb := htest V T Z χ hT hc.1.continuous.aestronglyMeasurable (fun x => (abs_of_nonneg (hχ x).1).le.trans (hχ x).2) hV hZ
  have hbound : ‖V‖ ≤ M + 3 * A * ‖Q k.succ‖ := by
    rw [mul_assoc]
    refine hb.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _)
    exact hn.trans (mul_le_mul_of_nonneg_left
      (norm_diffQuot_le_of_hasWeakDeriv _ _ _ (hq k.succ) h) (Real.sqrt_nonneg _))
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hbound 2)
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i _
  rw [L2.norm_sq_eq_integral_sq]
  refine le_trans ?_ (setIntegral_le_integral (s := halfBall d (r/2))
    (Lp.memLp (V i)).integrable_sq (ae_of_all _ fun _ => sq_nonneg _))
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_halfBall d (r/2)),
    ae_restrict_of_ae (hV i), ae_restrict_of_ae (he i)] with x hx hy hz'
  have hc' : χ =ᶠ[𝓝 x] fun _ => 1 :=
    hone.filter_mono (nhds_le_nhdsSet (ball_subset_closedBall hx.1))
  have hzero : partialD i χ x = 0 := by rw [partialD, hc'.fderiv_eq]; simp
  simp [hy,hz',hzero,hc'.eq_of_nhds]

end EllipticPdes.Regularity
