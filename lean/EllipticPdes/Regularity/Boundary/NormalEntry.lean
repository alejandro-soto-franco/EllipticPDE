/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.TangentialLimit
public import EllipticPdes.Regularity.Boundary.WeakQuotientRule

/-! # Recovering the normal Hessian entry from the flux equation -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticPdes.Sobolev Metric
open scoped Topology RealInnerProductSpace NNReal ENNReal
open Set Filter EllipticPdes.Extension EllipticPdes.Classical
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- Local square integrability of a component and one weak derivative. -/
def HasPatchPartial (U : Set E) (i : Fin (d+1)) (v : E → ℝ) : Prop :=
  MemLp v 2 (volume.restrict U) ∧
  ∃ z : E → ℝ, MemLp z 2 (volume.restrict U) ∧ ∀ φ, IsTestFn U φ →
    (∫ x in U, v x * partialD i φ x) = - ∫ x in U, z x * φ x

variable {U : Set (EuclideanSpace ℝ (Fin (d+1)))} {i : Fin (d+1)} {v w : EuclideanSpace ℝ (Fin (d+1)) → ℝ}

private theorem patch_integrable {φ : E → ℝ} (t : IsTestFn U φ)
    (hv : MemLp v 2 (volume.restrict U)) :
    IntegrableOn (fun x => v x * φ x) U volume :=
  hv.integrable_mul t.memLp

theorem HasPatchPartial.add (hv : HasPatchPartial U i v) (hw : HasPatchPartial U i w) :
    HasPatchPartial U i (v+w) := by
  obtain ⟨ha,p,hp,hd⟩ := hv
  obtain ⟨hb,q,hq,he⟩ := hw
  refine ⟨ha.add hb,p+q,hp.add hq,?_⟩
  intro φ t
  simp only [Pi.add_apply,add_mul]
  rw [integral_add (patch_integrable (t.partialD i) ha) (patch_integrable (t.partialD i) hb),
    integral_add (patch_integrable t hp) (patch_integrable t hq),hd φ t,he φ t,neg_add]

theorem HasPatchPartial.neg (hv : HasPatchPartial U i v) :
    HasPatchPartial U i (-v) := by
  obtain ⟨ha,p,hp,hd⟩ := hv
  refine ⟨ha.neg,-p,hp.neg,?_⟩
  intro φ t
  simp only [Pi.neg_apply,neg_mul,integral_neg,hd φ t]

theorem HasPatchPartial.sum {ι : Type} [Fintype ι] {f : ι → E → ℝ}
    (h : ∀ j, HasPatchPartial U i (f j)) :
    HasPatchPartial U i (fun x => ∑ j, f j x) := by
  classical
  have hs (s : Finset ι) : HasPatchPartial U i (∑ j ∈ s, f j) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨MemLp.zero,0,MemLp.zero,by simp⟩
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact (h j).add ih
  simpa only [← Finset.sum_apply] using hs Finset.univ

/-- Localise the coefficient before applying the weak product rule.
Only its values on the half-ball enter the result. -/
theorem patch_product_rule {r : ℝ} (hr : 0 < r) {p : E → ℝ}
    (h : MemLp v 2 (volume.restrict (halfBall d r)))
    (hp : MemLp p 2 (volume.restrict (halfBall d r)))
    (hd : ∀ φ, IsTestFn (halfBall d r) φ →
      (∫ x in halfBall d r, v x * partialD i φ x) = - ∫ x in halfBall d r, p x * φ x)
    {a : E → ℝ} (ha : ContDiff ℝ 1 a) :
    let z := fun x => partialD i a x * v x + a x * p x
    MemLp (fun x => a x * v x) 2 (volume.restrict (halfBall d r)) ∧
    MemLp z 2 (volume.restrict (halfBall d r)) ∧ ∀ φ, IsTestFn (halfBall d r) φ →
      (∫ x in halfBall d r, a x * v x * partialD i φ x) =
        - ∫ x in halfBall d r, z x * φ x := by
  intro z₀
  let μ := volume.restrict (halfBall d r)
  obtain ⟨χ,hχ,hnear,hone,_⟩ := exists_tangentialCutoff (d := d) (show 0 < 2*r by positivity)
  let b := fun x => χ x * a x
  have hc : ContDiff ℝ 1 b := (hχ.1.of_le (by simp)).mul ha
  have hs : HasCompactSupport b := hχ.2.1.mul_right
  have hb : MemLp b ∞ μ := hc.continuous.memLp_of_hasCompactSupport hs
  have hc' := hc.continuous_partialD one_ne_zero i
  have hs' := hs.partialD i
  have hb' : MemLp (partialD i b) ∞ μ := hc'.memLp_of_hasCompactSupport hs'
  have he : ∀ᵐ x ∂μ, b x = a x := by
    filter_upwards [ae_restrict_mem (measurableSet_halfBall d r)] with x hx
    have ht : x ∈ halfBall d (2*r/2) := by rwa [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    have hx' : χ x = 1 := hone (subset_closure ht)
    simp [b,hx']
  have hu : MemLp (fun x => a x * v x) 2 μ :=
    (show MemLp (fun x => b x * v x) 2 μ from hb.fun_mul h).ae_eq
      (he.mono fun x hx => by simp [hx])
  let z := fun x => partialD i b x * v x + b x * p x
  have hz : MemLp z 2 μ :=
    (show MemLp (fun x => partialD i b x * v x) 2 μ from hb'.fun_mul h).add (hb.fun_mul hp)
  have hweak : HasWeakDerivOn (halfBall d r) i (h.toLp _) (hp.toLp _) := by
    intro φ hφ hs hsub
    refine Eq.trans (integral_congr_ae ?_) ((hd φ ⟨hφ,hs,hsub⟩).trans
      (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [h.coeFn_toLp] with x hx
      rw [hx]
    · filter_upwards [hp.coeFn_toLp] with x hx
      rw [hx]
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hc.continuous
  obtain ⟨N,hN⟩ := hs'.exists_bound_of_continuous hc'
  have hprod := HasWeakDerivOn.mul_isWkInfty_left i hweak hc.continuous.measurable
    hc'.measurable (hasWeakPartial_partialD hc i) (ae_of_all _ hM) (ae_of_all _ hN)
    (hu.toLp _) (by
      filter_upwards [hu.coeFn_toLp,h.coeFn_toLp,he] with x hx hy ha'
      rw [hx,hy,ha']) (hz.toLp _) (by
      filter_upwards [hz.coeFn_toLp,h.coeFn_toLp,hp.coeFn_toLp] with x hx hy ht
      rw [hx,hy,ht])
  have heq : z =ᵐ[μ] z₀ := by
    filter_upwards [ae_restrict_mem (measurableSet_halfBall d r)] with x hx
    have hball : x ∈ closedBall (0 : E) (2*r/2) := by
      rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact ball_subset_closedBall hx.1
    have hloc : b =ᶠ[𝓝 x] a := by
      filter_upwards [hnear.filter_mono (nhds_le_nhdsSet hball)] with y hy
      simp [b,hy]
    simp only [z,z₀,partialD,hloc.fderiv_eq,hloc.eq_of_nhds]
  refine ⟨hu,hz.ae_eq heq,?_⟩
  intro φ t
  refine Eq.trans (integral_congr_ae ?_) ((hprod φ t.1 t.2.1 t.2.2).trans
    (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [hu.coeFn_toLp] with x hx
    rw [hx]
  · filter_upwards [hz.coeFn_toLp,heq] with x hx hy
    rw [hx,hy]

/-- Forget the explicit representative in the local product rule. -/
theorem HasPatchPartial.mul {r : ℝ} (hr : 0 < r)
    (hv : HasPatchPartial (halfBall d r) i v) {a : E → ℝ} (ha : ContDiff ℝ 1 a) :
    HasPatchPartial (halfBall d r) i (fun x => a x * v x) := by
  obtain ⟨h,p,hp,hd⟩ := hv
  obtain ⟨hu,hz,he⟩ := patch_product_rule hr h hp hd ha
  exact ⟨hu,_,hz,he⟩

/-- The equation identifies the missing normal derivative of the
flux by subtracting its tangential divergence from the source. -/
theorem flux_normal_identity {F : Fin (d+1) → E → ℝ} {f : E → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hF : ∀ j, MemLp (F j) 2 (volume.restrict U))
    {z : Fin d → E → ℝ} (hz : ∀ k, MemLp (z k) 2 (volume.restrict U))
    (he : ∀ k φ, IsTestFn U φ → (∫ x in U, F k.succ x * partialD k.succ φ x) =
      - ∫ x in U, z k x * φ x)
    (hw : ∀ φ, IsTestFn U φ → (∫ x, ∑ j, F j x * partialD j φ x) = ∫ x, f x * φ x) :
    let p := -(f + fun x => ∑ k, z k x)
    MemLp p 2 (volume.restrict U) ∧ ∀ φ, IsTestFn U φ →
      (∫ x in U, F 0 x * partialD 0 φ x) = - ∫ x in U, p x * φ x := by
  have hm : MemLp (fun x => ∑ k, z k x) 2 (volume.restrict U) :=
    memLp_finsetSum _ fun k _ => hz k
  refine ⟨(hf.add hm).neg, ?_⟩
  intro φ t
  have h := hw φ t
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun x hx => ?_),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (f := fun x => f x * φ x)
      (fun x hx => ?_)] at h
  · rw [integral_finsetSum _ (fun j _ => patch_integrable (t.partialD j) (hF j)),
      Fin.sum_univ_succ] at h
    simp_rw [fun k => he k φ t, Finset.sum_neg_distrib] at h
    simp only [Pi.neg_apply,Pi.add_apply,neg_mul,integral_neg,neg_neg,add_mul]
    rw [integral_add (patch_integrable t hf) (patch_integrable t hm)]
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ (fun k _ => patch_integrable t (hz k))]
    linarith
  · rw [image_eq_zero_of_notMem_tsupport (mt (@t.2.2 x) hx),mul_zero]
  · apply Finset.sum_eq_zero
    intro j _
    exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
      fun hy => hx (t.2.2 (tsupport_partialD_subset j φ hy)))

/-- Existence form of the normal flux identity. -/
theorem flux_normal_partial {F : Fin (d+1) → E → ℝ} {f : E → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hF : ∀ j, MemLp (F j) 2 (volume.restrict U))
    (ht : ∀ k : Fin d, HasPatchPartial U k.succ (F k.succ))
    (hw : ∀ φ, IsTestFn U φ → (∫ x, ∑ j, F j x * partialD j φ x) = ∫ x, f x * φ x) :
    HasPatchPartial U 0 (F 0) := by
  choose z hz he using fun k => (ht k).2
  exact ⟨hF 0,_,flux_normal_identity hf hF hz he hw⟩

/-- Solve for the pure normal derivative in a variable coefficient
equation. Mixed derivatives and the normal flux suffice. -/
theorem normal_entry {r : ℝ} (hr : 0 < r)
    {A : E → Fin (d+1) → Fin (d+1) → ℝ} (ha : ∀ i j, ContDiff ℝ 1 (fun x => A x i j))
    (hn : ∀ x, A x 0 0 ≠ 0) {G : Fin (d+1) → E → ℝ}
    (hm : ∀ k : Fin d, HasPatchPartial (halfBall d r) 0 (G k.succ))
    (hf : HasPatchPartial (halfBall d r) 0 (fun x => ∑ i, A x i 0 * G i x)) :
    HasPatchPartial (halfBall d r) 0 (G 0) := by
  have hs := HasPatchPartial.sum (fun k : Fin d => (hm k).mul hr (ha k.succ 0))
  have h := (hf.add hs.neg).mul hr ((ha 0 0).inv hn)
  convert h using 1
  funext x
  simp only [Pi.add_apply,Pi.neg_apply,Pi.inv_apply,Fin.sum_univ_succ,add_neg_cancel_right]
  field_simp [hn x]

/-- Every component of the flattened gradient has every first weak
partial in L² on a smaller half-ball. The radius is independent of
the weak solution and of the size of the bounded forcing. -/
theorem dirichlet_patch_hessian (c : CkChart (d+1) 3) (hc : c.dir = 0)
    (hn : ∀ i j, shearMatrix 0 c.graph 0 i j = if i = j then 1 else 0)
    {ρ : ℝ} (hr : 0 < ρ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ ρ / 8 ∧
    ∀ {Ω : Set E}, MeasurableSet Ω →
    (∀ x ∈ ball (0 : E) ρ, shear 0 c.graph x ∈ Ω ↔ x ∈ halfSpace 0) →
    ∀ (u : H01 Ω) {f : E → ℝ}, AEStronglyMeasurable (f ∘ shear 0 c.graph) volume →
    (∃ B : ℝ, ∀ x ∈ halfBall d (ρ / 2), |f (shear 0 c.graph x)| ≤ B) →
    (∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x in Ω, ∑ i : Fin (d+1), (u : H1amb Ω) i.succ x * partialD i ψ x =
        ∫ x in Ω, f x * ψ x) →
    let G := shearGrad 0 c.graph (fun i => ⇑((u : H1amb Ω) i.succ))
    ∀ i j, HasPatchPartial (halfBall d s) j (G i) := by
  obtain ⟨s,hs,hsρ,ht⟩ := dirichlet_tangential_hessian c hc hn hr
  refine ⟨s,hs,hsρ,?_⟩
  intro Ω ho hpatch u f hf hB hw G
  have htan := ht ho hpatch u hf hB hw
  have hind := c.graph_indep
  rw [hc] at hind
  have hc' : ContDiff ℝ 1 c.graph := c.graph_contDiff.of_le (by norm_num)
  let V := halfBall d s
  let μ := volume.restrict V
  have hsub : V ⊆ ball 0 ρ := fun _ hx => ball_subset_ball (by linarith : s ≤ ρ) hx.1
  obtain ⟨_,Y,_,_,hy⟩ := dirichlet_patch ho u hc' hind hr hpatch
  have hg (i) : MemLp (G i) 2 μ := by
    apply ((Lp.memLp (Y i)).mono_measure (Measure.restrict_mono hsub le_rfl)).ae_eq
    filter_upwards [ae_restrict_of_ae hy,ae_restrict_mem (measurableSet_halfBall d s)] with x hx hu
    exact (hx ⟨hsub hu,hu.2⟩).2 i
  have hmix (k : Fin d) (i : Fin (d+1)) :
      HasPatchPartial V k.succ (G i) ∧ HasPatchPartial V i (G k.succ) := by
    obtain ⟨z,hz⟩ := htan k i
    exact ⟨⟨hg i,z,(Lp.memLp z).restrict _,fun φ t => (hz φ t).1⟩,
      ⟨hg k.succ,z,(Lp.memLp z).restrict _,fun φ t => (hz φ t).2⟩⟩
  let A := shearMatrix 0 c.graph
  have hA (i j) : ContDiff ℝ 1 (fun x => A x i j) := by
    have h := shearMatrix_smooth c
    rw [hc] at h
    exact (contDiff_pi.mp (contDiff_pi.mp h i) j).of_le (by norm_num)
  have hdiag (x : E) : A x 0 0 ≠ 0 := by
    let b := fun i => (if i = (0 : Fin (d+1)) then (1 : ℝ) else 0) - partialD i c.graph x
    have h := Finset.single_le_sum (f := fun i => (b i)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ (0 : Fin (d+1)))
    have hl : 1 ≤ A x 0 0 := by
      simpa [A,shearMatrix,b,sq,partialD_eq_zero_of_indepCoord
        (hc'.differentiable one_ne_zero) hind] using h
    linarith
  let F := fun j x => ∑ i, A x i j * G i x
  have hF (j) : MemLp (F j) 2 μ := by
    apply memLp_finsetSum
    intro i _
    obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : E) s).exists_bound_of_continuousOn
      (hA i j).continuous.continuousOn
    have hm : MemLp (fun x => A x i j) ∞ μ :=
      memLp_top_of_bound (hA i j).continuous.aestronglyMeasurable M
        ((ae_restrict_mem (measurableSet_halfBall d s)).mono fun x hx =>
          hM x (ball_subset_closedBall hx.1))
    exact hm.fun_mul (hg i)
  have hft (k : Fin d) : HasPatchPartial V k.succ (F k.succ) :=
    HasPatchPartial.sum fun i => (hmix k i).1.mul hs (hA i k.succ)
  have hf' : MemLp (f ∘ shear 0 c.graph) 2 μ := by
    obtain ⟨B,hb⟩ := hB
    have : IsFiniteMeasure μ :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact (measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top⟩
    apply MemLp.of_bound hf.restrict B
    filter_upwards [ae_restrict_mem (measurableSet_halfBall d s)] with x hx
    exact hb x ⟨ball_subset_ball (by linarith : s ≤ ρ/2) hx.1,hx.2⟩
  have hp : V ⊆ shear 0 c.graph ⁻¹' Ω := fun x hx => (hpatch x (hsub hx)).mpr hx.2
  have hnormal := flux_normal_partial hf' hF hft (chart_flux_weak hc' hind hp hw)
  intro i j
  induction j using Fin.cases with
  | succ k => exact (hmix k i).1
  | zero =>
    induction i using Fin.cases with
    | succ k => exact (hmix k 0).2
    | zero => exact normal_entry hs hA hdiag (fun k => (hmix k 0).2) hnormal

end EllipticPdes.Regularity
