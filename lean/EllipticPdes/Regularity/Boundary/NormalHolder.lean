/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.NormalEntry

/-! # Hölder recovery for the normal entry on a curved patch -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticPdes.Sobolev Metric
open scoped Topology RealInnerProductSpace NNReal ENNReal
open Set Filter EllipticPdes.Extension EllipticPdes.Classical
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- A Hölder field with a finite constant on the closed half-ball. -/
def PatchHolder (d : ℕ) (r : ℝ) (α : ℝ≥0) (v : EuclideanSpace ℝ (Fin (d+1)) → ℝ) :=
  ∃ C : ℝ≥0, HolderOnWith C α v (closure (halfBall d r))

variable {r : ℝ} {α : ℝ≥0} {v w : EuclideanSpace ℝ (Fin (d+1)) → ℝ}

private theorem compact_patch (d : ℕ) (r : ℝ) : IsCompact (closure (halfBall d r)) :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    (closure_minimal (Set.inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall)

theorem PatchHolder.mem (hv : PatchHolder d r α v) (ha : 0 < α) :
    MemLp v 2 (volume.restrict (halfBall d r)) := by
  obtain ⟨C,h⟩ := hv
  have hm := measurableSet_halfBall d r
  have : IsFiniteMeasure (volume.restrict (halfBall d r)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top⟩
  obtain ⟨M,hM⟩ := (compact_patch d r).exists_bound_of_continuousOn (h.continuousOn ha)
  exact MemLp.of_bound (((h.continuousOn ha).mono subset_closure).aestronglyMeasurable hm) M
    ((ae_restrict_mem hm).mono fun x hx => hM x (subset_closure hx))

theorem PatchHolder.smooth (ha : α ≤ 1) (hv : ContDiff ℝ 1 v) :
    PatchHolder d r α v := by
  obtain ⟨L,hL⟩ := hv.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (compact_patch d r)
  have hb := (compact_patch d r).isBounded
  obtain ⟨D,hD⟩ := Metric.isBounded_iff.mp hb
  refine ⟨_, HolderOnWith.of_le (D := D.toNNReal) ?_ (holderOnWith_one.mpr hL) ha⟩
  intro x hx y hy
  rw [edist_dist, ENNReal.coe_nnreal_eq]
  exact ENNReal.ofReal_le_ofReal ((hD hx hy).trans (Real.le_coe_toNNReal _))

theorem PatchHolder.add (hv : PatchHolder d r α v) (hw : PatchHolder d r α w) :
    PatchHolder d r α (v+w) := by
  obtain ⟨C,h⟩ := hv
  obtain ⟨D,g⟩ := hw
  refine ⟨C+D,?_⟩
  intro x hx y hy
  simp only [Pi.add_apply,ENNReal.coe_add,add_mul]
  exact (edist_add_add_le _ _ _ _).trans (add_le_add (h x hx y hy) (g x hx y hy))

theorem PatchHolder.neg (hv : PatchHolder d r α v) : PatchHolder d r α (-v) := by
  obtain ⟨C,h⟩ := hv
  exact ⟨C,fun x hx y hy => by simpa using h x hx y hy⟩

theorem PatchHolder.mul (ha : 0 < α) (hv : PatchHolder d r α v) (hw : PatchHolder d r α w) :
    PatchHolder d r α (fun x => v x * w x) := by
  obtain ⟨C,h⟩ := hv
  obtain ⟨D,g⟩ := hw
  obtain ⟨A,hA⟩ := (compact_patch d r).exists_bound_of_continuousOn (h.continuousOn ha)
  obtain ⟨B,hB⟩ := (compact_patch d r).exists_bound_of_continuousOn (g.continuousOn ha)
  refine ⟨A.toNNReal * D + B.toNNReal * C,?_⟩
  intro x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg _),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [NNReal.coe_add, NNReal.coe_mul, add_mul, mul_assoc]
  refine (dist_triangle _ (v x * w y) _).trans (add_le_add ?_ ?_)
  · rw [dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm]
    exact mul_le_mul ((hA x hx).trans (Real.le_coe_toNNReal _)) (g.dist_le hx hy)
      dist_nonneg (by positivity)
  · rw [dist_eq_norm, ← sub_mul, norm_mul, mul_comm, ← dist_eq_norm]
    exact mul_le_mul ((hB y hy).trans (Real.le_coe_toNNReal _)) (h.dist_le hx hy)
      dist_nonneg (by positivity)

theorem PatchHolder.sum {ι : Type} [Fintype ι] {f : ι → E → ℝ}
    (h : ∀ j, PatchHolder d r α (f j)) :
    PatchHolder d r α (fun x => ∑ j, f j x) := by
  classical
  have hs (s : Finset ι) : PatchHolder d r α (∑ j ∈ s, f j) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨0,HolderWith.zero.holderOnWith _⟩
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact (h j).add ih
  simpa only [← Finset.sum_apply] using hs Finset.univ

/-- A Hölder representative of a field and its distributional partial
derivative on the same closed patch. -/
def HolderPartial (r : ℝ) (α : ℝ≥0) (i : Fin (d+1)) (v : E → ℝ) :=
  PatchHolder d r α v ∧ ∃ z : E → ℝ, PatchHolder d r α z ∧
    ∀ φ, IsTestFn (halfBall d r) φ →
      (∫ x in halfBall d r, v x * partialD i φ x) = - ∫ x in halfBall d r, z x * φ x

variable {i : Fin (d+1)}

theorem HolderPartial.mul (hr : 0 < r) (ha : 0 < α) (ha1 : α ≤ 1)
    (hv : HolderPartial r α i v) {b : E → ℝ} (hb : ContDiff ℝ 2 b) :
    HolderPartial r α i (fun x => b x * v x) := by
  obtain ⟨h,z,hz,hd⟩ := hv
  have h₁ : ContDiff ℝ 1 b := hb.of_le (by norm_num)
  have h₂ : ContDiff ℝ 1 (partialD i b) :=
    (hb.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hb' := PatchHolder.smooth (r := r) ha1 h₁
  have hprod := patch_product_rule hr (h.mem ha) (hz.mem ha) hd h₁
  exact ⟨hb'.mul ha h,_, ((PatchHolder.smooth ha1 h₂).mul ha h).add (hb'.mul ha hz),hprod.2.2⟩

private theorem test_product (ha : 0 < α) (h : PatchHolder d r α v) {φ : E → ℝ}
    (t : IsTestFn (halfBall d r) φ) :
    IntegrableOn (fun x => v x * φ x) (halfBall d r) volume :=
  (h.mem ha).integrable_mul t.memLp

theorem HolderPartial.sub (ha : 0 < α) (hv : HolderPartial r α i v)
    (hw : HolderPartial r α i w) : HolderPartial r α i (v-w) := by
  obtain ⟨h,p,hp,hd⟩ := hv
  obtain ⟨g,q,hq,he⟩ := hw
  refine ⟨by rw [sub_eq_add_neg]; exact h.add g.neg, p-q,
    by rw [sub_eq_add_neg]; exact hp.add hq.neg, ?_⟩
  intro φ t
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (test_product ha h (t.partialD i)) (test_product ha g (t.partialD i)),
    integral_sub (test_product ha hp t) (test_product ha hq t), hd φ t,he φ t]
  ring

theorem HolderPartial.sum (ha : 0 < α) {ι : Type} [Fintype ι] {f : ι → E → ℝ}
    (h : ∀ j, HolderPartial r α i (f j)) :
    HolderPartial r α i (fun x => ∑ j, f j x) := by
  choose z hz he using fun j => (h j).2
  refine ⟨PatchHolder.sum fun j => (h j).1,_,PatchHolder.sum hz,?_⟩
  intro φ t
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ (fun j _ => test_product ha (h j).1 (t.partialD i)),
    integral_finsetSum _ (fun j _ => test_product ha (hz j) t)]
  simp only [fun j => he j φ t, Finset.sum_neg_distrib]

/-- Recover the normal Hessian entry directly in divergence form.
The other entries and the gradient have Hölder representatives.
No continuity of the missing derivative is assumed. -/
theorem normal_holder_from_flux (hr : 0 < r) (ha : 0 < α) (ha1 : α ≤ 1)
    {A : E → Fin (d+1) → Fin (d+1) → ℝ}
    (hA : ∀ i j, ContDiff ℝ 2 (fun x => A x i j))
    (hn : ∀ x, A x 0 0 ≠ 0)
    {G : Fin (d+1) → E → ℝ} (hg : ∀ i, PatchHolder d r α (G i))
    (ht : ∀ (k : Fin d) i, HolderPartial r α k.succ (G i))
    (hm : ∀ k : Fin d, HolderPartial r α 0 (G k.succ))
    {f : E → ℝ} (hf : PatchHolder d r α f)
    (hw : ∀ φ, IsTestFn (halfBall d r) φ →
      (∫ x, ∑ j, (∑ i, A x i j * G i x) * partialD j φ x) = ∫ x, f x * φ x) :
    HolderPartial r α 0 (G 0) := by
  let F := fun j x => ∑ i, A x i j * G i x
  have hF (j) : PatchHolder d r α (F j) :=
    PatchHolder.sum fun i => (PatchHolder.smooth ha1
      ((hA i j).of_le (by norm_num))).mul ha (hg i)
  have hder (k : Fin d) : HolderPartial r α k.succ (F k.succ) :=
    HolderPartial.sum ha fun i => (ht k i).mul hr ha ha1 (hA i k.succ)
  choose z hz he using fun k => (hder k).2
  have hnormal : HolderPartial r α 0 (F 0) := by
    have hd := flux_normal_identity (hf.mem ha) (fun i => (hF i).mem ha)
      (fun k => (hz k).mem ha) he hw
    exact ⟨hF 0,_,(hf.add (PatchHolder.sum hz)).neg,hd.2⟩
  have hmix := HolderPartial.sum ha fun k : Fin d => (hm k).mul hr ha ha1 (hA k.succ 0)
  have h := (hnormal.sub ha hmix).mul hr ha ha1 ((hA 0 0).inv hn)
  convert h using 1
  funext x
  simp only [F,Pi.sub_apply,Pi.inv_apply,Fin.sum_univ_succ,add_sub_cancel_right]
  field_simp [hn x]

/-- A curved Dirichlet patch only needs almost everywhere agreement
with the chosen gradient representative. The shear matrix supplies
the positive normal diagonal and the regularity of the coefficients. -/
theorem chart_normal_holder (c : CkChart (d+1) 3) (hc : c.dir = 0)
    (hr : 0 < r) (ha : 0 < α) (ha1 : α ≤ 1)
    {Ω : Set E} (hp : halfBall d r ⊆ shear 0 c.graph ⁻¹' Ω)
    (u : H01 Ω) {f : E → ℝ} (hf : PatchHolder d r α (f ∘ shear 0 c.graph))
    (hw : ∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x in Ω, ∑ i : Fin (d+1), (u : H1amb Ω) i.succ x * partialD i ψ x =
        ∫ x in Ω, f x * ψ x)
    {G : Fin (d+1) → E → ℝ}
    (he : ∀ᵐ x ∂volume.restrict (halfBall d r), ∀ i,
      G i x = shearGrad 0 c.graph (fun j => ⇑((u : H1amb Ω) j.succ)) i x)
    (hg : ∀ i, PatchHolder d r α (G i))
    (ht : ∀ (k : Fin d) i, HolderPartial r α k.succ (G i))
    (hm : ∀ k : Fin d, HolderPartial r α 0 (G k.succ)) :
    ∃ (C : ℝ≥0) (z : E → ℝ), HolderOnWith C α z (closure (halfBall d r)) ∧
      ∀ φ, IsTestFn (halfBall d r) φ →
        (∫ x in halfBall d r, G 0 x * partialD 0 φ x) =
          - ∫ x in halfBall d r, z x * φ x := by
  have hind := c.graph_indep
  have hsm := shearMatrix_smooth c
  rw [hc] at hind hsm
  let A := shearMatrix 0 c.graph
  have hA (i j) : ContDiff ℝ 2 (fun x => A x i j) := contDiff_pi.mp (contDiff_pi.mp hsm i) j
  have hn (x : E) : A x 0 0 ≠ 0 := by
    let b := fun i => (if i = (0 : Fin (d+1)) then (1 : ℝ) else 0) - partialD i c.graph x
    have h := Finset.single_le_sum (f := fun i => (b i)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ (0 : Fin (d+1)))
    have hl : 1 ≤ A x 0 0 := by
      simpa [A,shearMatrix,b,sq,partialD_eq_zero_of_indepCoord
        (c.graph_contDiff.differentiable (by norm_num)) hind] using h
    linarith
  have h := normal_holder_from_flux hr ha ha1 hA hn hg ht hm hf
  suffices H : HolderPartial r α 0 (G 0) by
    obtain ⟨_,z,⟨C,hz⟩,hd⟩ := H
    exact ⟨C,z,hz,hd⟩
  apply h
  intro φ t
  rw [← chart_flux_weak (c.graph_contDiff.of_le (by norm_num)) hind hp hw φ t]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' (measurableSet_halfBall d r)).mp he] with x hx
  apply Finset.sum_congr rfl
  intro j _
  by_cases hzero : partialD j φ x = 0
  · simp [hzero]
  have hu := hx (t.2.2 (tsupport_partialD_subset j φ (subset_tsupport _ hzero)))
  simp only [hu, A, chartFlux]

end EllipticPdes.Regularity
