/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.WholeSpace
public import EllipticPdes.Regularity.MollifyWkInfty
public import EllipticPdes.Existence.Harmonic
public import EllipticPdes.Analysis.LpDuality
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.LocallyConvex.Separation

/-! # Density of test Laplacians by harmonic convolution -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticPdes.Sobolev EllipticPdes.Analysis EllipticPdes.Classical
open scoped Topology ENNReal Convolution
namespace EllipticPdes.Regularity.WholeSpace

variable {d : ℕ} {p q : ℝ≥0∞}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "multR" => ContinuousLinearMap.lsmul ℝ ℝ

/-- Reflect a compactly supported kernel about the evaluation point. -/
def kernel (u : tests d) (x : E) : tests d :=
  ⟨fun y => u.val (x - y), contDiff_reflect (test u).1 x,
    (test u).2.1.comp_homeomorph (Homeomorph.subLeft x), Set.subset_univ _⟩

theorem kernel_second (u : tests d) (x : E) (i : Fin d) :
    deriv i (deriv i (kernel u x)) = kernel (deriv i (deriv i u)) x := by
  have h (v : tests d) : deriv i (kernel v x) = (-1 : ℝ) • kernel (deriv i v) x := by
    apply Subtype.ext
    funext y
    change partialD i (fun t => v.val (x - t)) y = (-1 : ℝ) * partialD i v.val (x - y)
    rw [partialD_reflect (test v).1, neg_one_mul]
  rw [h, map_smul, h, smul_smul, neg_mul_neg, one_mul, one_smul]

private theorem conv_partial (u : tests d) (i : Fin d) {g : E → ℝ}
    (hg : LocallyIntegrable g volume) :
    partialD i (g ⋆[multR, volume] u.val) = g ⋆[multR, volume] (deriv i u).val := by
  funext x
  have h := (test u).2.1.hasFDerivAt_convolution_right (L := multR) hg
    ((test u).1.of_le (by simp)) x
  have he := convolution_precompR_apply (𝕜 := ℝ) (L := multR) hg ((test u).2.1.fderiv ℝ)
    ((test u).1.continuous_fderiv (by simp)) x (EuclideanSpace.single i 1)
  rw [partialD, h.fderiv, he]
  rfl

variable [p.HolderConjugate q] [Fact (1 ≤ p)] [Fact (1 ≤ q)]

private theorem dual_kernel (g : Lp ℝ q (volume : Measure E)) (u : tests d) (x : E) :
    lpDualMap volume p q g (cls p (kernel u x)) = (g ⋆[multR, volume] u.val) x := by
  rw [lpDualMap_apply, convolution_def]
  refine integral_congr_ae ?_
  filter_upwards [cls_ae p (kernel u x)] with y hy
  rw [hy, mul_comm]
  rfl

/-- Each smooth regularisation of the annihilator is harmonic. -/
theorem harmonic_convolution (g : Lp ℝ q (volume : Measure E))
    (hg : ∀ v : tests d, lpDualMap volume p q g (cls p (lap d v)) = 0)
    (u : tests d) (x : E) : laplacianSum (g ⋆[multR, volume] u.val) x = 0 := by
  have hli := (Lp.memLp g).locallyIntegrable (by exact Fact.out)
  have h := hg (kernel u x)
  simp only [lap, LinearMap.sum_apply, LinearMap.comp_apply, map_sum, kernel_second,
    dual_kernel] at h
  unfold laplacianSum
  simp_rw [conv_partial u _ hli, conv_partial (deriv _ u) _ hli]
  exact h

omit [p.HolderConjugate q] [Fact (1 ≤ q)] in
theorem dense_tests (hp : p ≠ ∞) : DenseRange (cls (d := d) p) := by
  apply Dense.mono _ (Lp.dense_hasCompactSupport_contDiff hp)
  rintro f ⟨φ, he, hc, hs⟩
  let u : tests d := ⟨φ, hs, hc, Set.subset_univ _⟩
  exact ⟨u, Lp.ext ((cls_ae p u).trans he.symm)⟩

omit [p.HolderConjugate q] [Fact (1 ≤ q)] [Fact (1 ≤ p)] in
theorem kernel_norm (u : tests d) (x : E) : ‖cls p (kernel u x)‖ = ‖cls p u‖ := by
  simp only [Lp.norm_def, eLpNorm_congr_ae (cls_ae p (kernel u x)),
    eLpNorm_congr_ae (cls_ae p u)]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving
    (p := p) (test u).1.continuous.aestronglyMeasurable
    (Measure.measurePreserving_sub_left volume x))

include p in
private theorem conv_small (hq : q ≠ ∞) (g : Lp ℝ q (volume : Measure E))
    (u : tests d) {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → |(g ⋆[multR, volume] u.val) x| < ε := by
  let T := lpDualMap (volume : Measure E) p q
  let U := {h | ‖T g - T h‖ * ‖cls p u‖ < ε}
  have ho : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hn : U.Nonempty := ⟨g, by simpa [U] using he⟩
  obtain ⟨v, hv⟩ := (dense_tests hq).exists_mem_open ho hn
  have hc : HasCompactSupport (v.val ⋆[multR, volume] u.val) :=
    (test v).2.1.convolution multR (test u).2.1
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball 0
  refine ⟨R, fun x hx => ?_⟩
  have hz : T (cls q v) (cls p (kernel u x)) = 0 := by
    rw [show T = lpDualMap volume p q from rfl, dual_kernel]
    refine Eq.trans ?_ (show (v.val ⋆[multR, volume] u.val) x = 0 from
      image_eq_zero_of_notMem_tsupport (fun h => hx.not_gt (by
        simpa [Metric.mem_ball] using hR h)))
    rw [convolution_def, convolution_def]
    exact integral_congr_ae ((cls_ae q v).mono fun y hy => by simp [hy])
  have h := (T g - T (cls q v)).le_opNorm (cls p (kernel u x))
  rw [sub_apply, hz, sub_zero, kernel_norm, Real.norm_eq_abs] at h
  rw [← dual_kernel (p := p)]
  exact h.trans_lt hv

private theorem annihilator_zero (hd : 0 < d) (hp : p ≠ ∞) (hq : q ≠ ∞)
    (g : Lp ℝ q (volume : Measure E))
    (hg : ∀ v : tests d, lpDualMap volume p q g (cls p (lap d v)) = 0) :
    lpDualMap volume p q g = 0 := by
  have hli := (Lp.memLp g).locallyIntegrable (by exact Fact.out)
  have hn (u : tests d) (x : E) : (g ⋆[multR, volume] u.val) x = 0 := by
    let w := g ⋆[multR, volume] u.val
    have hw : ContDiff ℝ (⊤ : ℕ∞) w :=
      (test u).2.1.contDiff_convolution_right multR hli (test u).1
    have h2 : ContDiff ℝ 2 w := hw.of_le (by simp)
    have hh : ∀ y, laplacianSum w y = 0 := harmonic_convolution g hg u
    by_contra h
    obtain ⟨R, hR⟩ := conv_small (p := p) hq g u (abs_pos.mpr h)
    let r := max R ‖x‖ + 1
    have hx : ‖x‖ < r := by unfold r; linarith [le_max_right R ‖x‖]
    have hr := (norm_nonneg x).trans_lt hx
    have hball : x ∈ Metric.ball (0 : E) r := by simpa [Metric.mem_ball]
    have hmax (v : E → ℝ) (hv : ContDiff ℝ 2 v) (hl : ∀ y, laplacianSum v y = 0)
        (ha : ∀ z, v z ≤ |w z|) : v x < |w x| := by
      obtain ⟨y, hy, hxy⟩ := weak_maximum_principle_subharmonic hd Metric.isOpen_ball
        Metric.isBounded_ball ⟨x, hball⟩ hv.contDiffOn hv.continuous.continuousOn
        (fun z _ => (hl z).ge)
      rw [frontier_ball _ hr.ne', Metric.mem_sphere, dist_zero_right] at hy
      exact ((hxy x (subset_closure hball)).trans (ha y)).trans_lt
        (hR y (by rw [hy]; unfold r; linarith [le_max_left R ‖x‖]))
    have hneg : ∀ y, laplacianSum (fun z => -w z) y = 0 := fun y => by
      rw [laplacianSum_neg isOpen_univ h2.contDiffOn (Set.mem_univ y), hh, neg_zero]
    exact (lt_irrefl |w x|) (by
      conv_lhs => rw [abs_eq_max_neg]
      exact max_lt (hmax w h2 hh fun z => le_abs_self _)
        (hmax _ h2.neg hneg fun z => neg_le_abs _))
  apply ContinuousLinearMap.ext
  intro f
  apply (isClosed_eq (lpDualMap volume p q g).continuous
    (0 : StrongDual ℝ (Lp ℝ p (volume : Measure E))).continuous).closure_subset _
  exact closure_mono (s := Set.range (cls p)) (by
    rintro _ ⟨u, rfl⟩
    let v := kernel u 0
    have he : kernel v 0 = u := by
      apply Subtype.ext
      funext y
      simp [v, kernel]
    change lpDualMap volume p q g (cls p u) = 0
    simpa only [he] using (dual_kernel (p := p) g v 0).trans (hn v 0)) (dense_tests hp f)

omit [p.HolderConjugate q] [Fact (1 ≤ q)] in
/-- Test Laplacians are dense on the entire Euclidean space. At p = 1
the integral separates their range, so the strict lower bound matters. -/
theorem dense_laplacians (hd : 0 < d) (hp : 1 < p) (ht : p ≠ ∞) :
    DenseRange ((cls p).comp (lap d)) := by
  let q' := p.conjExponent
  let : p.HolderConjugate q' := .conjExponent hp.le
  let : Fact (1 ≤ q') := ⟨ENNReal.HolderConjugate.one_le q' p⟩
  have hq : q' ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q' p).2 hp.ne'
  let A := (cls p).comp (lap d)
  let K := (LinearMap.range A).topologicalClosure
  intro f
  change f ∈ K
  by_contra hf
  obtain ⟨T, b, hb, htf⟩ := geometric_hahn_banach_closed_point K.convex
    (LinearMap.range A).isClosed_topologicalClosure hf
  obtain ⟨g, rfl⟩ := lpDualMap_surjective (q := q') ht T
  have hpos : 0 < b := by simpa using hb 0 K.zero_mem
  have hz := annihilator_zero hd ht hq g (by
    intro v
    let z := A v
    have hv : z ∈ K := (LinearMap.range A).le_topologicalClosure
      (LinearMap.mem_range_self A v)
    let t := lpDualMap volume p q' g z
    change t = 0
    by_contra ht'
    have h := hb _ (K.smul_mem (b / t) hv)
    rw [map_smul, smul_eq_mul] at h
    change b / t * t < b at h
    rwa [div_mul_cancel₀ b ht', lt_self_iff_false] at h)
  rw [hz] at htf
  exact (lt_irrefl (0 : ℝ)) (hpos.trans htf)

omit [p.HolderConjugate q] [Fact (1 ≤ q)] in
/-- The test inequality alone determines a unique bounded extension
for the positive Laplacian convention Δu = f. -/
theorem unique_poisson_lp (hp : 1 < p) (ht : p ≠ ∞) (i j : Fin d) {C : ℝ}
    (hb : ∀ u : tests d, ‖cls p (deriv i (deriv j u))‖ ≤ C * ‖cls p (lap d u)‖) :
    ∃! S : Lp ℝ p (volume : Measure E) →L[ℝ] Lp ℝ p (volume : Measure E),
      (∀ u : tests d, S (cls p (lap d u)) = cls p (deriv i (deriv j u))) ∧
      ∀ f, ‖S f‖ ≤ C * ‖f‖ := by
  have hd := dense_laplacians (Nat.zero_lt_of_lt i.isLt) hp ht
  obtain ⟨S, hS⟩ := poisson_lp i j hd hb
  refine ⟨S, hS, fun T hT => ?_⟩
  ext1 f
  exact (isClosed_eq T.continuous S.continuous).closure_subset
    (closure_mono (Set.range_subset_iff.mpr fun v => (hT.1 v).trans (hS.1 v).symm) (hd f))

omit [p.HolderConjugate q] [Fact (1 ≤ q)] [Fact (1 ≤ p)] in
/-- The quadratic operator acts on actual test Laplacians with constant one. -/
theorem unique_poisson_l2 (i j : Fin d) :
    ∃! S : EucL2 d →L[ℝ] EucL2 d,
      (∀ u : tests d, S (cls 2 (lap d u)) = cls 2 (deriv i (deriv j u))) ∧
      ∀ f, ‖S f‖ ≤ ‖f‖ := by
  simpa using unique_poisson_lp (p := 2) (C := 1) (by norm_num) (by norm_num) i j
    (fun u => by rw [one_mul]; exact entry_bound i j u)

end EllipticPdes.Regularity.WholeSpace
