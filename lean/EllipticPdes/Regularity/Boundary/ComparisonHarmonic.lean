/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.FluxComparison
public import EllipticPdes.Regularity.Boundary.LocalDecay

/-! # Harmonic components of a gradient comparison -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticPdes.Sobolev EllipticPdes.Classical
open scoped RealInnerProductSpace
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

private theorem gradient_pair {U : Set E} {φ : E → ℝ} (h : IsTestFn U φ)
    (i : Fin (d + 1)) (g : EucL2 (d + 1)) :
    ⟪g, testGradient h i⟫ = ∫ x, g x * partialD i φ x := by
  have hm : MemLp (partialD i φ) 2 volume :=
    (h.continuous_partialD i).memLp_of_hasCompactSupport (h.hasCompactSupport_partialD i)
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hm.coeFn_toLp] with x hx
  change testGradient h i x = _ at hx
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

/-- Symmetry of weak mixed derivatives survives energy closure. The
test can cross the boundary because patch gradients are zero extended. -/
theorem patch_curl {U V : Set E} {G : FluxL2 d}
    (hg : G ∈ (patchGradients U).topologicalClosure)
    {φ : E → ℝ} (h : IsTestFn V φ) (i j : Fin (d + 1)) :
    ⟪G i, testGradient h j⟫ = ⟪G j, testGradient h i⟫ := by
  have hc : IsClosed {F : FluxL2 d | ⟪F i, testGradient h j⟫ =
      ⟪F j, testGradient h i⟫} := isClosed_eq (by fun_prop) (by fun_prop)
  apply closure_minimal _ hc hg
  rintro _ ⟨ψ, t, rfl⟩
  change ⟪testGradient t i, testGradient h j⟫ = ⟪testGradient t j, testGradient h i⟫
  rw [real_inner_comm, real_inner_comm (testGradient h i) (testGradient t j),
    gradient_pair, gradient_pair]
  have he (k l : Fin (d + 1)) :
      (∫ x, testGradient h k x * partialD l ψ x) =
        -∫ x, partialD l (partialD k φ) x * ψ x := by
    have ht : IsTestFn Set.univ ψ := ⟨t.1, t.2.1, Set.subset_univ _⟩
    have hb := setIntegral_mul_partialD (h.partialD k).1 ht l
    rw [Measure.restrict_univ] at hb
    refine Eq.trans (integral_congr_ae ?_) hb
    have hm : MemLp (partialD k φ) 2 volume :=
      (h.continuous_partialD k).memLp_of_hasCompactSupport (h.hasCompactSupport_partialD k)
    filter_upwards [hm.coeFn_toLp] with x hx
    change testGradient h k x = _ at hx
    rw [hx]
  rw [he, he, partialD_partialD_swap h.1 j i]

private theorem component_eq {U V : Set E} {Q P : FluxL2 d} {u : EucL2 (d + 1)}
    (hq : ∀ i, HasWeakDeriv i u (Q i))
    (hc : Q - P ∈ (patchGradients U).topologicalClosure)
    (i : Fin (d + 1)) {φ : E → ℝ} (h : IsTestFn V φ) :
    ∫ x, P i x * laplacianSum φ x = ⟪P, testGradient (h.partialD i)⟫ := by
  have he (j : Fin (d + 1)) :
      (∫ x, P i x * partialD j (partialD j φ) x) =
        ⟪P j, testGradient (h.partialD i) j⟫ := by
    have ht := h.partialD j
    have h₁ := hq i _ (ht.partialD j).1 (ht.partialD j).2.1
    have h₂ := hq j _ (ht.partialD i).1 (ht.partialD i).2.1
    rw [partialD_partialD_swap ht.1 j i] at h₁
    have hz := patch_curl hc ht i j
    rw [PiLp.sub_apply, PiLp.sub_apply, inner_sub_left, inner_sub_left,
      gradient_pair, gradient_pair, gradient_pair, gradient_pair] at hz
    rw [gradient_pair, partialD_partialD_swap h.1 i j]
    linarith
  simp only [laplacianSum, Finset.mul_sum]
  rw [integral_finsetSum]
  · simp_rw [he]
    rw [← PiLp.inner_apply]
  · intro j _
    exact (Lp.memLp (P i)).integrable_mul
      (((h.partialD j).continuous_partialD j).memLp_of_hasCompactSupport
        (p := 2) ((h.partialD j).hasCompactSupport_partialD j))

/-- Projecting a weak gradient onto the divergence-free fields gives a
field with harmonic components in the patch. -/
theorem comparison_harmonic {U : Set E} {Q P : FluxL2 d} {u : EucL2 (d + 1)}
    (hq : ∀ i, HasWeakDeriv i u (Q i))
    (hc : Q - P ∈ (patchGradients U).topologicalClosure)
    (hp : ∀ φ, ∀ t : IsTestFn U φ, ⟪P, testGradient t⟫ = 0)
    (i : Fin (d + 1)) {φ : E → ℝ} (h : IsTestFn U φ) :
    ∫ x, P i x * laplacianSum φ x = 0 :=
  (component_eq hq hc i h).trans (hp _ _)

open EllipticPdes.Extension Filter Topology Metric

/-- Zero trace tests may touch the flat face. The cutoff derivative
contributes no boundary term because the test vanishes there. -/
theorem divergence_plane {U : Set E} {P : FluxL2 d} (j : Fin (d + 1))
    (hi : ∀ i, IntegrableOn (P i) (halfSpace j) volume)
    (hz : ∀ i, ∀ᵐ x ∂volume, x ∉ halfSpace j → P i x = 0)
    (hp : ∀ φ, ∀ t : IsTestFn (U ∩ halfSpace j) φ, ⟪P, testGradient t⟫ = 0)
    {φ : E → ℝ} (ht : IsTestFn U φ) (h0 : ∀ x : E, x j = 0 → φ x = 0) :
    ⟪P, testGradient ht⟫ = 0 := by
  let ℓ : E →L[ℝ] ℝ := EuclideanSpace.proj j
  let cut := fun n : ℕ => slabCut ℓ ((n + 1 : ℝ)⁻¹)
  have hs (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cut n) := contDiff_slabCut _ _
  have hc (n : ℕ) : IsTestFn (U ∩ halfSpace j) (cut n * φ) := by
    refine ⟨(hs n).mul ht.1, ht.2.1.mul_left, Set.subset_inter
      (tsupport_mul_subset_right.trans ht.2.2) ?_⟩
    exact tsupport_mul_slabCut_subset (ℓ := ℓ) (ε := ((n + 1 : ℝ)⁻¹)) (by positivity) φ
  have pair {V : Set E} {ψ : E → ℝ} (t : IsTestFn V ψ) (i : Fin (d + 1)) :
      ⟪P i, testGradient t i⟫ = ∫ x in posHalfSpace ℓ, P i x * partialD i ψ x := by
    rw [gradient_pair, ← integral_indicator (measurableSet_posHalfSpace ℓ)]
    refine integral_congr_ae ?_
    filter_upwards [hz i] with x hx
    by_cases h : x ∈ posHalfSpace ℓ
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, hx h, zero_mul]
  have hlim (i : Fin (d + 1)) : Tendsto (fun n => ⟪P i, testGradient (hc n) i⟫)
      atTop (𝓝 ⟪P i, testGradient ht i⟫) := by
    simp_rw [pair]
    let v : E := EuclideanSpace.single i 1
    have hu : IntegrableOn (P i) (posHalfSpace ℓ) volume := hi i
    have hbd : Tendsto (fun n => ∫ x in posHalfSpace ℓ,
        P i x * (fderiv ℝ (cut n) x v * φ x)) atTop (𝓝 0) := by
      by_cases he : j = i
      · exact tendsto_slabCut_term (v := v) (by simp [ℓ, v, he]) hu ht.1 ht.2.1 h0
      · have h : ℓ v = 0 := by simp [ℓ, v, he]
        simp [cut, fderiv_slabCut, h]
    obtain ⟨N, hN⟩ := (ht.hasCompactSupport_partialD i).exists_bound_of_continuous
      (ht.continuous_partialD i)
    have ha := tendsto_setIntegral_mul (measurableSet_posHalfSpace ℓ) hu
      (f := fun n x => cut n x * partialD i φ x) (f' := partialD i φ)
      (fun n => (hs n).continuous.mul (ht.continuous_partialD i)) (C := N)
      (fun n x => by simpa using norm_mul_le_of_le (norm_slabCut_le_one _ _ x) (hN x))
      (fun x hx => by simpa using (tendsto_slabCut hx).mul_const (partialD i φ x))
    have h := hbd.add ha
    rw [zero_add] at h
    refine h.congr (fun n => ?_)
    have hb1 := hu.mul_of_hasCompactSupport
      ((((hs n).continuous_fderiv (by simp)).clm_apply continuous_const).mul ht.1.continuous)
      (ht.2.1.mul_left (f := fun x => fderiv ℝ (cut n) x v))
    have hb2 := hu.mul_of_hasCompactSupport ((hs n).continuous.mul (ht.continuous_partialD i))
      (ht.hasCompactSupport_partialD i).mul_left
    erw [← integral_add hb1 hb2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply]
    rw [partialD_apply i (cut n * φ), (((hs n).differentiable (by simp) x).hasFDerivAt.mul
      (ht.1.differentiable (by simp) x).hasFDerivAt).fderiv]
    simp only [partialD_apply, v, add_apply, smul_apply, smul_eq_mul]
    ring
  have h := tendsto_finsetSum Finset.univ fun i _ => hlim i
  simp only [← PiLp.inner_apply, hp] at h
  exact (tendsto_nhds_unique h tendsto_const_nhds)

/-- Reflect the tangential entries oddly and the normal entry evenly.
The divergence identity is tested with the corresponding derivative of
the reflected test. This derivative vanishes on the plane in both cases. -/
theorem reflected_component_harmonic {Q P : FluxL2 d} {u : EucL2 (d + 1)}
    {j : Fin (d + 1)} {z : E} (hz : z j = 0) {R : ℝ}
    (hq : ∀ i, HasWeakDeriv i u (Q i))
    (hc : Q - P ∈ (patchGradients (ball z R ∩ halfSpace j)).topologicalClosure)
    (hp : ∀ φ, ∀ t : IsTestFn (ball z R ∩ halfSpace j) φ, ⟪P, testGradient t⟫ = 0)
    (hi : ∀ i, IntegrableOn (P i) (halfSpace j) volume)
    (hzero : ∀ i, ∀ᵐ x ∂volume, x ∉ halfSpace j → P i x = 0)
    (i : Fin (d + 1)) {φ : E → ℝ} (ht : IsTestFn (ball z R) φ) :
    ∫ x, signedExt j (-reflectSign j i) (P i) x * laplacianSum φ x = 0 := by
  let s := -reflectSign j i
  let ψ := fun x => φ x + s * φ (reflectLI j x)
  have hψ : IsTestFn (ball z R) ψ := by
    refine ⟨ht.1.add (contDiff_const.mul (contDiff_comp_reflect ht.1 j)),
      ht.2.1.add (hasCompactSupport_comp_reflect ht.2.1 j).mul_left, ?_⟩
    refine (tsupport_add _ _).trans (Set.union_subset ht.2.2 ?_)
    refine tsupport_mul_subset_right.trans ?_
    change tsupport (φ ∘ (reflectLI j).toHomeomorph) ⊆ _
    rw [EllipticPdes.Embedding.tsupport_comp_homeomorph]
    intro y hy
    have h : reflectLI j y ∈ ball z R := ht.2.2 hy
    have he := (reflectLI j).isometry.dist_eq y z
    rw [reflectLI_eq_self_of_interface hz] at he
    rwa [mem_ball, he, ← mem_ball] at h
  have hv (x : E) (hx : x j = 0) : partialD i ψ x = 0 := by
    unfold ψ
    rw [test_reflect_deriv ht.1]
    simp only [reflectLI_eq_self_of_interface hx, s, neg_mul, reflectSign_mul_self,
      one_mul, add_neg_cancel]
  have he (x : E) : laplacianSum ψ x =
      laplacianSum φ x + s * laplacianSum φ (reflectLI j x) := by
    simp only [laplacianSum, ψ, test_reflect_deriv ht.1,
      test_reflect_deriv (contDiff_partialD ht.1 _),
      show ∀ k, s * reflectSign j k * reflectSign j k = s from
        fun k => by rw [mul_assoc, reflectSign_mul_self, mul_one],
      Finset.sum_add_distrib, Finset.mul_sum]
  have hcl : Continuous (laplacianSum φ) :=
    continuous_finsetSum _ fun k _ => ((ht.partialD k).partialD k).1.continuous
  have hcs : HasCompactSupport (laplacianSum φ) :=
    HasCompactSupport.intro ht.2.1 fun x hx => Finset.sum_eq_zero fun k _ =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_partialD_subset k φ
        (tsupport_partialD_subset k _ h)))
  rw [integral_signedExt_mul (hi i) hcl hcs, ← integral_indicator (measurableSet_halfSpace j)]
  refine Eq.trans (integral_congr_ae ?_) ((component_eq hq hc i hψ).trans
    (divergence_plane j hi hzero hp (hψ.partialD i) hv))
  filter_upwards [hzero i] with x hx
  by_cases ha : x ∈ halfSpace j
  · rw [Set.indicator_of_mem ha, he]
  · rw [Set.indicator_of_notMem ha, hx ha, zero_mul]

/-- Passing to the energy closure preserves vanishing off the patch. -/
theorem patch_zero_outside {U : Set E} (hm : MeasurableSet U)
    {G : FluxL2 d} (hg : G ∈ (patchGradients U).topologicalClosure) (i : Fin (d + 1)) :
    ∀ᵐ x ∂volume, x ∉ U → G i x = 0 := by
  have hc : IsClosed {F : FluxL2 d | restrictL2 (Ω := Uᶜ) (F i) = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have he : restrictL2 (Ω := Uᶜ) (G i) = 0 := by
    apply closure_minimal _ hc hg
    rintro _ ⟨φ, h, rfl⟩
    change restrictL2 (Ω := Uᶜ) (testGradient h i) = 0
    apply Lp.ext
    have ht : MemLp (partialD i φ) 2 volume :=
      (h.continuous_partialD i).memLp_of_hasCompactSupport (h.hasCompactSupport_partialD i)
    filter_upwards [coeFn_restrictL2 (Ω := Uᶜ) (testGradient h i),
      ae_restrict_of_ae ht.coeFn_toLp, ae_restrict_mem hm.compl,
      Lp.coeFn_zero ℝ 2 (volume.restrict Uᶜ)] with x hx hy hz h0
    change testGradient h i x = _ at hy
    rw [h0]
    exact hx.trans (hy.trans (image_eq_zero_of_notMem_tsupport
      (fun h' => hz (h.2.2 (tsupport_partialD_subset i φ h')))))
  have ha := coeFn_restrictL2 (Ω := Uᶜ) (G i)
  rw [he] at ha
  exact (ae_restrict_iff' hm.compl).mp (ha.symm.trans (Lp.coeFn_zero ℝ 2 _))

open EllipticPdes.Campanato.Haar

/-- A projected gradient admits the full harmonic decay rate for all
entries across the plane. The original potential is represented on
the whole space with gradient zero below the plane. -/
theorem comparison_decay (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Q P : FluxL2 d} {u : EucL2 (d + 1)}
      {j : Fin (d + 1)} {z : EuclideanSpace ℝ (Fin (d + 1))}, z j = 0 →
      ∀ {R r : ℝ}, 0 < r → r ≤ R →
      (∀ i, HasWeakDeriv i u (Q i)) →
      (∀ i, IntegrableOn (Q i) (halfSpace j) volume) →
      (∀ i, ∀ᵐ x ∂volume, x ∉ halfSpace j → Q i x = 0) →
      Q - P ∈ (patchGradients (ball z (4 * R) ∩ halfSpace j)).topologicalClosure →
      (∀ φ, ∀ t : IsTestFn (ball z (4 * R) ∩ halfSpace j) φ, ⟪P, testGradient t⟫ = 0) →
      ∀ i, let v := signedExt j (-reflectSign j i) (P i)
           (∫ y in ball z r, (v y - ballAverage v z r) ^ 2) ≤
             C * (∫ y in ball z (4 * R), (v y - ballAverage v z (4 * R)) ^ 2) *
               (r / R) ^ (d + 1 + 2) := by
  obtain ⟨C, hC, h⟩ := harmonic_local_decay d
  refine ⟨C, hC, ?_⟩
  intro Q P u j z hz R r hr hR hq hi hzero hc hp i v
  have hout (l) := patch_zero_outside
    (measurableSet_ball.inter (measurableSet_halfSpace j)) hc l
  have he (l) : ∀ᵐ x ∂volume, x ∉ halfSpace j → P l x = 0 := by
    filter_upwards [hout l, hzero l, Lp.coeFn_sub (Q l) (P l)] with x hx hy hd
    intro ha
    have h' := hx (fun h => ha h.2)
    rw [PiLp.sub_apply, hd, Pi.sub_apply, hy ha, zero_sub, neg_eq_zero] at h'
    exact h'
  have hint (l) : IntegrableOn (P l) (halfSpace j) volume := by
    have hb : IntegrableOn ((Q - P) l) (ball z (4 * R)) volume :=
      ((Lp.memLp _).restrict _).integrable (by norm_num)
    have ha : Integrable ((Q - P) l) volume := by
      refine (hb.integrable_indicator measurableSet_ball).congr ?_
      filter_upwards [hout l] with x hx
      by_cases hm : x ∈ ball z (4 * R)
      · exact Set.indicator_of_mem hm _
      · exact (Set.indicator_of_notMem hm _).trans (hx (fun h => hm h.1)).symm
    refine ((hi l).sub ha.integrableOn).congr ?_
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (Q l) (P l))] with x hx
    change Q l x - (Q l - P l) x = P l x
    rw [hx, Pi.sub_apply, sub_sub_cancel]
  have hv : MemLp v 2 volume := by
    have hu := (Lp.memLp (P i)).restrict (halfSpace j)
    exact (eLpNorm_signedExt_le (by norm_num) (by rw [abs_neg, abs_reflectSign])
      hu.aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top (by norm_num) hu)
  exact h hr hR (hv.restrict _) fun _ ht =>
    reflected_component_harmonic hz hq hc hp hint he i ht

/-- A tangential quotient of the gradient of a zero-extended potential. -/
def quotientGradient (Q : FluxL2 d) (k : Fin d) (h : ℝ) : FluxL2 d :=
  WithLp.toLp 2 fun i => diffQuot k.succ h (Q i)

/-- Comparison for the gradient quotient on a flat patch. The distance
to the flux quotient D is the coefficient error. The bound on D − W
comes from testing the translated equation. The decay constant is
uniform in the step, the radii and the comparison fields. -/
theorem quotient_comparison_decay (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q D W : FluxL2 d) {u : EucL2 (d + 1)},
      (∀ i, HasWeakDeriv i u (Q i)) → (∀ i, Integrable (Q i) volume) →
      (∀ i, ∀ᵐ x ∂volume, x 0 ≤ 0 → Q i x = 0) →
      ∀ (k : Fin d) (h R : ℝ),
      (∀ φ, ∀ t : IsTestFn (halfBall d (4 * R)) φ, ⟪W, testGradient t⟫ = 0) →
      let H := quotientGradient Q k h
      ∃ P : FluxL2 d, ‖H - P‖ ≤ ‖D - W‖ + ‖H - D‖ ∧
        ∀ i, let v := signedExt 0 (-reflectSign 0 i) (P i)
             ∀ r : ℝ, 0 < r → r ≤ R →
             (∫ y in ball 0 r, (v y - ballAverage v 0 r) ^ 2) ≤
               C * (∫ y in ball 0 (4 * R), (v y - ballAverage v 0 (4 * R)) ^ 2) *
                 (r / R) ^ (d + 1 + 2) := by
  obtain ⟨C, hC, hc⟩ := comparison_decay d
  refine ⟨C, hC, ?_⟩
  intro Q D W u hq hi hz k h R hw H
  obtain ⟨P, hp, hb, ht⟩ := gradient_comparison (D := D) hw H
  refine ⟨P, hb, ?_⟩
  intro i v r hr hR
  have hgrad (l) : HasWeakDeriv l (diffQuot k.succ h u) (H l) :=
    weakDeriv_diffQuot (hq l) k.succ h
  have hm := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin (d+1))))
    (hshift k.succ h)
  have hint (l) : IntegrableOn (H l) (halfSpace 0) volume :=
    ((((hm.integrable_comp (hi l).1).mpr (hi l)).sub (hi l)).div_const h).integrableOn.congr
      (ae_restrict_of_ae (coeFn_diffQuot k.succ h (Q l)).symm)
  have hzero (l) : ∀ᵐ x ∂volume, x ∉ halfSpace 0 → H l x = 0 := by
    filter_upwards [hz l, hm.quasiMeasurePreserving.ae (hz l),
      coeFn_diffQuot k.succ h (Q l)] with x hx hy he
    intro ha
    have ha' : x 0 ≤ 0 := le_of_not_gt ha
    change diffQuot k.succ h (Q l) x = _
    rw [he, hx ha', hy (by simpa [hshift] using ha'), sub_zero, zero_div]
  exact hc (z := 0) (j := 0) (by simp) hr hR hgrad hint hzero hp ht i

end EllipticPdes.Regularity
