/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.GradientDecay
public import EllipticPdes.Regularity.Boundary.ChartEnergy
public import EllipticPdes.Regularity.Boundary.LocalFlux

/-! # Testing a frozen flux after subtracting its constant part -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticPdes.Sobolev Metric
open scoped RealInnerProductSpace
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- A field constant on the patch annihilates every test gradient.
Its extension outside the patch need not be constant. -/
theorem constant_patch_pair {U : Set E} (Z : FluxL2 d) (b : Fin (d+1) → ℝ)
    (hz : ∀ i, ∀ᵐ x ∂volume, x ∈ U → Z i x = b i)
    {φ : E → ℝ} (t : IsTestFn U φ) : ⟪Z, testGradient t⟫ = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hd := (t.continuous_partialD i).integrable_of_hasCompactSupport
    (μ := volume) (t.hasCompactSupport_partialD i)
  have hm : MemLp (partialD i φ) 2 volume :=
    (t.continuous_partialD i).memLp_of_hasCompactSupport (t.hasCompactSupport_partialD i)
  change ⟪Z i, hm.toLp _⟫ = 0
  rw [inner_eq_integral_toLp]
  have h : (∫ x, b i * partialD i φ x) = 0 := by
    have h0 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := fun _ : E => b i) (g := φ) (v := EuclideanSpace.single i (1 : ℝ))
      (by simp) (hd.const_mul _) ((t.1.continuous.integrable_of_hasCompactSupport
        t.2.1).const_mul _) (fun _ _ => differentiableAt_const _)
      (fun _ _ => (t.1.differentiable (by simp)).differentiableAt)
    simpa [partialD] using h0
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [hz i] with x hx
  by_cases he : partialD i φ x = 0
  · simp [he]
  rw [hx (t.2.2 (tsupport_partialD_subset i φ (subset_tsupport _ he)))]

/-- Only the variation of D minus H on the patch contributes to the
comparison. The estimate uses no values of either field outside U. -/
theorem frozen_test {U : Set E} (hu : MeasurableSet U) (ht : volume U ≠ ⊤)
    (H D : FluxL2 d) (b : Fin (d+1) → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hd : ∀ φ, ∀ t : IsTestFn U φ, |⟪D, testGradient t⟫| ≤ B * ‖testGradient t‖) :
    let J := ∑ i, ∫ x in U, (D i x - H i x - b i)^2
    ∃ W : FluxL2 d, H - W ∈ (patchGradients U).topologicalClosure ∧
      ‖H - W‖ ≤ B + Real.sqrt J ∧
      ∀ φ, ∀ t : IsTestFn U φ, ⟪W, testGradient t⟫ = 0 := by
  intro J
  let e := fun i => U.indicator (fun x => D i x - H i x - b i)
  have he (i) : MemLp (e i) 2 volume := by
    have : IsFiniteMeasure (volume.restrict U) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact ht.lt_top⟩
    apply (memLp_indicator_iff_restrict hu.nullMeasurableSet).mpr
    exact ((((Lp.memLp (D i)).sub (Lp.memLp (H i))).restrict U).sub
      (memLp_const (b i)))
  let P : FluxL2 d := WithLp.toLp 2 fun i => (he i).toLp _
  have hp (i) : ⇑(P i) =ᵐ[volume] e i := (he i).coeFn_toLp
  have hn : ‖P‖ = Real.sqrt J := by
    rw [← Real.sqrt_sq (norm_nonneg P), PiLp.norm_sq_eq_of_L2]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [L2.norm_sq_eq_integral_sq, ← integral_indicator hu]
    apply integral_congr_ae
    filter_upwards [hp i] with x hx
    by_cases h : x ∈ U <;> simp [hx, e, h]
  have hz (i) : ∀ᵐ x ∂volume, x ∈ U → (D - H - P) i x = b i := by
    filter_upwards [Lp.coeFn_sub (D i) (H i), Lp.coeFn_sub (D i - H i) (P i),
      hp i] with x hx hy hw h
    change (D i - H i - P i) x = _
    simp only [hy, Pi.sub_apply, hx, hw, e, Set.indicator_of_mem h]
    ring
  apply flux_comparison _ H (by positivity)
  intro φ t
  have ha := constant_patch_pair _ b hz t
  rw [inner_sub_left, inner_sub_left] at ha
  rw [show ⟪H, testGradient t⟫ = ⟪D, testGradient t⟫ - ⟪P, testGradient t⟫ by linarith,
    add_mul, ← hn]
  exact (abs_sub _ _).trans (add_le_add (hd φ t) (abs_real_inner_le_norm _ _))

open EllipticPdes.Extension

/-- Project the tangential gradient quotient using the original weak
equation. The shift stays in the larger patch. Subtracting b costs
nothing, even when b depends on the radius and the step. -/
theorem quotient_patch_projection {r R : ℝ} (k : Fin d) (h c : ℝ)
    (hr : r + ‖hshift k.succ h‖ ≤ R)
    {Ω : Set E} {γ : E → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hind : IndepCoord 0 γ) (hpatch : halfBall d R ⊆ shear 0 γ ⁻¹' Ω)
    {g : Fin (d + 1) → E → ℝ} {f : E → ℝ}
    (hw : ∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x in Ω, ∑ i, g i x * partialD i ψ x = ∫ x in Ω, f x * ψ x)
    (hf : AEStronglyMeasurable (f ∘ shear 0 γ) volume)
    {B : ℝ} (hb : 0 ≤ B) (ho : ∀ x ∈ halfBall d R, |f (shear 0 γ x) - c| ≤ B)
    (F Q : FluxL2 d) (b : Fin (d+1) → ℝ)
    (hF : ∀ i, ∀ᵐ x ∂volume, x ∈ halfBall d R → F i x = chartFlux γ g i x) :
    let H := quotientGradient Q k h
    let D := quotientGradient F k h
    let J := ∑ i, ∫ x in halfBall d r, (D i x - H i x - b i)^2
    ∃ W : FluxL2 d, H - W ∈ (patchGradients (halfBall d r)).topologicalClosure ∧
      ‖H - W‖ ≤ B * Real.sqrt (volume.real (halfBall d R)) + Real.sqrt J ∧
      ∀ φ, ∀ t : IsTestFn (halfBall d r) φ, ⟪W, testGradient t⟫ = 0 := by
  intro H D J
  let v := hshift k.succ h
  let G : FluxL2 d := WithLp.toLp 2 fun i => transL2 v (F i)
  have hsub : halfBall d r ⊆ halfBall d R := fun _ hx =>
    ⟨ball_subset_ball ((le_add_of_nonneg_right (norm_nonneg v)).trans hr) hx.1, hx.2⟩
  have hG (i) : ∀ᵐ x ∂volume, x ∈ halfBall d r → G i x = chartFlux γ g i (x + v) := by
    filter_upwards [coeFn_transLp volume v (F i), ae_comp_add_right v (hF i)] with x hx hy hu
    refine hx.trans (hy ⟨mem_ball_zero_iff.mpr ((norm_add_le x v).trans_lt
      ((add_lt_add_left (mem_ball_zero_iff.mp hu.1) _).trans_le hr)), ?_⟩)
    have hv : v 0 = 0 := by simp [v, hshift, PiLp.smul_apply]
    simpa [PiLp.add_apply, hv] using hu.2
  obtain ⟨Z,_,hz,ht⟩ := chart_flux_comparison k h c hr hγ hind hpatch hw hf hb ho F G
    (fun i => (hF i).mono fun _ hx hu => hx (hsub hu)) hG
  have he : D = h⁻¹ • (G - F) := by
    apply PiLp.ext
    intro i
    exact diffQuot_apply k.succ h (F i)
  refine frozen_test (measurableSet_halfBall d r)
    ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne H D b (by positivity) ?_
  intro φ t
  rw [he, ← sub_zero ⟪_, testGradient t⟫, ← ht φ t, ← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

open scoped NNReal

/-- An almost everywhere identity on twice the patch determines all
tangential difference quotients on the patch. -/
theorem quotient_patch_ae {r : ℝ} (k : Fin d) {h : ℝ} (hh : |h| < r)
    {Q : FluxL2 d} {g : Fin (d+1) → E → ℝ}
    (hg : ∀ i, ∀ᵐ x ∂volume, x ∈ halfBall d (2*r) → Q i x = g i x) (i : Fin (d+1)) :
    ∀ᵐ x ∂volume.restrict (halfBall d r), quotientGradient Q k h i x =
      (g i (x + hshift k.succ h) - g i x) / h := by
  have hr := (abs_nonneg h).trans_lt hh
  filter_upwards [ae_restrict_mem (measurableSet_halfBall d r),
    ae_restrict_of_ae (coeFn_diffQuot k.succ h (Q i)), ae_restrict_of_ae (hg i),
    ae_restrict_of_ae (ae_comp_add_right (hshift k.succ h) (hg i))] with x hx he ha hb
  have hs := tangential_add_hshift_mem_halfBall d (2*r) k (h := h) (by linarith)
    (x := x) (by rwa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)])
  exact he.trans (by rw [hb hs, ha ⟨ball_subset_ball (by linarith : r ≤ 2*r) hx.1, hx.2⟩])

/-- The frozen error in the projected equation is controlled by the
quotient energy times r², the gradient oscillation and the mean term. -/
theorem quotient_patch_error (c : CkChart (d+1) 3) (hc : c.dir = 0)
    (hn : ∀ i j, shearMatrix 0 c.graph 0 i j = if i = j then 1 else 0)
    {K : Set E} (hk : IsCompact K) :
    ∃ L : ℝ≥0, ∀ {r : ℝ}, ball 0 (2*r) ⊆ K → ∀ (k : Fin d) {h : ℝ}, |h| < r →
    ∀ (F Q : FluxL2 d) (g : Fin (d+1) → E → ℝ) (b : Fin (d+1) → ℝ),
    (∀ i, ∀ᵐ x ∂volume, x ∈ halfBall d (2*r) → F i x = chartFlux c.graph g i x) →
    (∀ i, ∀ᵐ x ∂volume, x ∈ halfBall d (2*r) → Q i x = shearGrad 0 c.graph g i x) →
    let U := halfBall d r
    let H := quotientGradient Q k h
    let D := quotientGradient F k h
    ∃ a : Fin (d+1) → ℝ, (∑ j, ∫ x in U, (D j x - H j x - a j)^2) ≤
      (d+1 : ℝ) * (3 * (L : ℝ)^2 *
        (4 * r^2 * (∫ x in U, (∑ i, |H i x|)^2) + (∫ x in U, (∑ i, |Q i x - b i|)^2) +
          r^2 * (∑ i, |b i|)^2 * volume.real U)) := by
  obtain ⟨L,hl⟩ := chart_error_energy c hc hk
  refine ⟨L,?_⟩
  intro r hr k h hh F Q g b hF hQ U H D
  let v := hshift k.succ h
  let A := shearMatrix 0 c.graph
  let a := fun j => ∑ i, (A (0 + v) i j - A 0 i j) / h * b i
  let μ := volume.restrict U
  have hu := measurableSet_halfBall d r
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top⟩
  have hp := (abs_nonneg h).trans_lt hh
  have hs : ball (0 : E) r ⊆ ball 0 (2*r) := ball_subset_ball (by linarith)
  have hv (x : E) (hx : x ∈ ball 0 r) : x + v ∈ K := by
    apply hr
    rw [mem_ball_zero_iff]
    refine (norm_add_le _ _).trans_lt ?_
    rw [show ‖v‖ = |h| by simp [v, hshift, norm_smul]]
    linarith [mem_ball_zero_iff.mp hx]
  let G := shearGrad 0 c.graph g
  let q := fun x i => (G i (x + v) - G i x) / h
  have he : ∀ᵐ x ∂μ, ∀ i, H i x = q x i := ae_all_iff.mpr (quotient_patch_ae k hh hQ)
  have hg : ∀ᵐ x ∂μ, ∀ i, Q i x = G i x := by
    filter_upwards [ae_restrict_mem hu, ae_restrict_of_ae (ae_all_iff.mpr hQ)] with x hx hy i
    exact hy i ⟨hs hx.1,hx.2⟩
  have hq : MemLp (fun x => ∑ i, |q x i|) 2 μ := by
    apply memLp_finsetSum
    intro i _
    exact (((Lp.memLp (H i)).restrict U).ae_eq (he.mono fun _ hx => hx i)).norm
  have ho : MemLp (fun x => ∑ i, |G i x - b i|) 2 μ := by
    apply memLp_finsetSum
    intro i _
    exact ((((Lp.memLp (Q i)).restrict U).ae_eq (hg.mono fun _ hx => hx i)).sub
      (memLp_const (b i))).norm
  let P := 3 * (L : ℝ)^2 * (4*r^2 * (∫ x in U, (∑ i, |H i x|)^2) +
    (∫ x in U, (∑ i, |Q i x - b i|)^2) + r^2 * (∑ i, |b i|)^2 * volume.real U)
  have hbound (j) : (∫ x in U, (D j x - H j x - a j)^2) ≤ P := by
    let T := fun x => (chartFlux c.graph g j (x + v) - chartFlux c.graph g j x) / h -
      (∑ i, A 0 i j * q x i) - a j
    have ht : (fun x => D j x - H j x - a j) =ᵐ[μ] T := by
      filter_upwards [he, quotient_patch_ae k hh hF j] with x hx hy
      change D j x = _ at hy
      simp only [T, hy, hx, A, hn, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, v]
    have hm : MemLp (fun x => D j x - H j x - a j) 2 μ :=
      (((Lp.memLp (D j)).sub (Lp.memLp (H j))).restrict U).sub (memLp_const _)
    have hb := (hl 0 r (hs.trans hr) k h hh.le g b j hv U hu Set.inter_subset_left hq ho
      (hm.aestronglyMeasurable.congr ht)).2
    have heq := integral_congr_ae (ht.mono fun _ hx => congrArg (fun z : ℝ => z^2) hx)
    refine heq.le.trans (hb.trans_eq ?_)
    have eq₁ : (∫ x in U, (∑ i, |q x i|)^2) = ∫ x in U, (∑ i, |H i x|)^2 := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      simp only [hx]
    have eq₂ : (∫ x in U, (∑ i, |G i x - b i|)^2) = ∫ x in U, (∑ i, |Q i x - b i|)^2 := by
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      simp only [hx]
    unfold P
    rw [← eq₁, ← eq₂]
  refine ⟨a, (Finset.sum_le_sum (s := Finset.univ) fun j _ => hbound j).trans_eq ?_⟩
  simp [Finset.sum_const, nsmul_eq_mul, P]

/-- The same projection controls the energy of a cutoff quotient.
For a potential w with gradient H, take V to be the gradient of χw,
T the gradient of χ²w and Z the product of w with the gradient of χ. -/
theorem cutoff_projection_bound {U : Set E} {H W V T Z : FluxL2 d} {χ : E → ℝ}
    (hw : ∀ φ, ∀ t : IsTestFn U φ, ⟪W, testGradient t⟫ = 0)
    (ht : T ∈ (patchGradients U).topologicalClosure)
    (hc : ∀ x, |χ x| ≤ 1)
    (hv : ∀ i, ∀ᵐ x ∂volume, V i x = χ x * H i x + Z i x)
    (he : ∀ i, ∀ᵐ x ∂volume, T i x = χ x * (V i x + Z i x)) :
    ‖V‖ ≤ ‖H - W‖ + ‖Z‖ := by
  have hz : ⟪W,T⟫ = 0 := by
    have hs : ((patchGradients U).topologicalClosure : Set (FluxL2 d)) ⊆
        {Y | ⟪W,Y⟫ = 0} := by
      rw [Submodule.topologicalClosure_coe]
      apply closure_minimal _ (isClosed_eq (by fun_prop) continuous_const)
      rintro _ ⟨φ,t,rfl⟩
      exact hw φ t
    exact hs ht
  have hn : ‖T‖ ≤ ‖V + Z‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_le_sum
    intro i _
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine le_trans (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) ?_) (one_mul _).le
    filter_upwards [he i, Lp.coeFn_add (V i) (Z i)] with x hx hy
    change ‖T i x‖ ≤ 1 * ‖(V i + Z i) x‖
    rw [hx, hy, Pi.add_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _)
  have hid : ⟪H,T⟫ = ⟪V-Z,V+Z⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [PiLp.sub_apply, PiLp.add_apply, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv i, he i, Lp.coeFn_sub (V i) (Z i),
      Lp.coeFn_add (V i) (Z i)] with x hx hy hu ha
    simp only [RCLike.inner_apply, conj_trivial, hu, ha, Pi.sub_apply, Pi.add_apply, hy, hx]
    ring
  have hb := (real_inner_le_norm (H-W) T).trans
    (mul_le_mul_of_nonneg_left (hn.trans (norm_add_le _ _)) (norm_nonneg _))
  rw [inner_sub_left, hz, sub_zero, hid, inner_sub_left, inner_add_right, inner_add_right,
    real_inner_comm (Z : FluxL2 d) V, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hb
  by_contra! h
  have hp : 0 < ‖V‖ + ‖Z‖ := by linarith [norm_nonneg (H-W), norm_nonneg Z]
  nlinarith [mul_pos (sub_pos.mpr h) hp]

/-- The weak equation gives a comparison on every sufficiently small
half-ball. One projection bounds both the local test energy and the
oscillation of each reflected gradient quotient. -/
theorem chart_quotient_estimate (c : CkChart (d+1) 3) (hc : c.dir = 0)
    (hn : ∀ i j, shearMatrix 0 c.graph 0 i j = if i = j then 1 else 0)
    {K : Set E} (hk : IsCompact K) :
    ∃ (L : ℝ≥0) (C : ℝ), 0 ≤ C ∧ ∀ {R : ℝ}, 0 < R → ball 0 (2*(4*R)) ⊆ K →
    ∀ (k : Fin d) {h : ℝ}, |h| < 4*R →
    ∀ {Ω : Set E}, halfBall d (2*(4*R)) ⊆ shear 0 c.graph ⁻¹' Ω →
    ∀ {g : Fin (d+1) → E → ℝ} {f : E → ℝ},
    (∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x in Ω, ∑ i, g i x * partialD i ψ x = ∫ x in Ω, f x * ψ x) →
    AEStronglyMeasurable (f ∘ shear 0 c.graph) volume →
    ∀ {B : ℝ}, 0 ≤ B → ∀ a : ℝ, (∀ x ∈ halfBall d (2*(4*R)), |f (shear 0 c.graph x) - a| ≤ B) →
    ∀ (Q : FluxL2 d) {u : EucL2 (d+1)},
    (∀ i, ∀ᵐ x ∂volume, x ∈ halfBall d (2*(4*R)) → Q i x = shearGrad 0 c.graph g i x) →
    (∀ i, HasWeakDeriv i u (Q i)) → (∀ i, Integrable (Q i) volume) →
    (∀ i, ∀ᵐ x ∂volume, x 0 ≤ 0 → Q i x = 0) →
    ∀ b : Fin (d+1) → ℝ,
    let U := halfBall d (4*R)
    let H := quotientGradient Q k h
    let J := (d+1 : ℝ) * (3 * (L : ℝ)^2 *
      (4 * (4*R)^2 * (∫ x in U, (∑ i, |H i x|)^2) + (∫ x in U, (∑ i, |Q i x - b i|)^2) +
        (4*R)^2 * (∑ i, |b i|)^2 * volume.real U))
    let M := B * Real.sqrt (volume.real (halfBall d (2*(4*R)))) + Real.sqrt J
    (∀ (V T Z : FluxL2 d) (χ : E → ℝ), T ∈ (patchGradients U).topologicalClosure →
      (∀ x, |χ x| ≤ 1) →
      (∀ i, ∀ᵐ x ∂volume, V i x = χ x * H i x + Z i x) →
      (∀ i, ∀ᵐ x ∂volume, T i x = χ x * (V i x + Z i x)) →
      ‖V‖ ≤ M + ‖Z‖) ∧
    ∀ r : ℝ, 0 < r → r ≤ R → ∀ i, gradientExcess H i r ≤ 8 * M^2 +
      2 * (C * (8 * M^2 + 2 * gradientExcess H i (4*R)) * (r/R)^(d+1+2)) := by
  obtain ⟨L,he⟩ := quotient_patch_error c hc hn hk
  obtain ⟨C,hC,hd⟩ := quotient_comparison_decay d
  obtain ⟨_,hl⟩ := local_flux c hc hn hk
  refine ⟨L,C,hC,?_⟩
  intro R hR hK k h hh Ω hpatch g f hw hf B hb a ho Q u hg hq hi hz b U H J M
  obtain ⟨F,hF,_,_⟩ := hl _ (by positivity) hK Q g hg
  obtain ⟨p,hp⟩ := he hK k hh F Q g b hF hg
  have hind := c.graph_indep
  rw [hc] at hind
  have hr : 4*R + ‖hshift k.succ h‖ ≤ 2*(4*R) := by
    rw [show ‖hshift k.succ h‖ = |h| by simp [hshift, norm_smul]]
    linarith
  obtain ⟨W,_,hm,ht⟩ := quotient_patch_projection k h a hr
    (c.graph_contDiff.of_le (by norm_num)) hind hpatch hw hf hb ho F Q p hF
  have hdist : ‖H-W‖ ≤ M := hm.trans (add_le_add_right (Real.sqrt_le_sqrt hp) _)
  constructor
  · intro V T Z χ hT hχ hV hZ
    exact (cutoff_projection_bound ht hT hχ hV hZ).trans (add_le_add_left hdist _)
  intro r hr0 hrR i
  obtain ⟨P,hdist',hdec⟩ := hd Q H W hq hi hz k h R ht
  have hnorm : ‖H-P‖ ≤ M := hdist'.trans (by simpa [H] using hdist)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have houter := gradientExcess_le P H i (4*R)
  rw [norm_sub_rev] at houter
  refine (gradientExcess_le H P i r).trans (add_le_add
    (mul_le_mul_of_nonneg_left hs (by norm_num)) (mul_le_mul_of_nonneg_left
      ((hdec i r hr0 hrR).trans ?_) (by norm_num)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (houter.trans (add_le_add_left (mul_le_mul_of_nonneg_left hs (by norm_num)) _))
    hC) (by positivity)

end EllipticPdes.Regularity
