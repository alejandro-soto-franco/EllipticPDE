/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.TangentialDual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # A divergence-free comparison for translated fluxes -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticPdes.Sobolev
open scoped RealInnerProductSpace
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- The ambient energy space for zero-extended test gradients. -/
abbrev FluxL2 (d : ℕ) := PiLp 2 (fun _ : Fin (d + 1) => EucL2 (d + 1))

/-- Use whole-space norms to pair with translated fields. -/
def testGradient {U : Set E} {φ : E → ℝ} (h : IsTestFn U φ) : FluxL2 d :=
  WithLp.toLp 2 fun i => ((h.continuous_partialD i).memLp_of_hasCompactSupport
    (μ := volume) (p := 2) (h.hasCompactSupport_partialD i)).toLp _

/-- Gradients of smooth tests supported in the patch. -/
def patchGradients (U : Set E) : Submodule ℝ (FluxL2 d) where
  carrier := {G | ∃ (φ : E → ℝ) (h : IsTestFn U φ), testGradient h = G}
  zero_mem' := by
    refine ⟨0, IsTestFn.zero, ?_⟩
    ext i
    simp only [testGradient, PiLp.toLp_apply, PiLp.zero_apply]
    rw [MemLp.toLp_congr _ MemLp.zero (Filter.EventuallyEq.of_eq (partialD_zero i)),
      MemLp.toLp_zero]
  add_mem' := by
    rintro _ _ ⟨φ, h, rfl⟩ ⟨ψ, g, rfl⟩
    refine ⟨_, h.add g, ?_⟩
    apply PiLp.ext
    intro i
    simp only [testGradient, PiLp.toLp_apply, PiLp.add_apply, ← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq
      (partialD_add (h.1.differentiable (by simp)) (g.1.differentiable (by simp)) i))
  smul_mem' := by
    rintro a _ ⟨φ, h, rfl⟩
    refine ⟨_, h.const_smul a, ?_⟩
    apply PiLp.ext
    intro i
    simp only [testGradient, PiLp.toLp_apply, PiLp.smul_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq
      (partialD_const_smul (h.1.differentiable (by simp)) a i))

/-- Remove the gradient part of a flux. A bound on its action on smooth
test gradients controls the distance to the divergence-free part. -/
theorem flux_comparison (U : Set E) (F : FluxL2 d) {B : ℝ} (hb : 0 ≤ B)
    (ht : ∀ (φ : E → ℝ) (h : IsTestFn U φ),
      |⟪F, testGradient h⟫| ≤ B * ‖testGradient h‖) :
    ∃ W : FluxL2 d, F - W ∈ (patchGradients U).topologicalClosure ∧
      ‖F - W‖ ≤ B ∧ ∀ (φ : E → ℝ) (h : IsTestFn U φ), ⟪W, testGradient h⟫ = 0 := by
  let K := (patchGradients U).topologicalClosure
  let : CompleteSpace K := (patchGradients U).isClosed_topologicalClosure.completeSpace_coe
  let P := K.starProjection F
  have hp : P ∈ K := K.starProjection_apply_mem F
  have hc : (K : Set (FluxL2 d)) ⊆ {G | |⟪F, G⟫| ≤ B * ‖G‖} := by
    rw [show K = (patchGradients U).topologicalClosure from rfl,
      Submodule.topologicalClosure_coe]
    apply closure_minimal _ (isClosed_le (by fun_prop) (by fun_prop))
    rintro _ ⟨φ, h, rfl⟩
    exact ht φ h
  have he : ⟪F - P, P⟫ = 0 := Submodule.starProjection_inner_eq_zero F P hp
  rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at he
  have hd : |⟪F, P⟫| ≤ B * ‖P‖ := hc hp
  rw [he, abs_of_nonneg (sq_nonneg _)] at hd
  refine ⟨F - P, ?_, ?_, fun φ h => Submodule.starProjection_inner_eq_zero F _
    ((patchGradients U).le_topologicalClosure (show testGradient h ∈ patchGradients U
      from ⟨φ, h, rfl⟩))⟩
  · rwa [sub_sub_cancel]
  · rw [sub_sub_cancel]
    nlinarith [norm_nonneg P]

theorem flux_pairing {U : Set E} (F : FluxL2 d) (g : Fin (d + 1) → E → ℝ)
    (hg : ∀ i, ∀ᵐ x ∂volume, x ∈ U → F i x = g i x)
    {φ : E → ℝ} (h : IsTestFn U φ) :
    ⟪F, testGradient h⟫ = ∫ x, ∑ i, g i x * partialD i φ x := by
  have he (i : Fin (d + 1)) : (fun x => ⟪F i x, testGradient h i x⟫) =ᵐ[volume]
      fun x => g i x * partialD i φ x := by
    have hm : MemLp (partialD i φ) 2 volume :=
      (h.continuous_partialD i).memLp_of_hasCompactSupport (h.hasCompactSupport_partialD i)
    filter_upwards [hg i, hm.coeFn_toLp] with x hx hy
    change testGradient h i x = _ at hy
    rw [RCLike.inner_apply, conj_trivial, hy]
    by_cases hz : partialD i φ x = 0
    · simp [hz]
    rw [hx (h.2.2 (tsupport_partialD_subset i φ (subset_tsupport _ hz))), mul_comm]
  rw [PiLp.inner_apply, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => by rw [L2.inner_def]; exact integral_congr_ae (he i)
  · intro i _
    exact (L2.integrable_inner (F i) (testGradient h i)).congr (he i)

open EllipticPdes.Extension

/-- Compare the difference quotient of two chart fluxes with an exactly
divergence-free field. The representatives may be cut off outside the
smaller half-ball. Only the forcing oscillation enters the error. -/
theorem chart_flux_comparison {r R : ℝ} (k : Fin d) (h c : ℝ)
    (hr : r + ‖hshift k.succ h‖ ≤ R)
    {Ω : Set E} {γ : E → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hind : IndepCoord 0 γ) (hpatch : halfBall d R ⊆ shear 0 γ ⁻¹' Ω)
    {g : Fin (d + 1) → E → ℝ} {f : E → ℝ}
    (hw : ∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x in Ω, ∑ i, g i x * partialD i ψ x = ∫ x in Ω, f x * ψ x)
    (hf : AEStronglyMeasurable (f ∘ shear 0 γ) volume)
    {B : ℝ} (hb : 0 ≤ B) (ho : ∀ x ∈ halfBall d R, |f (shear 0 γ x) - c| ≤ B)
    (F G : FluxL2 d)
    (hF : ∀ i, ∀ᵐ x ∂volume, x ∈ halfBall d r → F i x = chartFlux γ g i x)
    (hG : ∀ i, ∀ᵐ x ∂volume, x ∈ halfBall d r → G i x = chartFlux γ g i (x + hshift k.succ h)) :
    let D := h⁻¹ • (G - F)
    ∃ W : FluxL2 d, D - W ∈ (patchGradients (halfBall d r)).topologicalClosure ∧
      ‖D - W‖ ≤ B * Real.sqrt (volume.real (halfBall d R)) ∧
      ∀ (φ : E → ℝ) (t : IsTestFn (halfBall d r) φ), ⟪W, testGradient t⟫ = 0 := by
  intro D
  apply flux_comparison _ D (by positivity)
  intro φ t
  rw [show D = h⁻¹ • (G - F) from rfl, real_inner_smul_left, inner_sub_left,
    flux_pairing G _ hG t, flux_pairing F _ hF t, ← div_eq_inv_mul]
  exact (chart_flux_dual k h c hr hγ hind hpatch hw hf hb ho t).trans
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (testGradient t) k.succ) (by positivity))

/-- Transfer a flux comparison to the unweighted gradient Q. When Q is
a gradient on U, subtracting an element of the closed space of test
gradients preserves its boundary values at the level of potentials.
The error term measures the cost of freezing at the identity. -/
theorem gradient_comparison {U : Set E} {D W : FluxL2 d}
    (hw : ∀ (φ : E → ℝ) (t : IsTestFn U φ), ⟪W, testGradient t⟫ = 0)
    (Q : FluxL2 d) :
    ∃ P : FluxL2 d, Q - P ∈ (patchGradients U).topologicalClosure ∧
      ‖Q - P‖ ≤ ‖D - W‖ + ‖Q - D‖ ∧
      ∀ (φ : E → ℝ) (t : IsTestFn U φ), ⟪P, testGradient t⟫ = 0 := by
  apply flux_comparison _ Q (by positivity)
  intro φ t
  have he : ⟪Q, testGradient t⟫ = ⟪D - W, testGradient t⟫ + ⟪Q - D, testGradient t⟫ := by
    rw [inner_sub_left, inner_sub_left, hw φ t]
    ring
  rw [he, add_mul]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))

open Metric

/-- A shift by the diameter separates the support of the test from
its translate. This gives a local H⁻¹ bound for the forcing. -/
theorem patch_forcing {R : ℝ} (hr : 0 < R) {f φ : E → ℝ}
    (hf : MemLp ((halfBall d R).indicator f) 2 volume)
    (t : IsTestFn (halfBall d R) φ) :
    |∫ x, f x * φ x| ≤ 2 * R * ‖hf.toLp _‖ * ‖testGradient t‖ := by
  let v := hshift (0 : Fin (d + 1)) (2 * R)
  have hv : ‖v‖ = 2 * R := by simp [v, hshift, norm_smul, abs_of_pos hr]
  have hm : MemLp φ 2 volume := t.1.continuous.memLp_of_hasCompactSupport t.2.1
  have hd : MemLp (partialD 0 φ) 2 volume :=
    (t.continuous_partialD 0).memLp_of_hasCompactSupport (t.hasCompactSupport_partialD 0)
  let z := hf.toLp _
  let q := diffQuot 0 (2 * R) (hm.toLp φ)
  have he : (∫ x, f x * φ x) = -(2 * R) * ⟪z, q⟫ := by
    rw [L2.inner_def, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hm.coeFn_toLp, coeFn_diffQuot 0 (2 * R) (hm.toLp φ),
      (measurePreserving_add_right volume v).quasiMeasurePreserving.ae_eq_comp
        hm.coeFn_toLp] with x hz hy hq ht
    change hm.toLp φ (x + v) = φ (x + v) at ht
    change q x = (hm.toLp φ (x + v) - hm.toLp φ x) / (2 * R) at hq
    change z x = _ at hz
    rw [RCLike.inner_apply, conj_trivial, hz, hq, ht, hy]
    by_cases hx : x ∈ halfBall d R
    · have ht' : φ (x + v) = 0 := by
        by_contra hn
        have hi := mem_ball_zero_iff.mp (t.2.2 (subset_tsupport _ hn)).1
        have hj := mem_ball_zero_iff.mp hx.1
        have hh := norm_sub_le (x + v) x
        rw [add_sub_cancel_left, hv] at hh
        linarith
      rw [Set.indicator_of_mem hx, ht']
      field_simp
      ring
    · have hz' : φ x = 0 := by
        by_contra hn
        exact hx (t.2.2 (subset_tsupport _ hn))
      simp [Set.indicator_of_notMem hx, hz']
  rw [he, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * R), mul_assoc (2 * R) ‖hf.toLp _‖]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm z q).trans
    (mul_le_mul_of_nonneg_left ((norm_diffQuot_le_of_contDiff 0 (2 * R) φ t.1 t.2.1 hm hd).trans
      (PiLp.norm_apply_le (testGradient t) 0)) (norm_nonneg z))) (by positivity)

/-- Compare the gradient with a harmonic replacement directly from
the weak equation. F is the transformed flux and Q the gradient. -/
theorem chart_gradient_replacement {R : ℝ} (hr : 0 < R)
    {Ω : Set E} {γ : E → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hind : IndepCoord 0 γ) (hpatch : halfBall d R ⊆ shear 0 γ ⁻¹' Ω)
    {g : Fin (d + 1) → E → ℝ} {f : E → ℝ}
    (hw : ∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x in Ω, ∑ i, g i x * partialD i ψ x = ∫ x in Ω, f x * ψ x)
    (hf : MemLp ((halfBall d R).indicator (f ∘ shear 0 γ)) 2 volume)
    (F Q : FluxL2 d)
    (hF : ∀ i, ∀ᵐ x ∂volume, x ∈ halfBall d R → F i x = chartFlux γ g i x) :
    ∃ P : FluxL2 d, Q - P ∈ (patchGradients (halfBall d R)).topologicalClosure ∧
      ‖Q - P‖ ≤ 2 * R * ‖hf.toLp _‖ + ‖Q - F‖ ∧
      ∀ φ, ∀ t : IsTestFn (halfBall d R) φ, ⟪P, testGradient t⟫ = 0 := by
  apply flux_comparison _ Q (by positivity)
  intro φ t
  have he : ⟪Q, testGradient t⟫ = ⟪F, testGradient t⟫ + ⟪Q - F, testGradient t⟫ := by
    rw [inner_sub_left]
    ring
  rw [he, flux_pairing F _ hF t, chart_flux_weak hγ hind hpatch hw φ t, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (patch_forcing hr hf t)
    (abs_real_inner_le_norm _ _))

end EllipticPdes.Regularity
