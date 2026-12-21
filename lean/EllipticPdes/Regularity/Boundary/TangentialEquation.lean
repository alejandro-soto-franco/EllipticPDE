/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.Localisation
public import EllipticPdes.Regularity.Boundary.TangentialDiffQuotientMem

/-! # Tangential translations of a divergence equation

Translate the test in the opposite direction to the solution. A tangential
shift stays in the half space. The radius loss accounts for the spherical cap.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric EllipticPdes.Sobolev EllipticPdes.Embedding
open scoped ENNReal NNReal

namespace EllipticPdes.Regularity

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- Translate a test back before applying the original weak equation. -/
theorem tangential_test_translate {r R : ℝ} {v : E} (hv : v 0 = 0) (hr : r + ‖v‖ ≤ R)
    {φ : E → ℝ} (hφ : IsTestFn (halfBall d r) φ) :
    IsTestFn (halfBall d R) (fun x => φ (x - v)) := by
  refine ⟨hφ.1.comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
  · exact hφ.2.1.comp_homeomorph (Homeomorph.subRight v)
  · change tsupport (φ ∘ Homeomorph.subRight v) ⊆ _
    rw [tsupport_comp_homeomorph]
    intro x hx
    have h : x - v ∈ halfBall d r := hφ.2.2 hx
    refine ⟨?_, ?_⟩
    · have h₁ := h.1
      rw [mem_ball, dist_zero_right] at h₁ ⊢
      exact (norm_le_norm_sub_add x v).trans_lt ((add_lt_add_left h₁ _).trans_le hr)
    · simpa [PiLp.sub_apply, hv] using h.2

/-- Move a test through a translation whose image remains in the weak equation patch. -/
theorem flux_translate_on {U V : Set E} {v : E} (hs : ∀ x ∈ U, x + v ∈ V)
    {F : Fin (d + 1) → E → ℝ} {f : E → ℝ}
    (hw : ∀ ψ, IsTestFn V ψ →
      ∫ x, ∑ i, F i x * partialD i ψ x = ∫ x, f x * ψ x)
    {φ : E → ℝ} (hφ : IsTestFn U φ) :
    ∫ x, ∑ i, F i (x + v) * partialD i φ x = ∫ x, f (x + v) * φ x := by
  have htst : IsTestFn V (fun y => φ (y - v)) := by
    refine ⟨hφ.1.comp (contDiff_id.sub contDiff_const),
      hφ.2.1.comp_homeomorph (Homeomorph.subRight v), ?_⟩
    change tsupport (φ ∘ Homeomorph.subRight v) ⊆ V
    rw [tsupport_comp_homeomorph]
    intro x hx
    simpa using hs (x - v) (hφ.2.2 hx)
  have he := hw _ htst
  have ht (i : Fin (d + 1)) (x : E) :
      partialD i (fun y => φ (y - v)) (x + v) = partialD i φ x := by
    have hd : HasFDerivAt (fun y => φ (y - v)) (fderiv ℝ φ x) (x + v) := by
      simpa [Function.comp_def] using
        ((hφ.1.differentiable (by simp)) ((x + v) - v)).hasFDerivAt.comp
          (x + v) ((hasFDerivAt_id (x + v)).sub_const v)
    rw [partialD_apply, hd.fderiv]
    rfl
  rw [← integral_add_right_eq_self _ v,
    ← integral_add_right_eq_self (fun x => f x * φ (x - v)) v] at he
  simpa only [ht, add_sub_cancel_right] using he

/-- A translated flux solves the translated equation on the smaller half-ball.
The flux and forcing are extended outside the patch arbitrarily because the
test and its derivatives vanish there. -/
theorem tangential_flux_translate {r R : ℝ} {v : E} (hv : v 0 = 0) (hr : r + ‖v‖ ≤ R)
    {F : Fin (d + 1) → E → ℝ} {f : E → ℝ}
    (hw : ∀ ψ, IsTestFn (halfBall d R) ψ →
      ∫ x, ∑ i, F i x * partialD i ψ x = ∫ x, f x * ψ x)
    {φ : E → ℝ} (hφ : IsTestFn (halfBall d r) φ) :
    ∫ x, ∑ i, F i (x + v) * partialD i φ x = ∫ x, f (x + v) * φ x := by
  apply flux_translate_on (U := halfBall d r) (V := halfBall d R) _ hw hφ
  intro x hx
  refine ⟨mem_ball_zero_iff.mpr ((norm_add_le x v).trans_lt ?_), ?_⟩
  · linarith [mem_ball_zero_iff.mp hx.1]
  · simpa [PiLp.add_apply, hv] using hx.2

open EllipticPdes.Extension

/-- Divergence flux in flattened coordinates, indexed by the test derivative. -/
def chartFlux (γ : E → ℝ) (g : Fin (d + 1) → E → ℝ) (l : Fin (d + 1)) (y : E) :=
  ∑ i, shearMatrix 0 γ y i l * shearGrad 0 γ g i y

/-- Restrict the transformed Poisson equation to tests inside a half-ball. -/
theorem chart_flux_weak {R : ℝ} {Ω : Set E} {γ : E → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hind : IndepCoord 0 γ) (hpatch : halfBall d R ⊆ shear 0 γ ⁻¹' Ω)
    {g : Fin (d + 1) → E → ℝ} {f : E → ℝ}
    (hw : ∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x in Ω, ∑ i, g i x * partialD i ψ x = ∫ x in Ω, f x * ψ x)
    (φ : E → ℝ) (hφ : IsTestFn (halfBall d R) φ) :
    ∫ x, ∑ l, chartFlux γ g l x * partialD l φ x = ∫ x, (f ∘ shear 0 γ) x * φ x := by
  have hsub := hφ.2.2.trans hpatch
  have he := poisson_shear hγ hind hw (φ := φ) ⟨hφ.1, hφ.2.1, hsub⟩
  have hpair (y : E) :
      ∑ l, chartFlux γ g l y * partialD l φ y =
      ∑ i, unshearGrad 0 (fun k => partialD k γ y) (fun k => shearGrad 0 γ g k y) i *
        unshearGrad 0 (fun k => partialD k γ y) (fun k => partialD k φ y) i := by
    rw [← shearMatrix_form, Finset.sum_comm]
    simp only [chartFlux, Finset.sum_mul]
  simp_rw [← hpair] at he
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [show partialD i φ y = 0 from image_eq_zero_of_notMem_tsupport
      (fun h => hy (hsub (tsupport_partialD_subset i φ h))), mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [show φ y = 0 from image_eq_zero_of_notMem_tsupport (fun h => hy (hsub h)),
        mul_zero])] at he
  exact he

/-- The translated equation minus the original equation. The coefficient
difference multiplies the old gradient, while the shifted matrix acts on
the gradient difference. -/
theorem tangential_flux_difference {r R : ℝ} {v : E} (hv : v 0 = 0) (hr : r + ‖v‖ ≤ R)
    {A : E → Fin (d + 1) → Fin (d + 1) → ℝ} {G : Fin (d + 1) → E → ℝ} {f : E → ℝ}
    (hw : ∀ ψ, IsTestFn (halfBall d R) ψ →
      ∫ x, ∑ l, (∑ i, A x i l * G i x) * partialD l ψ x = ∫ x, f x * ψ x)
    {φ : E → ℝ} (hφ : IsTestFn (halfBall d r) φ)
    (hi : ∀ w ∈ ({0, v} : Set E), Integrable
      (fun x => ∑ l, (∑ i, A (x + w) i l * G i (x + w)) * partialD l φ x) volume)
    (hf : ∀ w ∈ ({0, v} : Set E), Integrable (fun x => f (x + w) * φ x) volume) (h : ℝ) :
    ∫ x, (∑ l, (∑ i, (A (x + v) i l * (G i (x + v) - G i x) +
      (A (x + v) i l - A x i l) * G i x)) * partialD l φ x) / h =
      ∫ x, ((f (x + v) - f x) * φ x) / h := by
  have h₁ := tangential_flux_translate hv hr
    (F := fun l x => ∑ i, A x i l * G i x) hw hφ
  have h₂ := hw φ ⟨hφ.1, hφ.2.1, fun _ hx =>
    ⟨ball_subset_ball ((le_add_of_nonneg_right (norm_nonneg v)).trans hr) (hφ.2.2 hx).1,
      (hφ.2.2 hx).2⟩⟩
  have hi₀ := hi 0 (by simp)
  have hf₀ := hf 0 (by simp)
  simp only [add_zero] at hi₀ hf₀
  have halg (x : E) (i l : Fin (d + 1)) :
      A (x + v) i l * (G i (x + v) - G i x) + (A (x + v) i l - A x i l) * G i x =
      A (x + v) i l * G i (x + v) - A x i l * G i x := by ring
  simp only [halg]
  simp only [Finset.sum_sub_distrib, sub_mul]
  rw [integral_div, integral_div, integral_sub (hi v (by simp)) hi₀,
    integral_sub (hf v (by simp)) hf₀, h₁, h₂]

/-- The coefficient error in a tangential quotient is bounded uniformly
in the step size. The slope constant is measured on the larger patch. -/
theorem tangential_error_lp {A : E → Fin (d + 1) → Fin (d + 1) → ℝ}
    {K : Set E} {L : ℝ≥0} (hA : LipschitzOnWith L A K) (hc : Continuous A)
    (k : Fin d) (h : ℝ) (l : Fin (d + 1)) {U : Set E} (hu : MeasurableSet U)
    (hin : U ⊆ K) (hs : ∀ x ∈ U, x + hshift k.succ h ∈ K)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {G : Fin (d + 1) → E → ℝ}
    (hg : ∀ i, AEStronglyMeasurable (G i) (volume.restrict U)) :
    eLpNorm (fun x => ∑ i, (A (x + hshift k.succ h) i l - A x i l) / h * G i x)
      p (volume.restrict U) ≤ L * ∑ i, eLpNorm (G i) p (volume.restrict U) := by
  let v := hshift k.succ h
  let B := fun i x => (A (x + v) i l - A x i l) / h
  have hb (i) (x) (hx : x ∈ U) : ‖B i x‖ ≤ (L : ℝ) := by
    by_cases hz : h = 0
    · simp [B, hz]
    have ht := hA.dist_le_mul _ (hs x hx) _ (hin hx)
    rw [dist_eq_norm, dist_self_add_left] at ht
    have hv : ‖hshift k.succ h‖ = ‖h‖ := by simp [hshift, norm_smul]
    rw [hv] at ht
    unfold B
    rw [norm_div]
    let D := A (x + v) - A x
    exact (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr
      (((norm_le_pi_norm (D i) l).trans (norm_le_pi_norm D i)).trans ht)
  have he : (fun x => ∑ i, B i x * G i x) = ∑ i, fun x => B i x * G i x := by
    ext x; simp
  change eLpNorm (fun x => ∑ i, B i x * G i x) _ _ ≤ _
  rw [he, Finset.mul_sum]
  refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun i _ => ?_)
  have hm : Continuous (B i) := by unfold B; fun_prop
  rw [← ENNReal.ofReal_coe_nnreal]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm.aestronglyMeasurable.mul (hg i)) ?_ p
  filter_upwards [ae_restrict_mem hu] with x hx
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hb i x hx) (norm_nonneg _)

local notation "Mat" => Fin (d + 1) → Fin (d + 1) → ℝ

/-- Contraction of the principal coefficients with the Hessian field. -/
def principalPart (A H : E → Mat) (x : E) : ℝ :=
  ∑ i, ∑ j, A x i j * H x i j

/-- Coefficient freezing costs at most the number of matrix entries times
the coefficient oscillation in the maximum entry norm. -/
theorem principal_error_lp {A H : E → Mat} {a : Mat} {μ : Measure E}
    {p : ℝ≥0∞} {ε : ℝ} (hA : ∀ᵐ x ∂μ, ∀ i j, |a i j - A x i j| ≤ ε)
    (hm : AEStronglyMeasurable (principalPart (fun _ => a) H - principalPart A H) μ) :
    eLpNorm (principalPart (fun _ => a) H - principalPart A H) p μ ≤
      ENNReal.ofReal (((d + 1 : ℕ) : ℝ) ^ 2 * ε) * eLpNorm H p μ := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm ?_ p
  filter_upwards [hA] with x hx
  simp only [Pi.sub_apply, principalPart, ← Finset.sum_sub_distrib, ← sub_mul]
  calc
    _ ≤ ∑ i, ∑ j, ε * ‖H x‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      rw [norm_mul, Real.norm_eq_abs (a i j - A x i j)]
      exact mul_le_mul (hx i j)
        ((norm_le_pi_norm (H x i) j).trans (norm_le_pi_norm (H x) i))
        (norm_nonneg _) ((abs_nonneg _).trans (hx i j))
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Local a priori estimate on a patch of small coefficient oscillation.
The constant coefficient estimate is required on the same Hessian field.
Finiteness of the starting norm is needed for absorption. -/
theorem absorb_principal_error {A H : E → Mat} {a : Mat} {μ : Measure E}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {ε C : ℝ} (he : 0 ≤ ε) (hc : 0 ≤ C)
    (hsmall : C * (((d + 1 : ℕ) : ℝ) ^ 2 * ε) ≤ 1 / 2)
    (hA : ∀ᵐ x ∂μ, ∀ i j, |a i j - A x i j| ≤ ε)
    (hh : MemLp H p μ) (hf : MemLp (principalPart A H) p μ)
    (hm : AEStronglyMeasurable (principalPart (fun _ => a) H) μ)
    (hflat : (eLpNorm H p μ).toReal ≤ C * (eLpNorm (principalPart (fun _ => a) H) p μ).toReal) :
    (eLpNorm H p μ).toReal ≤ 2 * C * (eLpNorm (principalPart A H) p μ).toReal := by
  let F := principalPart (fun _ => a) H
  let G := principalPart A H
  let K := ((d + 1 : ℕ) : ℝ) ^ 2 * ε
  have hk : 0 ≤ K := by unfold K; positivity
  have hbound : eLpNorm F p μ ≤ ENNReal.ofReal K * eLpNorm H p μ + eLpNorm G p μ := by
    calc
      _ = eLpNorm ((F - G) + G) p μ := by rw [sub_add_cancel]
      _ ≤ _ := (eLpNorm_add_le hp).trans (add_le_add_left
        (principal_error_lp hA (hm.sub hf.aestronglyMeasurable)) _)
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hh.ne, hf.ne⟩) hbound
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hh.ne) hf.ne,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hk] at hreal
  change C * K ≤ 1 / 2 at hsmall
  change (eLpNorm H p μ).toReal ≤ C * (eLpNorm F p μ).toReal at hflat
  change _ ≤ 2 * C * (eLpNorm G p μ).toReal
  linarith [mul_le_mul_of_nonneg_left hreal hc,
    mul_le_mul_of_nonneg_right hsmall (ENNReal.toReal_nonneg (a := eLpNorm H p μ))]

open EllipticPdes.Extension in
/-- Choose the patch radius uniformly in the centre, exponent and field.
The measure can be restricted further to the part above the flat boundary. -/
theorem chart_principal_bound (c : CkChart (d + 1) 3) {K : Set E} (hk : IsCompact K)
    {C : ℝ} (hc : 0 < C) :
    let A := shearMatrix c.dir c.graph
    ∃ r > 0, ∀ x ∈ K, ∀ (μ : Measure E), (∀ᵐ y ∂μ, y ∈ K ∩ ball x r) →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ H : E → Mat, MemLp H p μ →
      MemLp (principalPart A H) p μ →
      AEStronglyMeasurable (principalPart (fun _ => A x) H) μ →
      (eLpNorm H p μ).toReal ≤ C * (eLpNorm (principalPart (fun _ => A x) H) p μ).toReal →
      (eLpNorm H p μ).toReal ≤ 2 * C * (eLpNorm (principalPart A H) p μ).toReal := by
  intro A
  let N := ((d + 1 : ℕ) : ℝ) ^ 2
  have hn : 0 < N := by unfold N; positivity
  let ε := (1 / 2 : ℝ) / (C * N)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨r, hr, h⟩ := shearMatrix_freeze c hk he
  refine ⟨r, hr, fun x hx μ hμ p hp H hh hf hm hflat => ?_⟩
  refine absorb_principal_error hp he.le hc.le ?_ ?_ hh hf hm hflat
  · rw [← mul_assoc]
    exact (mul_div_cancel₀ _ (mul_pos hc hn).ne').le
  · filter_upwards [hμ] with y hy i j
    rw [abs_sub_comm]
    exact (h x hx y hy i j).le

end EllipticPdes.Regularity
