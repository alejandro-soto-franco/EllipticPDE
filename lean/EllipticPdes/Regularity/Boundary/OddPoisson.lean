/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Extension.EvenReflection
public import EllipticPdes.Sobolev.WeakDerivMulti

/-! # Flat Dirichlet equations by odd reflection

Work in transposition form, so the datum and solution only need to
pair with tests. For localised data we use global integrability.
-/

@[expose] public section
noncomputable section
open MeasureTheory EllipticPdes.Extension EllipticPdes.Sobolev
open scoped ENNReal
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Differentiating a reflected test introduces the coordinate sign. -/
theorem test_reflect_deriv {φ : E → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) φ)
    (j k : Fin d) (s : ℝ) :
    partialD k (fun x => φ x + s * φ (reflectLI j x)) =
      fun x => partialD k φ x + (s * reflectSign j k) * partialD k φ (reflectLI j x) := by
  funext x
  have hd := h.differentiable (by simp)
  have hr := (contDiff_comp_reflect h j).differentiable (by simp)
  rw [mul_assoc, ← partialD_comp_reflect hd j k x]
  rw [partialD, fderiv_fun_add (hd x) ((hr x).const_mul s), fderiv_const_mul (hr x)]
  simp [partialD]

/-- The two reflection signs cancel in each diagonal second derivative. -/
theorem odd_test_second {φ : E → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) φ) (j k : Fin d) :
    partialD k (partialD k (fun x => φ x + -1 * φ (reflectLI j x))) =
      fun x => partialD k (partialD k φ) x + -1 * partialD k (partialD k φ) (reflectLI j x) := by
  rw [test_reflect_deriv h, test_reflect_deriv (contDiff_partialD h k)]
  simp only [mul_assoc, reflectSign_mul_self, mul_one]

/-- The Dirichlet equation with diagonal frozen coefficients passes to
the whole space. The tests on the half-space vanish on the plane but
may have nonzero normal derivative there. -/
theorem odd_poisson (j : Fin d) (a : Fin d → ℝ) {u f : E → ℝ}
    (hu : IntegrableOn u (halfSpace j) volume) (hf : IntegrableOn f (halfSpace j) volume)
    (hw : ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      (∀ x : E, x j = 0 → ψ x = 0) →
      -(∑ k, a k * ∫ x in halfSpace j, u x * partialD k (partialD k ψ) x) =
        ∫ x in halfSpace j, f x * ψ x)
    (φ : E → ℝ) (h : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    -(∑ k, a k * ∫ x, signedExt j (-1) u x * partialD k (partialD k φ) x) =
      ∫ x, signedExt j (-1) f x * φ x := by
  let ψ := fun x => φ x + -1 * φ (reflectLI j x)
  have hs : ContDiff ℝ (⊤ : ℕ∞) ψ := h.add (contDiff_const.mul (contDiff_comp_reflect h j))
  have ht : HasCompactSupport ψ := hc.add (hasCompactSupport_comp_reflect hc j).mul_left
  have hz : ∀ x : E, x j = 0 → ψ x = 0 := by
    intro x hx
    simp [ψ, reflectLI_eq_self_of_interface hx]
  rw [integral_signedExt_mul hf h.continuous hc, ← hw ψ hs ht hz]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_signedExt_mul hu (contDiff_partialD (contDiff_partialD h k) k).continuous
    ((hc.partialD k).partialD k)]
  simp only [ψ, odd_test_second h]

local notation "Mat" => Fin d → Fin d → ℝ

/-- Feed the odd forcing to a whole-space Hessian solver. Values below
the plane are discarded by restricting the output measure. -/
def oddSolver (j : Fin d) (S : (E → ℝ) → E → Mat) (f : E → ℝ) :=
  S (signedExt j (-1) f)

/-- A whole-space bound passes to the half-space for the same exponent. -/
theorem oddSolver_bound (j : Fin d) {S : (E → ℝ) → E → Mat}
    {p C : ℝ≥0∞} (hp : 1 ≤ p)
    (hs : ∀ g, eLpNorm (S g) p volume ≤ C * eLpNorm g p volume) (f : E → ℝ) :
    eLpNorm (oddSolver j S f) p (volume.restrict (halfSpace j)) ≤
      C * 2 * eLpNorm f p (volume.restrict (halfSpace j)) := by
  by_cases hf : AEStronglyMeasurable f (volume.restrict (halfSpace j))
  · rw [mul_assoc]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((hs _).trans (mul_le_mul_right (eLpNorm_signedExt_le hp (by norm_num) hf) _))
  · by_cases hc : C = 0
    · subst C
      simpa [oddSolver] using (eLpNorm_mono_measure _ (Measure.restrict_le_self
        (μ := volume) (s := halfSpace j)) (p := p)).trans (hs (signedExt j (-1) f))
    have he : eLpNorm f p (volume.restrict (halfSpace j)) = ∞ :=
      by_contra fun h => hf (aestronglyMeasurable_of_eLpNorm_ne_top h)
    rw [he, ENNReal.mul_top (mul_ne_zero hc (by norm_num))]
    exact le_top

/-- Transfer the difference bound used in energy iteration. -/
theorem oddSolver_difference (j : Fin d) {S : (E → ℝ) → E → Mat}
    {p C : ℝ≥0∞} (hp : 1 ≤ p)
    (hs : ∀ g k, MemLp g p volume → MemLp k p volume →
      eLpNorm (S g - S k) p volume ≤ C * eLpNorm (g - k) p volume)
    {f g : E → ℝ} (hf : MemLp f p (volume.restrict (halfSpace j)))
    (hg : MemLp g p (volume.restrict (halfSpace j))) :
    eLpNorm (oddSolver j S f - oddSolver j S g) p (volume.restrict (halfSpace j)) ≤
      C * 2 * eLpNorm (f - g) p (volume.restrict (halfSpace j)) := by
  have he (u : E → ℝ) (hu : MemLp u p (volume.restrict (halfSpace j))) :
      MemLp (signedExt j (-1) u) p volume :=
    (eLpNorm_signedExt_le hp (by norm_num) hu.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top (by norm_num) hu)
  have h := hs _ _ (he f hf) (he g hg)
  rw [← map_sub] at h
  rw [mul_assoc]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (h.trans (mul_le_mul_right
      (eLpNorm_signedExt_le hp (by norm_num) (hf.sub hg).aestronglyMeasurable) _))

/-- A whole-space Hessian identity restricts to the weak Hessian of u
inside the positive half-space, including mixed entries. -/
theorem oddSolver_hessian (j : Fin d) (S : (E → ℝ) → E → Mat) (u f : E → ℝ)
    (k l : Fin d)
    (hs : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, S (signedExt j (-1) f) x k l * φ x =
        ∫ x, signedExt j (-1) u x * partialD k (partialD l φ) x)
    {φ : E → ℝ} (h : IsTestFn (halfSpace j) φ) :
    ∫ x in halfSpace j, oddSolver j S f x k l * φ x =
      ∫ x in halfSpace j, u x * partialD k (partialD l φ) x := by
  have ht := (h.partialD l).partialD k
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [show φ x = 0 from image_eq_zero_of_notMem_tsupport (fun hh => hx (h.2.2 hh)),
      mul_zero]), oddSolver, hs φ h.1 h.2.1]
  refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := halfSpace j) (fun x hx => ?_)).symm ?_
  · rw [show partialD k (partialD l φ) x = 0 from
      image_eq_zero_of_notMem_tsupport (fun hh => hx (ht.2.2 hh)), mul_zero]
  · exact setIntegral_congr_fun (measurableSet_halfSpace j) fun x hx => by
      rw [signedExt_of_nonneg (show 0 < x j from hx).le]

end EllipticPdes.Regularity
