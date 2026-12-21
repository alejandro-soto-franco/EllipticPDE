/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Sobolev.WeakDeriv

/-!
# Testing weak derivatives on a product

The two families of directions stay in the ambient product. No assumption on
the shape of the open set or factorisation of its measure is required.
-/

public section

open MeasureTheory TopologicalSpace

namespace EllipticPdes

/-- Test a proposed weak derivative on the two factors separately.
Linearity of each `G x` determines its value in every mixed direction. -/
theorem hasWeakFDerivOn_prod_iff
    {E D F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace (E × D)] [OpensMeasurableSpace (E × D)]
    {Ω : Opens (E × D)} {μ : Measure (E × D)} {u : E × D → F}
    {G : E × D → E × D →L[ℝ] F} :
    HasWeakFDerivOn Ω u G μ ↔
      (∀ v : E, HasWeakLineDerivOn Ω (v, 0) u (fun x => G x (v, 0)) μ) ∧
      (∀ w : D, HasWeakLineDerivOn Ω (0, w) u (fun x => G x (0, w)) μ) := by
  refine ⟨fun h => ⟨fun v => h (v, 0), fun w => h (0, w)⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ ⟨v, w⟩
  have hvw : (v, (0 : D)) + ((0 : E), w) = (v, w) := by simp
  have h := (h₁ v).add_dir (h₂ w)
  rw [hvw] at h
  convert h using 1
  funext x
  exact congrArg (G x) hvw.symm |>.trans (map_add (G x) _ _)

end EllipticPdes
