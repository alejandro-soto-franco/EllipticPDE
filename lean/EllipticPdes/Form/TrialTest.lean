/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Solvability on distinct trial and test spaces

A lower bound closes the range of the operator on a complete trial space.
Approximation of one datum suffices for that datum. Density gives all data.
The test space need not be complete.
-/

public section

open scoped NNReal

namespace EllipticPdes

variable {𝕜 X Y V : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] {K : ℝ≥0}

/-- An approximable datum has a unique preimage under a bounded below operator. -/
theorem existsUnique_of_mem_closure_range (A : X →L[𝕜] Y)
    (hA : ∀ x, ‖x‖ ≤ K * ‖A x‖) {f : Y} (hf : f ∈ closure (Set.range A)) :
    ∃! x, A x = f := by
  have h := A.antilipschitz_of_bound hA
  rw [(h.isClosed_range A.uniformContinuous).closure_eq] at hf
  obtain ⟨x, rfl⟩ := hf
  exact ⟨x, rfl, fun y hy => h.injective hy⟩

/-- Solve a bilinear equation by approximation in the norm of the test dual. -/
theorem existsUnique_trial_of_denseRange (B : X →L[𝕜] V →L[𝕜] 𝕜)
    (hB : ∀ x, ‖x‖ ≤ K * ‖B x‖) (hd : DenseRange B) (f : V →L[𝕜] 𝕜) :
    ∃! x, ∀ v, B x v = f v := by
  obtain ⟨x, hx, hu⟩ := existsUnique_of_mem_closure_range B hB (hd f)
  exact ⟨x, fun v => by rw [hx], fun y hy => hu y (ContinuousLinearMap.ext hy)⟩

omit [CompleteSpace X] in
/-- Transport a weak equation to reference spaces. The form and datum must
both be pulled back. Surjectivity of the test map supplies the reverse implication. -/
theorem trial_pullback_iff {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (B : Y →L[𝕜] W →L[𝕜] 𝕜) (f : W →L[𝕜] 𝕜)
    (e : X ≃L[𝕜] Y) (t : V ≃L[𝕜] W) (x : X) :
    (∀ v, B (e x) (t v) = f (t v)) ↔ ∀ w, B (e x) w = f w :=
  ⟨fun h w => by
      obtain ⟨v, rfl⟩ := t.surjective w
      exact h v,
    fun h v => h (t v)⟩

omit [CompleteSpace X] in
/-- Compare two solutions after transport to common spaces. Only the first
operator needs a stability bound. The second solution weights the change in operator. -/
theorem norm_sub_le_of_operator_change (A B : X →L[𝕜] Y)
    (hA : ∀ x, ‖x‖ ≤ K * ‖A x‖) {x y : X} {f g : Y}
    (hx : A x = f) (hy : B y = g) :
    ‖x - y‖ ≤ K * (‖f - g‖ + ‖B - A‖ * ‖y‖) := by
  apply (hA (x - y)).trans
  apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
  have h : A (x - y) = f - g + (B - A) y := by
    rw [map_sub, hx, sub_apply, hy, sub_add_sub_cancel]
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((B - A).le_opNorm y))

end EllipticPdes
