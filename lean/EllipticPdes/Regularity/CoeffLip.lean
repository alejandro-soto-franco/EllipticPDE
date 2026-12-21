/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.CoeffC1

/-!
# `W^{1,∞}` principal coefficients

Evans, *Partial Differential Equations* (2nd ed.), §6.3.1, Theorem 1 asks `aᵢⱼ ∈ C¹` for the
interior `H²` estimate, where Gilbarg and Trudinger Theorem 8.8 asks `aᵢⱼ` uniformly Lipschitz, the
class `W^{1,∞}`. Since a `W^{1,∞}` function on `ℝᵈ` is one with a Lipschitz representative, the
hypothesis in its pointwise form is the Lipschitz estimate of `IsLipCoeff` below.

The estimate consumes the hypothesis through `abs_diffQuot_coeff_le` alone. The structure
`IsC1Coeff` supplies that bound by the mean value inequality and a Lipschitz coefficient supplies it
outright. `IsC1Coeff.toIsLipCoeff` is therefore what makes the `C¹` statement the instance:
the interior estimate, higher interior regularity and interior smoothness all run over
`IsLipCoeff` and no step of them asks a principal coefficient to be differentiable.

## Main declarations

* `IsLipCoeff`: the Lipschitz estimate on the principal coefficients.
* `IsLipCoeff.abs_diffQuot_coeff_le`: the coefficient difference-quotient bound.
* `IsC1Coeff.toIsLipCoeff`: the bridge, by the segment mean value inequality.

## Relation to the weak hypothesis

`IsLipCoeff.toIsWkInftyCoeff` (in `CoeffLipWeakGrad`) shows a Lipschitz coefficient to be a
`W^{1,∞}` coefficient, through Rademacher's theorem and integration by parts for Lipschitz
functions. Since the converse, that a `W^{1,∞}` function has a Lipschitz representative, is not in
Mathlib, `interior_smooth` asks `IsLipCoeff` beside its `W^{k,∞}` bundles.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

noncomputable section

namespace EllipticPdes.Regularity

open EllipticPdes.Sobolev

variable {d : ℕ}

/-- A `W^{1,∞}` ellipticity bundle in pointwise form: every entry of the coefficient matrix
satisfies the Lipschitz estimate with one constant `A₁` and no entry is asked to be
differentiable. -/
structure IsLipCoeff (A : EllipticCoeff d) where
  /-- The uniform Lipschitz constant of the entries. -/
  A1 : ℝ
  /-- `A1` is nonnegative. -/
  A1_nonneg : 0 ≤ A1
  /-- Every entry is Lipschitz with constant `A1`. -/
  lip : ∀ i j, ∀ x y : EuclideanSpace ℝ (Fin d), |A.a x i j - A.a y i j| ≤ A1 * ‖x - y‖

/-- The Lipschitz estimate of `IsLipCoeff` as a `LipschitzWith` statement, the form in which
Rademacher's theorem and the bound on the derivative are stated. -/
theorem IsLipCoeff.lipschitzWith {A : EllipticCoeff d} (hA : IsLipCoeff A) (i j : Fin d) :
    LipschitzWith (Real.toNNReal hA.A1) (fun y => A.a y i j) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h := hA.lip i j x y
  rw [Real.dist_eq, Real.coe_toNNReal _ hA.A1_nonneg, ← dist_eq_norm] at *
  exact h

/-- The coefficient difference quotient is uniformly bounded: for the `(i, j)` coefficient
entry, `|Dₖʰ aᵢⱼ(x)| ≤ A₁` for every `x` and every `h ≠ 0`. This inequality is the pointwise
commutator bound used in the master interior estimate to control the coefficient-
difference-quotient term `∑ ∫ (Dₖʰ aᵢⱼ) ∂ᵢu · ∂ⱼ(ζ² Dₖʰ u)` (Evans, *Partial Differential
Equations* (2nd ed.), §6.3.1) and is the whole of what that estimate asks of the
principal coefficients beyond their bounds. -/
theorem IsLipCoeff.abs_diffQuot_coeff_le {A : EllipticCoeff d} (hA : IsLipCoeff A)
    (i j k : Fin d) {h : ℝ} (hh : h ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    |(A.a (x + hshift k h) i j - A.a x i j) / h| ≤ hA.A1 := by
  simpa [Real.coe_toNNReal _ hA.A1_nonneg] using
    abs_diffQuot_le_of_lipschitzWith (hA.lipschitzWith i j) k hh x

/-- **A `C¹` bundle is a `W^{1,∞}` bundle.** The segment mean value inequality turns the
pointwise bound on the first derivatives into the Lipschitz estimate with the same constant. A
result proved under `IsLipCoeff` therefore applies to a `C¹` coefficient and the `W^{1,∞}`
hypothesis is no stronger than Evans's as far as the principal coefficients go. -/
def IsC1Coeff.toIsLipCoeff {A : EllipticCoeff d} (hA : IsC1Coeff A) : IsLipCoeff A where
  A1 := hA.A1
  A1_nonneg := hA.A1_nonneg
  lip i j x y := by
    have hMVT : ‖A.a x i j - A.a y i j‖ ≤ hA.A1 * ‖x - y‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun z => A.a z i j)
        (s := Set.univ) (C := hA.A1)
        (fun z _ => (hA.contDiff i j).differentiable_one z)
        (fun z _ => hA.grad_bdd i j z)
        convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.norm_eq_abs] using hMVT

end EllipticPdes.Regularity
