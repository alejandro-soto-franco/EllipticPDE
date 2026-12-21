/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Embedding.DirectMethod
public import EllipticPdes.Spectrum.BallDimension
public import EllipticPdes.Analysis.DirectMethodForm
public import EllipticPdes.Poincare.BoundedDomain
public import EllipticPdes.Sobolev.H01Lattice
public import EllipticPdes.Existence.StrongMaximumCorollaries

/-!
# Semilinear Dirichlet problem below the critical exponent

Minimising the Dirichlet energy `∫ |∇u|²` over the functions of unit `L^q(Ω)` norm on the unit
ball, for `2 ≤ q < 2⋆`, produces a weak solution of

`-Δu = λ|u|^{q-2}u`,   `λ = ∫ |∇u|² > 0`,

the nonlinear eigenvalue problem of Evans §8.4.1.
`EllipticPdes.Analysis.exists_bilin_minimiser` supplies the minimiser and
`EllipticPdes.Analysis.euler_lagrange_of_bilin_min` supplies the equation. The Rellich compact
embedding `EllipticPdes.Embedding.rellichEmbL_isCompact_of_lt` is the only analytic input beyond
coercivity.

`EllipticPdes.Embedding.exists_weakSolution_semilinear_of_lt` runs the same two steps at the
graph norm of `H₀¹(Ω)`, and reaches `-Δu + u = λ|u|^{q-2}u`. Since Poincaré makes the two quadratics
equivalent, both minimisation problems have solutions. Their minimisers differ and so do the
equations. The Dirichlet-energy problem is the one stated here.

## Main declarations

* `EllipticPdes.Embedding.exists_dirichlet_minimiser_of_lt`: the Dirichlet energy attains its
  minimum on the unit `L^q` sphere.
* `EllipticPdes.Embedding.exists_weakSolution_dirichlet_of_lt`: the minimiser solves
  `-Δu = λ|u|^{q-2}u`.
* `EllipticPdes.Embedding.exists_weakSolution_dirichlet_of_lt'`: the same identity written out
  over the gradient coordinates.

## References

L. C. Evans, *Partial Differential
Equations* (2nd ed.), §8.4.1 (p. 488).
-/

@[expose] public section

open MeasureTheory Metric Filter Topology Bornology
open scoped NNReal ENNReal RealInnerProductSpace

noncomputable section

namespace EllipticPdes.Embedding

open EllipticPdes.Sobolev EllipticPdes.Analysis EllipticPdes.Poincare

variable {d : ℕ} {p' q : ℝ≥0}

section

variable [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The unit ball of `ℝ^d`, where the argument runs. -/
local notation "B1" => ball (0 : EuclideanSpace ℝ (Fin d)) 1

/-- **Direct method at the Dirichlet energy.** Below the critical exponent the Dirichlet
energy attains its minimum on the functions of unit `L^q` norm. -/
theorem exists_dirichlet_minimiser_of_lt
    (hΩb : IsBounded (ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    (hd : 2 < d) (hq : ((2 : ℝ≥0) : ℝ)⁻¹ - (d : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) (hq0 : q ≠ 0)
    (hp' : (p' : ℝ)⁻¹ = ((2 : ℝ≥0) : ℝ)⁻¹ - (d : ℝ)⁻¹) (hp'0 : p' ≠ 0) (hqlt : q < p') :
    ∃ U : H01 B1, ‖rellichEmbL measurableSet_ball hΩb hd hq U‖ = 1 ∧
      ∀ V : H01 B1, ‖rellichEmbL measurableSet_ball hΩb hd hq V‖ = 1 →
        laplaceBilin B1 U U ≤ laplaceBilin B1 V V := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  exact exists_bilin_minimiser (laplaceBilin_coercive_of_bounded hΩb) (laplaceBilin_symm _)
    (rellichEmbL measurableSet_ball hΩb hd hq)
    (rellichEmbL_isCompact_of_lt measurableSet_ball hΩb hd hq hq0 hp' hp'0 hqlt)
    (exists_norm_rellichEmbL_eq_one hΩb hd hq0 hq)

/-- **Semilinear Dirichlet problem.** The minimiser of the Dirichlet energy on the unit
`L^q` sphere is a weak solution of `-Δu = λ|u|^{q-2}u`, where `λ = ∫ |∇u|²` is the minimum itself
and is positive. -/
theorem exists_weakSolution_dirichlet_of_lt
    (hΩb : IsBounded (ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    (hd : 2 < d) (hq : ((2 : ℝ≥0) : ℝ)⁻¹ - (d : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) (hq0 : q ≠ 0)
    (hp' : (p' : ℝ)⁻¹ = ((2 : ℝ≥0) : ℝ)⁻¹ - (d : ℝ)⁻¹) (hp'0 : p' ≠ 0) (hqlt : q < p')
    (hq2 : (2 : ℝ≥0) ≤ q) :
    ∃ U : H01 B1, ‖rellichEmbL measurableSet_ball hΩb hd hq U‖ = 1 ∧
      0 < laplaceBilin B1 U U ∧
      ∀ V : H01 B1, laplaceBilin B1 U V
        = laplaceBilin B1 U U
            * ∫ x, |(rellichEmbL measurableSet_ball hΩb hd hq U) x| ^ ((q : ℝ) - 2)
                * (rellichEmbL measurableSet_ball hΩb hd hq U) x
                * (rellichEmbL measurableSet_ball hΩb hd hq V) x ∂(volume.restrict B1) := by
  obtain ⟨U, hU, hmin⟩ :=
    exists_dirichlet_minimiser_of_lt hΩb hd hq hq0 hp' hp'0 hqlt
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hco : IsCoercive (laplaceBilin (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
    laplaceBilin_coercive_of_bounded hΩb
  have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hp1 : 1 < ((q : ℝ≥0∞)).toReal := by
    rw [ENNReal.coe_toReal]
    linarith
  -- The minimum is positive: a vector on the constraint set is nonzero.
  have hUne : U ≠ 0 := by
    intro h0
    rw [h0] at hU
    simp at hU
  have hpos : 0 < laplaceBilin (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) U U := by
    obtain ⟨C, hC, hcoer⟩ := id hco
    have hUpos : 0 < ‖U‖ := norm_pos_iff.mpr hUne
    nlinarith [hcoer U, mul_pos (mul_pos hC hUpos) hUpos]
  refine ⟨U, hU, hpos, fun V => ?_⟩
  have h := euler_lagrange_of_bilin_min (p := (q : ℝ≥0∞)) (by simpa using hq0) ENNReal.coe_ne_top
    hp1 (rellichEmbL measurableSet_ball hΩb hd hq) _ (laplaceBilin_symm _)
    (bilin_self_nonneg hco) hU hmin V
  simpa using h

/-- **Semilinear Dirichlet problem written over the gradient coordinates.** The identity of
`exists_weakSolution_dirichlet_of_lt` with both sides unfolded: `∫ ∇u · ∇v = λ ∫ |u|^{q-2}uv` for
every `v ∈ H₀¹`, where `λ = ∫ |∇u|²`. -/
theorem exists_weakSolution_dirichlet_of_lt'
    (hΩb : IsBounded (ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    (hd : 2 < d) (hq : ((2 : ℝ≥0) : ℝ)⁻¹ - (d : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) (hq0 : q ≠ 0)
    (hp' : (p' : ℝ)⁻¹ = ((2 : ℝ≥0) : ℝ)⁻¹ - (d : ℝ)⁻¹) (hp'0 : p' ≠ 0) (hqlt : q < p')
    (hq2 : (2 : ℝ≥0) ≤ q) :
    ∃ (U : H01 B1) (lam : ℝ), ‖rellichEmbL measurableSet_ball hΩb hd hq U‖ = 1 ∧ 0 < lam ∧
      lam = ∑ i : Fin d, ‖(U : H1amb B1) i.succ‖ ^ 2 ∧
      ∀ V : H01 B1, ∑ i : Fin d, ⟪(U : H1amb B1) i.succ, (V : H1amb B1) i.succ⟫
        = lam * ∫ x, |(rellichEmbL measurableSet_ball hΩb hd hq U) x| ^ ((q : ℝ) - 2)
            * (rellichEmbL measurableSet_ball hΩb hd hq U) x
            * (rellichEmbL measurableSet_ball hΩb hd hq V) x ∂(volume.restrict B1) := by
  obtain ⟨U, hU, hpos, heq⟩ :=
    exists_weakSolution_dirichlet_of_lt hΩb hd hq hq0 hp' hp'0 hqlt hq2
  refine ⟨U, laplaceBilin B1 U U, hU, hpos, laplaceBilin_self _ U, fun V => ?_⟩
  rw [← laplaceBilin_apply]
  exact heq V

/-- **Dirichlet minimiser on a bounded measurable domain.** The direct method for the
Dirichlet energy needs compactness of `H₀¹(Ω) ↪ L^q(Ω)`, which holds below the Sobolev
conjugate without a boundary regularity assumption. The nonempty unit-sphere hypothesis is
explicit so the theorem also applies to measurable sets whose `H₀¹` space may be trivial.

Source: James Guo, *Partial Differential Equations I*, Part 4, §IX.1, direct-method argument.
The notes use this step after dropping their `C³` boundary assumption. -/
theorem exists_dirichlet_minimiser_of_lt_on
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : IsBounded Ω)
    (hd : 2 < d) (hq : ((2 : ℝ≥0) : ℝ)⁻¹ - (d : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) (hq0 : q ≠ 0)
    (hp' : (p' : ℝ)⁻¹ = ((2 : ℝ≥0) : ℝ)⁻¹ - (d : ℝ)⁻¹) (hp'0 : p' ≠ 0)
    (hqlt : q < p') (hne : ∃ V : H01 Ω,
      ‖rellichEmbL hΩm hΩb hd hq V‖ = 1) :
    ∃ U : H01 Ω, ‖rellichEmbL hΩm hΩb hd hq U‖ = 1 ∧
      ∀ V : H01 Ω, ‖rellichEmbL hΩm hΩb hd hq V‖ = 1 →
        laplaceBilin Ω U U ≤ laplaceBilin Ω V V := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hco : IsCoercive (laplaceBilin Ω) := laplaceBilin_coercive_of_bounded hΩb
  have hT : IsCompactOperator (rellichEmbL hΩm hΩb (by omega) hq) :=
    rellichEmbL_isCompact_of_lt (Ω := Ω) (q := q) (p' := p')
      hΩm hΩb (by omega) hq hq0 hp' hp'0 hqlt
  exact exists_bilin_minimiser hco (laplaceBilin_symm Ω)
    (rellichEmbL hΩm hΩb (by omega) hq) hT hne

/-- A Dirichlet energy minimiser can be chosen nonnegative on an open domain. -/
theorem exists_nonneg_dirichlet_minimiser_of_lt_on
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (ho : IsOpen Ω) (hb : IsBounded Ω) (hd : 2 < d)
    (hq : ((2 : ℝ≥0) : ℝ)⁻¹ - (d : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) (hq0 : q ≠ 0)
    (hp' : (p' : ℝ)⁻¹ = ((2 : ℝ≥0) : ℝ)⁻¹ - (d : ℝ)⁻¹) (hp'0 : p' ≠ 0)
    (hqlt : q < p') (hne : ∃ V : H01 Ω,
      ‖rellichEmbL ho.measurableSet hb hd hq V‖ = 1) :
    ∃ U : H01 Ω, ‖rellichEmbL ho.measurableSet hb hd hq U‖ = 1 ∧
      (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ rellichEmbL ho.measurableSet hb hd hq U x) ∧
      ∀ V : H01 Ω, ‖rellichEmbL ho.measurableSet hb hd hq V‖ = 1 →
        laplaceBilin Ω U U ≤ laplaceBilin Ω V V := by
  obtain ⟨U, hu, hmin⟩ :=
    exists_dirichlet_minimiser_of_lt_on ho.measurableSet hb hd hq hq0 hp' hp'0 hqlt hne
  obtain ⟨W, hw, haf, hag⟩ := exists_mem_H01_abs ho U.2
  let V : H01 Ω := ⟨W, hw⟩
  have hae : ⇑(rellichEmbL ho.measurableSet hb hd hq V) =ᵐ[volume.restrict Ω]
      fun x => |rellichEmbL ho.measurableSet hb hd hq U x| := by
    have hrep (Z : H01 Ω) : ⇑(rellichEmbL ho.measurableSet hb hd hq Z)
        =ᵐ[volume.restrict Ω] ⇑((Z : H1amb Ω) 0) :=
      coeFn_sobolevEmbL _ Z
    filter_upwards [hrep V, hrep U, haf] with x hV hU hW
    exact hV.trans (hW.trans (congrArg abs hU.symm))
  have hv : ‖rellichEmbL ho.measurableSet hb hd hq V‖ = 1 := by
    rw [← hu]
    apply le_antisymm <;> apply Lp.norm_le_norm_of_ae_le <;>
      filter_upwards [hae] with x hx <;> simp [hx, Real.norm_eq_abs]
  refine ⟨V, hv, ?_, fun Z hz => le_trans ?_ (hmin Z hz)⟩
  · filter_upwards [hae] with x hx
    rw [hx]
    exact abs_nonneg _
  · rw [laplaceBilin_self, laplaceBilin_self]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hag i) 2

private theorem equation_of_min
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : IsBounded Ω)
    (hd : 2 < d) (hq : ((2 : ℝ≥0) : ℝ)⁻¹ - (d : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) (hq0 : q ≠ 0)
    (hq2 : (2 : ℝ≥0) ≤ q) (U : H01 Ω) (hU : ‖rellichEmbL hΩm hΩb hd hq U‖ = 1)
    (hmin : ∀ V : H01 Ω, ‖rellichEmbL hΩm hΩb hd hq V‖ = 1 →
      laplaceBilin Ω U U ≤ laplaceBilin Ω V V) :
      0 < laplaceBilin Ω U U ∧
      ∀ V : H01 Ω, laplaceBilin Ω U V = laplaceBilin Ω U U *
        ∫ x, |(rellichEmbL hΩm hΩb hd hq U) x| ^ ((q : ℝ) - 2)
          * (rellichEmbL hΩm hΩb hd hq U) x * (rellichEmbL hΩm hΩb hd hq V) x
            ∂(volume.restrict Ω) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hco : IsCoercive (laplaceBilin Ω) := laplaceBilin_coercive_of_bounded hΩb
  have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hp1 : 1 < ((q : ℝ≥0∞)).toReal := by
    rw [ENNReal.coe_toReal]
    linarith
  have hUne : U ≠ 0 := by
    intro h0
    rw [h0] at hU
    simp at hU
  have hpos : 0 < laplaceBilin Ω U U := by
    obtain ⟨C, hC, hcoer⟩ := id hco
    have hUpos : 0 < ‖U‖ := norm_pos_iff.mpr hUne
    nlinarith [hcoer U, mul_pos (mul_pos hC hUpos) hUpos]
  refine ⟨hpos, fun V => ?_⟩
  have h := euler_lagrange_of_bilin_min (p := (q : ℝ≥0∞))
    (by simpa using hq0) ENNReal.coe_ne_top hp1 (rellichEmbL hΩm hΩb hd hq)
    (laplaceBilin Ω) (laplaceBilin_symm Ω) (bilin_self_nonneg hco) hU hmin V
  simpa using h

/-- **Semilinear weak solution on a bounded measurable domain.** Below the critical exponent,
the Dirichlet energy has a constrained minimiser and its Euler–Lagrange equation is

`∫_Ω ∇u · ∇v = λ ∫_Ω |u|^{q-2} u v`, where `λ` is the minimum energy.

The notes state the result for bounded open domains and later rescale a nonnegative minimiser to
make its coefficient equal to one. This theorem records the variational equation before that
rescaling. It requires only measurability and boundedness of `Ω`, together with a nonempty
constraint set. Source: James Guo, *Partial Differential Equations I*, Part 4, §IX.1. -/
theorem exists_weakSolution_dirichlet_of_lt_on
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : IsBounded Ω)
    (hd : 2 < d) (hq : ((2 : ℝ≥0) : ℝ)⁻¹ - (d : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) (hq0 : q ≠ 0)
    (hp' : (p' : ℝ)⁻¹ = ((2 : ℝ≥0) : ℝ)⁻¹ - (d : ℝ)⁻¹) (hp'0 : p' ≠ 0)
    (hqlt : q < p') (hq2 : (2 : ℝ≥0) ≤ q)
    (hne : ∃ V : H01 Ω, ‖rellichEmbL hΩm hΩb hd hq V‖ = 1) :
    ∃ U : H01 Ω, ‖rellichEmbL hΩm hΩb hd hq U‖ = 1 ∧
      0 < laplaceBilin Ω U U ∧
      ∀ V : H01 Ω, laplaceBilin Ω U V = laplaceBilin Ω U U *
        ∫ x, |(rellichEmbL hΩm hΩb hd hq U) x| ^ ((q : ℝ) - 2)
          * (rellichEmbL hΩm hΩb hd hq U) x * (rellichEmbL hΩm hΩb hd hq V) x
            ∂(volume.restrict Ω) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨U, hU, hmin⟩ := exists_dirichlet_minimiser_of_lt_on
    hΩm hΩb hd hq hq0 hp' hp'0 hqlt hne
  exact ⟨U, hU, equation_of_min hΩm hΩb hd hq hq0 hq2 U hU hmin⟩

/-- A positive multiplier is absorbed by scaling the solution when the exponent exceeds two. -/
theorem normalize_dirichlet_multiplier
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : IsBounded Ω) (hd : 2 < d)
    (hq : ((2 : ℝ≥0) : ℝ)⁻¹ - (d : ℝ)⁻¹ ≤ (q : ℝ)⁻¹)
    (hq2 : (2 : ℝ) < q) (u : H01 Ω) {lam : ℝ} (hlam : 0 < lam)
    (heq : ∀ v : H01 Ω, laplaceBilin Ω u v = lam *
      ∫ x in Ω, |rellichEmbL hΩm hΩb hd hq u x| ^ ((q : ℝ) - 2) *
        rellichEmbL hΩm hΩb hd hq u x * rellichEmbL hΩm hΩb hd hq v x) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : H01 Ω, laplaceBilin Ω (c • u) v =
      ∫ x in Ω, |rellichEmbL hΩm hΩb hd hq (c • u) x| ^ ((q : ℝ) - 2) *
        rellichEmbL hΩm hΩb hd hq (c • u) x * rellichEmbL hΩm hΩb hd hq v x := by
  let c := lam ^ (((q : ℝ) - 2)⁻¹)
  have hc : 0 < c := Real.rpow_pos_of_pos hlam _
  have hpow : c ^ ((q : ℝ) - 2) = lam := by
    dsimp [c]
    rw [← Real.rpow_mul hlam.le, inv_mul_cancel₀ (sub_ne_zero.mpr hq2.ne'), Real.rpow_one]
  refine ⟨c, hc, fun v => ?_⟩
  rw [map_smul, smul_apply, smul_eq_mul, heq,
    map_smul, ← mul_assoc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c (rellichEmbL hΩm hΩb hd hq u)] with x hx
  rw [hx]
  change c * lam * (_ * _ * _) = |c * _| ^ ((q : ℝ) - 2) * (c * _) * _
  rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _), hpow]
  ring

/-- Normalise a smooth bump supported inside the open set. -/
theorem exists_unit_of_open {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (ho : IsOpen Ω) (hne : Ω.Nonempty) (hb : IsBounded Ω) (hd : 2 < d)
    (hq : ((2 : ℝ≥0) : ℝ)⁻¹ - (d : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) :
    ∃ v : H01 Ω, ‖rellichEmbL ho.measurableSet hb hd hq v‖ = 1 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let h := isTestFn_ballBump x hr hs
  let v : H01 Ω := ⟨h.testGraph, (Submodule.le_topologicalClosure _)
    (Submodule.subset_span ⟨_, h, rfl⟩)⟩
  let T := rellichEmbL ho.measurableSet hb hd hq
  have hv : ⇑(T v) =ᵐ[volume.restrict Ω] ⇑(ballBump x hr) := by
    have he : ⇑(T v) =ᵐ[volume.restrict Ω] ⇑(h.testGraph 0) := coeFn_sobolevEmbL _ v
    rw [IsTestFn.testGraph_zero] at he
    exact he.trans h.mem_lp.coeFn_toLp
  have hp : 0 < ‖T v‖ := by
    apply norm_pos_iff.mpr
    intro hz
    rw [hz] at hv
    have hv0 := hv.symm.trans (Lp.coeFn_zero ℝ _ _)
    have he : ⇑(ballBump x hr) =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin d) → ℝ) := by
      filter_upwards [(ae_restrict_iff' ho.measurableSet).mp hv0] with y hy
      by_cases hy' : y ∈ Ω
      · exact hy hy'
      · exact Function.notMem_support.mp fun hmem =>
          hy' (hs (ball_subset_closedBall ((support_ballBump x hr) ▸ hmem)))
    have heq := ((ballBump x hr).continuous.ae_eq_iff_eq volume continuous_const).mp he
    have hc := ballBump_centre x hr
    rw [heq] at hc
    exact zero_ne_one hc
  refine ⟨‖T v‖⁻¹ • v, ?_⟩
  change ‖T _‖ = 1
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

/-- A nonzero nonnegative weak solution with unit coefficient, for p = q - 1. -/
theorem exists_nonneg_power_solution
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (ho : IsOpen Ω) (hΩb : IsBounded Ω)
    (hd : 2 < d) (hq : ((2 : ℝ≥0) : ℝ)⁻¹ - (d : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) (hq0 : q ≠ 0)
    (hp' : (p' : ℝ)⁻¹ = ((2 : ℝ≥0) : ℝ)⁻¹ - (d : ℝ)⁻¹) (hp'0 : p' ≠ 0)
    (hqlt : q < p') (hq2 : (2 : ℝ) < (q : ℝ))
    (hne : Ω.Nonempty) :
    let T := rellichEmbL ho.measurableSet hΩb hd hq
    ∃ u : H01 Ω, 0 < ‖T u‖ ∧ (∀ᵐ x ∂volume.restrict Ω, 0 ≤ T u x) ∧
      ∀ v : H01 Ω, laplaceBilin Ω u v =
        ∫ x in Ω, (T u x) ^ ((q : ℝ) - 1) * T v x := by
  let T := rellichEmbL ho.measurableSet hΩb hd hq
  obtain ⟨u, hu, hn, hm⟩ :=
    exists_nonneg_dirichlet_minimiser_of_lt_on ho hΩb hd hq hq0 hp' hp'0 hqlt
      (exists_unit_of_open ho hne hΩb hd hq)
  obtain ⟨hp, he⟩ := equation_of_min ho.measurableSet hΩb hd hq hq0
    (by exact_mod_cast hq2.le) u hu hm
  obtain ⟨c, hc, heq⟩ := normalize_dirichlet_multiplier ho.measurableSet hΩb hd hq hq2 u hp he
  have hnn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ T (c • u) x := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (T u), hn] with x hx hy
    rw [hx]
    exact mul_nonneg hc.le hy
  refine ⟨c • u, ?_, hnn, fun v => ?_⟩
  · change 0 < ‖T (c • u)‖
    change ‖T u‖ = 1 at hu
    rw [map_smul, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hc]
    exact hc
  · refine (heq v).trans (integral_congr_ae ?_)
    filter_upwards [hnn] with x hx
    change |T (c • u) x| ^ ((q : ℝ) - 2) * T (c • u) x * T v x =
      T (c • u) x ^ ((q : ℝ) - 1) * T v x
    rw [abs_of_nonneg hx, show (q : ℝ) - 1 = (q : ℝ) - 2 + 1 by ring,
      Real.rpow_add_of_nonneg hx (by linarith) (by norm_num), Real.rpow_one]

/-- A nontrivial nonnegative classical power solution is positive on a connected open set. -/
theorem power_solution_pos {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 0 < d) (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hn : ∀ x ∈ Ω, 0 ≤ u x) (hne : ∃ y ∈ Ω, u y ≠ 0)
    (he : ∀ x ∈ Ω, -(∑ i, partialD i (partialD i u) x) = u x ^ p) :
    ∀ x ∈ Ω, 0 < u x := by
  intro x hx
  by_contra! h
  have hz := le_antisymm h (hn x hx)
  let a := fun (_ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) => if i = j then (1 : ℝ) else 0
  have hs : ∀ y ∈ Ω, Classical.nondivOp a 0 0 (-u) y ≤ 0 := by
    intro y hy
    have hpow := Real.rpow_nonneg (hn y hy) p
    rw [← he y hy] at hpow
    have hneg (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
        partialD i (-f) = -partialD i f := by
      funext z
      simp only [partialD, Pi.neg_def, fderiv_fun_neg, _root_.neg_apply]
    simpa [Classical.nondivOp, a, hneg, Finset.sum_neg_distrib] using hpow
  have hall := Classical.strong_maximum_principle_of_zero hd ho hc
    (a := a) (b := 0) (c := 0) (A := 1) (B := 0) (C := 0) one_pos
    (by intros; simp [a, eq_comm]) (by intros; simp [a, sq])
    (by intros; unfold a; split <;> simp) (by simp) (by simp) hu.neg hs hx
    (fun y hy => by simpa [hz] using hn y hy) (by simp [hz])
  obtain ⟨y, hy, hny⟩ := hne
  exact hny (by simpa [hz] using hall y hy)

end

end EllipticPdes.Embedding
