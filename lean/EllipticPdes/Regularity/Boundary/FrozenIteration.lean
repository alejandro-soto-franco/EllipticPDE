/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.TangentialEquation

/-! # Increasing the integrability of a fixed point

Use the energy space to identify the limit. Only the iterates need the
stronger estimate, which passes to the limit by convergence in measure.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace EllipticPdes.Regularity

/-- An iteration contracting towards H in L² preserves a closed Lᵖ ball
if the forcing and perturbation together fit inside its radius. -/
theorem fixedPoint_memLp {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ : Measure X} {H : X → V} (hH : MemLp H 2 μ)
    (T : (X → V) → X → V) {p q B K R : ℝ≥0∞}
    (hq : q < 1) (hr : R ≠ ∞) (hstable : B + K * R ≤ R)
    (henergy : ∀ U, MemLp U 2 μ → MemLp (T U) 2 μ ∧
      eLpNorm (T U - H) 2 μ ≤ q * eLpNorm (U - H) 2 μ)
    (hstrong : ∀ U, MemLp U 2 μ → MemLp U p μ →
      eLpNorm (T U) p μ ≤ B + K * eLpNorm U p μ) :
    MemLp H p μ ∧ eLpNorm H p μ ≤ R := by
  let u : ℕ → X → V := fun n => T^[n] 0
  have hu (n : ℕ) : MemLp (u n) 2 μ ∧ eLpNorm (u n) p μ ≤ R ∧
      eLpNorm (u n - H) 2 μ ≤ q ^ n * eLpNorm H 2 μ := by
    induction n with
    | zero => simp [u, MemLp.zero]
    | succ n ih =>
      rw [show u (n + 1) = T (u n) from Function.iterate_succ_apply' T n 0]
      obtain ⟨he, hb, hd⟩ := ih
      obtain ⟨ht, hc⟩ := henergy _ he
      have hp : MemLp (u n) p μ := hb.trans_lt (lt_top_iff_ne_top.mpr hr)
      have hb' : B + K * eLpNorm (u n) p μ ≤ B + K * R := by gcongr
      refine ⟨ht, (hstrong _ he hp).trans (hb'.trans hstable), ?_⟩
      rw [pow_succ', mul_assoc]
      exact hc.trans (by gcongr)
  have ht := ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
    (Or.inr hH.ne)
  rw [zero_mul] at ht
  have hm : TendstoInMeasure μ u atTop H :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ => zero_le) (fun n => (hu n).2.2))
  have hb := eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall fun n => (hu n).2.1)
    hm (fun n => (hu n).1.aestronglyMeasurable)
  exact ⟨hb.trans_lt (lt_top_iff_ne_top.mpr hr), hb⟩

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))
local notation "Mat" => Fin (d + 1) → Fin (d + 1) → ℝ

/-- The right hand side for the frozen operator is f + (a - A) : U. -/
def freezeError (a : Mat) (A U : E → Mat) :=
  principalPart (fun _ => a) U - principalPart A U

/-- The frozen Hessian solver S must agree with the energy solution at
the corrected forcing. Its L² difference estimate identifies the limit
and its Lᵖ estimate bounds the iterates. -/
theorem frozen_hessian_memLp {μ : Measure E} {H A : E → Mat} {a : Mat}
    {f : E → ℝ} {p C₂ C R : ℝ≥0∞} {ε : ℝ}
    (hp : 1 ≤ p) (hf : MemLp f 2 μ) (hH : MemLp H 2 μ)
    (hA : ∀ᵐ x ∂μ, ∀ i j, |a i j - A x i j| ≤ ε)
    (hm : ∀ U, MemLp U 2 μ → AEStronglyMeasurable (freezeError a A U) μ)
    (S : (E → ℝ) → E → Mat)
    (hfix : S (f + freezeError a A H) =ᵐ[μ] H)
    (hs : ∀ g k, MemLp g 2 μ → MemLp k 2 μ →
      eLpNorm (S g - S k) 2 μ ≤ C₂ * eLpNorm (g - k) 2 μ)
    (hb : ∀ g, eLpNorm (S g) p μ ≤ C * eLpNorm g p μ)
    (hr : R ≠ ∞)
    (hq : C₂ * ENNReal.ofReal (((d + 1 : ℕ) : ℝ) ^ 2 * ε) < 1)
    (hstable : C * eLpNorm f p μ +
      C * ENNReal.ofReal (((d + 1 : ℕ) : ℝ) ^ 2 * ε) * R ≤ R) :
    MemLp H p μ ∧ eLpNorm H p μ ≤ R := by
  let T := fun U => S (f + freezeError a A U)
  let K := ENNReal.ofReal (((d + 1 : ℕ) : ℝ) ^ 2 * ε)
  apply fixedPoint_memLp hH T hq hr hstable
  · intro U hu
    have he : freezeError a A U - freezeError a A H = freezeError a A (U - H) := by
      ext x
      simp only [freezeError, principalPart, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    have hdata (V : E → Mat) (hv : MemLp V 2 μ) : MemLp (f + freezeError a A V) 2 μ := by
      apply hf.add
      exact (principal_error_lp (p := 2) hA (hm V hv)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv)
    have hc : eLpNorm (T U - H) 2 μ ≤ C₂ * K * eLpNorm (U - H) 2 μ := by
      rw [← eLpNorm_congr_ae ((Filter.EventuallyEq.rfl (f := T U)).sub hfix), mul_assoc]
      refine (hs _ _ (hdata U hu) (hdata H hH)).trans (mul_le_mul_right ?_ _)
      rw [add_sub_add_left_eq_sub, he]
      exact principal_error_lp hA (hm _ (hu.sub hH))
    have hd : MemLp (T U - H) 2 μ :=
      hc.trans_lt (ENNReal.mul_lt_top (hq.trans ENNReal.one_lt_top) (hu.sub hH))
    exact ⟨by simpa using hd.add hH, hc⟩
  · intro U hu _
    refine (hb _).trans ?_
    rw [mul_assoc, ← mul_add]
    exact mul_le_mul_right ((eLpNorm_add_le hp).trans
      (add_le_add_right (principal_error_lp hA (hm _ hu)) _)) _

end EllipticPdes.Regularity
