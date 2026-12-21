/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.RadialAverage

/-! # Local mean oscillation of a distributionally harmonic field -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticPdes.Sobolev EllipticPdes.Classical Metric
open EllipticPdes.Campanato.Haar
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

private theorem integral_lap_zero {φ : E → ℝ} {U : Set E} (ht : IsTestFn U φ) :
    ∫ x, laplacianSum φ x = 0 := by
  unfold laplacianSum
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hv : IsTestFn Set.univ (partialD i φ) :=
      ⟨(ht.partialD i).1, (ht.partialD i).2.1, Set.subset_univ _⟩
    have he := setIntegral_mul_partialD (contDiff_const (c := (1 : ℝ))) hv i
    simpa [partialD] using he
  · intro i _
    exact ((ht.partialD i).partialD i).1.continuous.integrable_of_hasCompactSupport
      ((ht.partialD i).partialD i).2.1

/-- Interior decay uses only the deviation from the outer average. The
field can be arbitrary outside the outer ball. -/
theorem harmonic_local_decay (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {x} {R r : ℝ},
      0 < r → r ≤ R → MemLp u 2 (volume.restrict (ball x (4 * R))) →
      (∀ ψ, IsTestFn (ball x (4 * R)) ψ → ∫ y, u y * laplacianSum ψ y = 0) →
      (∫ y in ball x r, (u y - ballAverage u x r) ^ 2) ≤
        C * (∫ y in ball x (4 * R), (u y - ballAverage u x (4 * R)) ^ 2) *
          (r / R) ^ (d + 1 + 2) := by
  obtain ⟨C, hC, h⟩ := harmonic_ball_decay d
  refine ⟨C, hC, ?_⟩
  intro u x R r hr hR hu hw
  let B := ball x (4 * R)
  let c := ballAverage u x (4 * R)
  let v := B.indicator (fun y => u y - c)
  have hv : MemLp v 2 volume := (memLp_indicator_iff_restrict
    measurableSet_ball.nullMeasurableSet).mpr (hu.sub (memLp_const c))
  have he (φ) (ht : IsTestFn B φ) : ∫ y, v y * laplacianSum φ y = 0 := by
    have hl : Integrable (laplacianSum φ) volume :=
      integrable_finsetSum _ fun i _ =>
        ((ht.partialD i).partialD i).1.continuous.integrable_of_hasCompactSupport
          ((ht.partialD i).partialD i).2.1
    have hi : Integrable (fun y => v y * laplacianSum φ y) volume :=
      hv.integrable_mul (memLp_finsetSum (p := 2) _ fun i _ =>
        ((ht.partialD i).partialD i).1.continuous.memLp_of_hasCompactSupport
          ((ht.partialD i).partialD i).2.1)
    have ha : (fun y => v y * laplacianSum φ y + c * laplacianSum φ y) =
        fun y => u y * laplacianSum φ y := by
      funext y
      by_cases hy : y ∈ B
      · simp only [v, Set.indicator_of_mem hy]; ring
      · have hz : laplacianSum φ y = 0 := Finset.sum_eq_zero fun i _ =>
          image_eq_zero_of_notMem_tsupport fun h' => hy (((ht.partialD i).partialD i).2.2 h')
        simp [hz]
    have hb := hw φ ht
    rw [← ha, integral_add hi (hl.const_mul c), integral_const_mul,
      integral_lap_zero ht, mul_zero, add_zero] at hb
    exact hb
  have hsub : ball x r ⊆ B := ball_subset_ball (by linarith)
  have ha : v =ᵐ[volume.restrict (ball x r)] u - (fun _ => c) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact Set.indicator_of_mem (hsub hy) _
  have hm : ballAverage v x r = ballAverage u x r - c := by
    have hi := (hu.mono_measure (Measure.restrict_mono hsub le_rfl)).integrable (by norm_num)
    unfold ballAverage
    rw [average_congr ha, average_sub hi (integrable_const c),
      setAverage_const (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne]
  have hn : (eLpNorm v 2 volume).toReal ^ 2 = ∫ y in B, (u y - c)^2 := by
    rw [← Lp.norm_toLp v hv, norm_sq_eq_integral_sq, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae ?_
    filter_upwards [hv.coeFn_toLp] with y hy
    rw [hy]
    by_cases h' : y ∈ ball x (4 * R) <;> simp [v, B, h']
  have hb := h hv hr hR he
  rw [hn, hm] at hb
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hb
  filter_upwards [ha] with y hy
  rw [hy, Pi.sub_apply]
  ring

end EllipticPdes.Regularity
