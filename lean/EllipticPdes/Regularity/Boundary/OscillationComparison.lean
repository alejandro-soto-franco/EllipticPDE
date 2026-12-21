/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.Schauder

/-! # Oscillation decay by comparison on a ball -/

@[expose] public section
open MeasureTheory Metric EllipticPdes.Campanato.Haar
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- Compare with a field w whose variation about c is bounded by Lr.
The mean of v minimises its squared distance to constants. -/
theorem oscillation_comparison {v w : E → ℝ} {x : E} {r L c : ℝ}
    (hv : MemLp v 2 (volume.restrict (ball x r)))
    (hw : MemLp w 2 (volume.restrict (ball x r)))
    (hl : ∀ y ∈ ball x r, |w y - c| ≤ L * r) :
    (∫ y in ball x r, (v y - ballAverage v x r) ^ 2) ≤
      2 * (∫ y in ball x r, (v y - w y) ^ 2) +
      2 * (L * r) ^ 2 * volume.real (ball x r) := by
  let m := ballAverage v x r
  let μ := volume.restrict (ball x r)
  have h : MemLp (fun y => v y - m) 2 μ := hv.sub (memLp_const m)
  have hz : ∫ y, v y - m ∂μ = 0 := integral_sub_average μ v
  have he : Integrable (fun y => (v y - w y)^2) μ := (hv.sub hw).integrable_sq
  have hi := integral_mono_ae
    (h.integrable_sq.add ((h.integrable (by norm_num)).const_mul (2 * (m - c))))
    ((he.const_mul 2).add (integrable_const (2 * (L * r)^2)))
  have hb : ∀ᵐ y ∂μ, (v y - m)^2 + 2 * (m - c) * (v y - m) ≤
      2 * (v y - w y)^2 + 2 * (L * r)^2 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hs := sq_le_sq.mpr ((hl y hy).trans (le_abs_self _))
    nlinarith only [hs, sq_nonneg (v y - w y - (w y - c)), sq_nonneg (m - c)]
  specialize hi hb
  simp only [Pi.add_apply] at hi
  rw [integral_add h.integrable_sq ((h.integrable (by norm_num)).const_mul _),
    integral_add (he.const_mul _) (integrable_const _), integral_const_mul,
    hz, mul_zero, add_zero, integral_const_mul, integral_const, smul_eq_mul] at hi
  simpa only [μ, m, Measure.real, Measure.restrict_apply_univ, mul_comm] using hi

/-- Comparison on each small ball suffices for the Campanato iteration.
The extension has finite energy on the doubled ball so balls centred
near the outer sphere also have a controlled initial oscillation. -/
theorem holder_of_local_comparison {v : E → ℝ} {α R ρ θ A M : ℝ}
    (ha : 0 < α) (hr : 0 < ρ) (hR : 5 * ρ ≤ R)
    (hv : MemLp v 2 (volume.restrict (ball 0 (2 * R))))
    (hm : 0 ≤ M) (ht : 0 ≤ θ) (hstable : θ * M ^ 2 + A ≤ M ^ 2)
    (hbase : 2 * (∫ y in ball 0 (2 * R), v y ^ 2) ≤
      M ^ 2 * (R / 2) ^ ((Module.finrank ℝ E : ℝ) + 2 * α))
    (hcomp : ∀ x ∈ ball (0 : E) R, ∀ r : ℝ, 0 < r → r < R / 2 →
      ∃ (w : E → ℝ) (L c : ℝ), MemLp w 2 (volume.restrict (ball x r)) ∧
        (∀ y ∈ ball x r, |w y - c| ≤ L * r) ∧
        2 * (∫ y in ball x r, (v y - w y) ^ 2) ≤
          A * r ^ ((Module.finrank ℝ E : ℝ) + 2 * α) ∧
        2 * (L * r) ^ 2 * volume.real (ball x r) ≤
          θ * scaledOscillation v α x (2 * r) * r ^ ((Module.finrank ℝ E : ℝ) + 2 * α)) :
    ∃ w : E → ℝ, w =ᵐ[volume.restrict (ball 0 ρ)] v ∧
      HolderOnWith (Real.toNNReal (campanatoHolderConst E α * M)) (Real.toNNReal α)
        w (ball 0 ρ) := by
  have hpos : 0 < R := by linarith
  have hsub {x : E} (hx : x ∈ ball (0 : E) R) {r : ℝ} (h : r ≤ R) :
      ball x r ⊆ ball (0 : E) (2 * R) := by
    intro y hy
    exact mem_ball.mpr ((dist_triangle y x 0).trans_lt (by
      linarith [mem_ball.mp hx, mem_ball.mp hy]))
  apply holder_of_oscillation_decay ha hr hR
    (hv.mono_measure (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl))
    hm ht hstable
  · intro x hx r hlow hhigh
    have h := hsub hx hhigh
    have hb := oscillation_comparison (hv.mono_measure (Measure.restrict_mono h le_rfl))
      (memLp_const (0 : ℝ)) (c := 0) (L := 0) (by simp)
    simp only [sub_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hb
    have hp : 0 < r := by linarith
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mpr
    refine hb.trans ((mul_le_mul_of_nonneg_left (setIntegral_mono_set
      hv.integrable_sq (Filter.Eventually.of_forall fun y => sq_nonneg (v y))
      (Filter.Eventually.of_forall fun _ hy => h hy)) (by norm_num : (0 : ℝ) ≤ 2)).trans
      (hbase.trans ?_))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hlow
      (by positivity)) (sq_nonneg _)
  · intro x hx r hp hu
    obtain ⟨w, L, c, hw, hl, he, hs⟩ := hcomp x hx r hp hu
    have h := hsub hx (show r ≤ R by linarith)
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mpr
    rw [add_mul, add_comm (θ * _ * _) (A * _)]
    exact (oscillation_comparison (hv.mono_measure (Measure.restrict_mono h le_rfl))
      hw hl).trans (add_le_add he hs)

end EllipticPdes.Regularity
