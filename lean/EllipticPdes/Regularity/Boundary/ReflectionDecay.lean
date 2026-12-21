/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.OddPoisson
public import EllipticPdes.Regularity.Boundary.OscillationComparison

/-! # Reflection on balls centred on the boundary plane -/

@[expose] public section
noncomputable section
open MeasureTheory Metric EllipticPdes.Sobolev EllipticPdes.Extension
open EllipticPdes.Campanato.Haar
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

private theorem mirror_dist {x : E} {j : Fin (d + 1)} (hx : x j = 0) (y : E) :
    dist (reflectLI j y) x = dist y x := by
  simpa only [reflectLI_eq_self_of_interface hx] using (reflectLI j).isometry.dist_eq y x

/-- Odd reflection of a local Dirichlet harmonic replacement is
distributionally harmonic across the plane. The test condition on the
upper side encodes the zero trace in transposition form. -/
theorem odd_harmonic_ball {j : Fin (d + 1)} {x : E} (hx : x j = 0) {R : ℝ}
    {u : E → ℝ} (hu : IntegrableOn u (halfSpace j) volume)
    (hw : ∀ ψ, IsTestFn (ball x R) ψ → (∀ y : E, y j = 0 → ψ y = 0) →
      (∑ k, ∫ y in halfSpace j, u y * partialD k (partialD k ψ) y) = 0)
    {φ : E → ℝ} (ht : IsTestFn (ball x R) φ) :
    (∑ k, ∫ y, signedExt j (-1) u y * partialD k (partialD k φ) y) = 0 := by
  let ψ := fun y => φ y + -1 * φ (reflectLI j y)
  have hψ : IsTestFn (ball x R) ψ := by
    refine ⟨ht.1.add (contDiff_const.mul (contDiff_comp_reflect ht.1 j)),
      ht.2.1.add (hasCompactSupport_comp_reflect ht.2.1 j).mul_left, ?_⟩
    refine (tsupport_add _ _).trans (Set.union_subset ht.2.2 ?_)
    refine tsupport_mul_subset_right.trans ?_
    change tsupport (φ ∘ (reflectLI j).toHomeomorph) ⊆ _
    rw [EllipticPdes.Embedding.tsupport_comp_homeomorph]
    intro y hy
    have h : reflectLI j y ∈ ball x R := ht.2.2 hy
    rwa [mem_ball, mirror_dist hx, ← mem_ball] at h
  have hz : ∀ y : E, y j = 0 → ψ y = 0 := by
    intro y hy
    simp [ψ, reflectLI_eq_self_of_interface hy]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (hw ψ hψ hz)
  rw [integral_signedExt_mul hu (contDiff_partialD (contDiff_partialD ht.1 k) k).continuous
    ((ht.2.1.partialD k).partialD k)]
  simp only [ψ, odd_test_second ht.1]

/-- Both parities have the same slope bound on a boundary-centred ball.
For odd reflection the value at the centre must vanish. -/
theorem reflected_slope {j : Fin (d + 1)} {x : E} (hx : x j = 0)
    {R r L s : ℝ} (hr : 0 < r) (hR : r ≤ R) (hl : 0 ≤ L)
    {w : E → ℝ} (hs : |s| = 1) (hc : s * w x = w x)
    (hd : ∀ y ∈ ball x R, 0 ≤ y j → DifferentiableAt ℝ w y)
    (hb : ∀ y ∈ ball x R, 0 ≤ y j → ‖fderiv ℝ w y‖ ≤ L)
    (y : E) (hy : y ∈ ball x r) : |signedExt j s w y - w x| ≤ L * r := by
  let U := ball x R ∩ {z : E | 0 ≤ z j}
  have hu : Convex ℝ U := (convex_ball x R).inter
    (convex_halfSpace_ge (EuclideanSpace.proj j : E →L[ℝ] ℝ).toLinearMap.isLinear 0)
  have he (z : E) (hz : z ∈ ball x r) (ha : 0 ≤ z j) : |w z - w x| ≤ L * r := by
    have h := hu.norm_image_sub_le_of_norm_fderiv_le (fun t ht => hd t ht.1 ht.2)
      (fun t ht => hb t ht.1 ht.2) (show x ∈ U from ⟨mem_ball_self (hr.trans_le hR), hx.ge⟩)
      (show z ∈ U from ⟨ball_subset_ball hR hz, ha⟩)
    rw [Real.norm_eq_abs, ← dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mem_ball.mp hz).le hl)
  rcases le_or_gt 0 (y j) with ha | ha
  · rw [signedExt_of_nonneg ha]
    exact he y hy ha
  · rw [signedExt_of_neg ha, ← hc, ← mul_sub, abs_mul, hs, one_mul]
    exact he _ (by rwa [mem_ball, mirror_dist hx, ← mem_ball])
      (by rw [reflectLI_apply_self]; exact neg_nonneg.mpr ha.le)

/-- Mean square decay on a full ball after reflection. The slope L
must be supplied by an interior derivative estimate for the replacement. -/
theorem reflected_decay {j : Fin (d + 1)} {x : E} (hx : x j = 0)
    {R r L s : ℝ} (hr : 0 < r) (hR : r ≤ R) (hl : 0 ≤ L)
    {w : E → ℝ} (hs : |s| = 1) (hc : s * w x = w x)
    (hd : ∀ y ∈ ball x R, 0 ≤ y j → DifferentiableAt ℝ w y)
    (hb : ∀ y ∈ ball x R, 0 ≤ y j → ‖fderiv ℝ w y‖ ≤ L) :
    let v := signedExt j s w
    (∫ y in ball x r, (v y - ballAverage v x r) ^ 2) ≤
      2 * L ^ 2 * volume.real (ball (0 : E) 1) * r ^ (Module.finrank ℝ E + 2) := by
  intro v
  have he := reflected_slope hx hr hR hl hs hc hd hb
  have hv : MemLp v 2 (volume.restrict (ball x r)) := by
    apply MemLp.of_bound _ (L * r + ‖w x‖)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact (norm_le_norm_sub_add (v y) (w x)).trans
        (add_le_add_left (by rw [Real.norm_eq_abs]; exact he y hy) _)
    · let A := {y : E | 0 ≤ y j}
      have ha : MeasurableSet A := measurableSet_le measurable_const
        (EuclideanSpace.proj j : E →L[ℝ] ℝ).continuous.measurable
      rw [← Set.inter_union_sdiff (ball x r) A, aestronglyMeasurable_union_iff]
      constructor
      · have hu : ContinuousOn w (ball x r ∩ A) := fun y hy =>
          (hd y (ball_subset_ball hR hy.1) hy.2).continuousAt.continuousWithinAt
        exact (hu.congr fun y hy => signedExt_of_nonneg hy.2).aestronglyMeasurable
          (measurableSet_ball.inter ha)
      · have hlower : ContinuousOn (fun y => s * w (reflectLI j y)) (ball x r \ A) := by
          intro y hy
          have hz : reflectLI j y ∈ ball x R := by
            rw [mem_ball, mirror_dist hx]
            exact (mem_ball.mp hy.1).trans_le hR
          have hneg : y j < 0 := lt_of_not_ge hy.2
          have ha' : 0 ≤ reflectLI j y j := by rw [reflectLI_apply_self]; linarith
          exact (continuousAt_const.mul ((hd _ hz ha').continuousAt.comp
            (reflectLI j).continuous.continuousAt)).continuousWithinAt
        exact (hlower.congr fun y hy => signedExt_of_neg (lt_of_not_ge hy.2)).aestronglyMeasurable
          (measurableSet_ball.diff ha)
  have h := oscillation_comparison hv hv he
  have hm : volume.real (ball x r) =
      r ^ Module.finrank ℝ E * volume.real (ball (0 : E) 1) := by
    rw [Measure.real, Measure.addHaar_ball _ _ hr.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  simp only [v, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, mul_zero, zero_add, hm] at h
  refine h.trans_eq ?_
  rw [pow_add]
  ring

end EllipticPdes.Regularity
