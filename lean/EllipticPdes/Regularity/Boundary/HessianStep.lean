/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.MeanIteration

/-! # Hessian regularity from local steps and oscillation decay -/

@[expose] public section
noncomputable section
open EllipticPdes.Extension MeasureTheory Filter Metric EllipticPdes.Sobolev EllipticPdes.Campanato.Haar
open scoped Topology RealInnerProductSpace
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- Large translations only enter the compactness argument. Strong
convergence recovers the original small-step constant. -/
theorem weak_deriv_small_steps {n : ℕ} {g : EucL2 n} {k : Fin n} {δ B : ℝ}
    (hδ : 0 < δ) (hb : ∀ h : ℝ, h ≠ 0 → |h| ≤ δ → ‖diffQuot k h g‖ ≤ B) :
    ∃ z : EucL2 n, HasWeakDeriv k g z ∧ ‖z‖ ≤ B := by
  have he (h : ℝ) (hn : h ≠ 0) : ‖diffQuot k h g‖ ≤ max B (δ⁻¹ * (‖g‖ + ‖g‖)) := by
    rcases le_total |h| δ with hl | hl
    · exact (hb h hn hl).trans (le_max_left _ _)
    rw [diffQuot_apply, norm_smul, norm_inv, Real.norm_eq_abs]
    refine le_trans ?_ (le_max_right _ _)
    exact mul_le_mul (inv_anti₀ hδ hl)
      (by simpa using norm_sub_le (transL2 (hshift k h) g) g) (norm_nonneg _) (by positivity)
  obtain ⟨z,hz,_⟩ := weakDeriv_of_diffQuot_bounded k g _ he
  let η := fun m : ℕ => 1 / ((m : ℝ) + 1)
  have ht : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (m) : 0 < η m := by unfold η; positivity
  refine ⟨z,hz,le_of_tendsto (strong_diffQuot hz (fun m => (hp m).ne') ht).norm ?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with m hm
  exact hb _ (hp m).ne' ((abs_of_pos (hp m)).le.trans hm.le)

/-- The L² norm controls every outer scale, independently of the centre. -/
theorem outer_oscillation (v : EucL2 (d+1)) (x : E) {α r R : ℝ}
    (ha : 0 < α) (hR : 0 < R) (hr : R ≤ r) :
    scaledOscillation v α x r ≤ ‖v‖^2 / R ^ ((Module.finrank ℝ E : ℝ) + 2*α) := by
  have hi := Lp.memLp v
  have h := ball_variance hi x r 0
  simp only [sub_zero] at h
  have ht : (∫ y in ball x r, (v y)^2) ≤ ‖v‖^2 := by
    rw [L2.norm_sq_eq_integral_sq]
    exact setIntegral_le_integral hi.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
  unfold scaledOscillation
  refine le_trans (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (hR.le.trans hr) _))
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (Real.rpow_le_rpow hR.le hr (by positivity)))
  exact (le_add_of_nonneg_right (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))).trans
    (h.ge.trans ht)

/-- A one-step inequality may start at a different quotient index for
each centre and radius. Pass to the limit before the dyadic iteration. -/
theorem hessian_of_small_steps (j : Fin (d+1)) {s : ℝ} (hs : |s| = 1)
    {g : EucL2 (d+1)} {k : Fin (d+1)} {δ B : ℝ}
    (hδ : 0 < δ) (hb : ∀ h : ℝ, h ≠ 0 → |h| ≤ δ → ‖diffQuot k h g‖ ≤ B)
    {η : ℕ → ℝ} (hn : ∀ m, η m ≠ 0) (ht : Tendsto η atTop (𝓝 0))
    {α R ρ θ A M : ℝ} (ha : 0 < α) (hr : 0 < ρ) (hR : 5 * ρ ≤ R)
    (hm : 0 ≤ M) (hθ : 0 ≤ θ) (hstable : θ * M^2 + A ≤ M^2)
    (hbase : (2*B)^2 / (R/2)^((Module.finrank ℝ E : ℝ) + 2*α) ≤ M^2)
    (hstep : ∀ x ∈ ball (0 : E) R, ∀ r : ℝ, 0 < r → r < R/2 →
      ∀ᶠ m in atTop, let v := reflectedL2 j hs (diffQuot k (η m) g)
                     scaledOscillation v α x r ≤ θ * scaledOscillation v α x (2*r) + A) :
    ∃ z : EucL2 (d+1), HasWeakDeriv k g z ∧ ‖z‖ ≤ B ∧
      ∃ w : E → ℝ, w =ᵐ[volume.restrict (ball 0 ρ)] signedExt j s z ∧
        HolderOnWith (Real.toNNReal (campanatoHolderConst E α * M)) (Real.toNNReal α)
          w (ball 0 ρ) := by
  obtain ⟨z,hz,hbz⟩ := weak_deriv_small_steps hδ hb
  let v := reflectedL2 j hs z
  have hv : ‖v‖ ≤ 2*B := by
    have he := eLpNorm_signedExt_le (p := 2) (by norm_num) hs
      ((Lp.memLp z).restrict (halfSpace j)).aestronglyMeasurable
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hbz (by norm_num : (0 : ℝ) ≤ 2))
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (reflectedL2_ae j hs z)]
    have h := he.trans (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) 2)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (Lp.memLp z).ne) h
  have hp : 0 < R/2 := by linarith
  have hc := (reflectedL2_continuous j hs).continuousAt.tendsto.comp (strong_diffQuot hz hn ht)
  have hlim (x : E) (r : ℝ) :=
    (continuous_scaledOscillation x r α).continuousAt.tendsto.comp hc
  obtain ⟨w,he,hw⟩ := holder_of_oscillation_decay ha hr hR ((Lp.memLp v).restrict _)
    hm hθ hstable (fun x _ r hl _ => (outer_oscillation v x ha hp hl).trans
      ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hv 2)
        (by positivity)).trans hbase))
    (fun x hx r hl hu => le_of_tendsto_of_tendsto (hlim x r)
      (((hlim x (2*r)).const_mul θ).add_const A) (hstep x hx r hl hu))
  exact ⟨z,hz,hbz,w,he.trans (ae_restrict_of_ae (reflectedL2_ae j hs z)),hw⟩

end EllipticPdes.Regularity
