/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.WeakLimit
public import EllipticPdes.Regularity.Boundary.ComparisonHarmonic

/-! # Energy convergence and oscillation of Hessian entries -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Metric EllipticPdes.Sobolev EllipticPdes.Campanato.Haar
open scoped Topology RealInnerProductSpace
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- The sharp translation bound controls the first square in the
polarisation identity. Weak convergence controls the cross term. -/
theorem strong_diffQuot {n : ℕ} {k : Fin n} {g z : EucL2 n}
    (hz : HasWeakDeriv k g z) {η : ℕ → ℝ} (hn : ∀ m, η m ≠ 0)
    (ht : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun m => diffQuot k (η m) g) atTop (𝓝 z) := by
  have h := tendsto_inner_diffQuot_of_hasWeakDeriv k hz hn ht z
  rw [real_inner_self_eq_norm_sq] at h
  have hb := ((h.const_mul 2).const_sub (‖z‖ ^ 2)).add_const (‖z‖ ^ 2)
  rw [show ‖z‖ ^ 2 - 2 * ‖z‖ ^ 2 + ‖z‖ ^ 2 = 0 by ring] at hb
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs : Tendsto (fun m => ‖diffQuot k (η m) g - z‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun _ => sq_nonneg _) (fun m => ?_)
    rw [norm_sub_sq_real]
    gcongr
    exact norm_diffQuot_le_of_hasWeakDeriv _ _ _ hz _
  simpa using hs.sqrt

/-- Centring on a fixed ball is continuous in the energy norm. -/
theorem continuous_scaledOscillation (x : E) (r α : ℝ) :
    Continuous (fun z : EucL2 (d + 1) => scaledOscillation z α x r) := by
  let μ := volume.restrict (ball x r)
  let one : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp _
  let m := fun z : EucL2 (d + 1) => (volume.real (ball x r))⁻¹ *
    ⟪restrictL2 (Ω := ball x r) z, one⟫
  have hm (z) : m z = ballAverage z x r := by
    unfold m ballAverage average
    rw [integral_smul_measure, ENNReal.toReal_inv, Measure.restrict_apply_univ,
      smul_eq_mul, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [coeFn_restrictL2 (Ω := ball x r) z,
      (memLp_const (μ := μ) (p := 2) (1 : ℝ)).coeFn_toLp] with y hy h1
    change one y = 1 at h1
    rw [RCLike.inner_apply, conj_trivial, h1, hy, one_mul]
  have he (z : EucL2 (d + 1)) : scaledOscillation z α x r =
      ‖restrictL2 (Ω := ball x r) z - m z • one‖ ^ 2 /
        r ^ ((Module.finrank ℝ E : ℝ) + 2 * α) := by
    rw [scaledOscillation, L2.norm_sq_eq_integral_sq]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (restrictL2 (Ω := ball x r) z) (m z • one),
      Lp.coeFn_smul (m z) one, coeFn_restrictL2 (Ω := ball x r) z,
      (memLp_const (μ := μ) (p := 2) (1 : ℝ)).coeFn_toLp] with y hy hs hz h1
    change one y = 1 at h1
    simp only [hy, Pi.sub_apply, hs, Pi.smul_apply, h1, hz, smul_eq_mul, mul_one]
    rw [hm]
  simp_rw [he]
  unfold m
  fun_prop

open EllipticPdes.Extension

/-- Reflection as an energy class. Only the positive side is used. -/
def reflectedL2 (j : Fin (d + 1)) {s : ℝ} (hs : |s| = 1)
    (u : EucL2 (d + 1)) : EucL2 (d + 1) :=
  have hm : MemLp (signedExt j s u) 2 volume :=
    (eLpNorm_signedExt_le (by norm_num) hs
      ((Lp.memLp u).restrict (halfSpace j)).aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top (by norm_num) ((Lp.memLp u).restrict _))
  hm.toLp _

theorem reflectedL2_ae (j : Fin (d + 1)) {s : ℝ} (hs : |s| = 1)
    (u : EucL2 (d + 1)) : ⇑(reflectedL2 j hs u) =ᵐ[volume] signedExt j s u := by
  unfold reflectedL2
  exact MemLp.coeFn_toLp _

theorem reflectedL2_lipschitz (j : Fin (d + 1)) {s : ℝ} (hs : |s| = 1) :
    LipschitzWith 2 (reflectedL2 j hs) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
  have he := (Lp.coeFn_sub (reflectedL2 j hs u) (reflectedL2 j hs v)).trans
    ((reflectedL2_ae j hs u).sub (reflectedL2_ae j hs v))
  rw [eLpNorm_congr_ae he, ← map_sub, eLpNorm_congr_ae (Lp.coeFn_sub u v)]
  have hm : MemLp (⇑u - ⇑v) 2 volume := (Lp.memLp u).sub (Lp.memLp v)
  have h := (eLpNorm_signedExt_le (p := 2) (by norm_num) hs
    (hm.restrict (halfSpace j)).aestronglyMeasurable).trans
      (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) 2)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, NNReal.coe_ofNat] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hm.ne) h

theorem reflectedL2_continuous (j : Fin (d + 1)) {s : ℝ} (hs : |s| = 1) :
    Continuous (reflectedL2 j hs) := (reflectedL2_lipschitz j hs).continuous

/-- Transfer uniform Campanato estimates from quotients to a weak
derivative without assuming convergence of pointwise representatives. -/
theorem holder_weak_deriv_of_quotients (j : Fin (d + 1)) {s : ℝ} (hs : |s| = 1)
    {g : EucL2 (d + 1)} {k : Fin (d + 1)}
    {η : ℕ → ℝ} (hn : ∀ m, η m ≠ 0) (ht : Tendsto η atTop (𝓝 0))
    {B M R ρ α : ℝ} (hb : ∀ h : ℝ, h ≠ 0 → ‖diffQuot k h g‖ ≤ B)
    (ha : 0 < α) (hm : 0 ≤ M) (hr : 0 < ρ) (hR : 5 * ρ ≤ R)
    (ho : ∀ (x : E) (r : ℝ), 0 < r → ball x r ⊆ ball 0 R →
      ∀ᶠ m in atTop, scaledOscillation (reflectedL2 j hs (diffQuot k (η m) g)) α x r ≤ M ^ 2) :
    ∃ z : EucL2 (d + 1), HasWeakDeriv k g z ∧ ‖z‖ ≤ B ∧
      ∃ w : E → ℝ, w =ᵐ[volume.restrict (ball 0 ρ)] signedExt j s z ∧
        HolderOnWith (Real.toNNReal (campanatoHolderConst E α * M)) (Real.toNNReal α)
          w (ball 0 ρ) := by
  obtain ⟨z, hz, hbz⟩ := weakDeriv_of_diffQuot_bounded k g B hb
  have hconv := (reflectedL2_continuous j hs).continuousAt.tendsto.comp (strong_diffQuot hz hn ht)
  let v := reflectedL2 j hs z
  refine ⟨z, hz, hbz, campanatoLimit v, ?_⟩
  have hc : CampanatoOn (ball 0 R) (⇑v) α M := by
    intro x r hp hu
    have hlim : scaledOscillation v α x r ≤ M ^ 2 :=
      le_of_tendsto ((continuous_scaledOscillation x r α).continuousAt.tendsto.comp hconv)
        (ho x r hp hu)
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mp hlim
  obtain ⟨he, hhol⟩ := campanato_holderOnWith ha hm hr hR ((Lp.memLp v).restrict _) hc
  exact ⟨he.trans (ae_restrict_of_ae (reflectedL2_ae j hs z)), hhol⟩

end EllipticPdes.Regularity
