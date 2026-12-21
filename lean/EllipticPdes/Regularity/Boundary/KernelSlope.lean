/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Analysis.Dilation
public import EllipticPdes.Regularity.Boundary.ReflectionDecay
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Scale-dependent slope estimates for local averages -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticPdes.Analysis Metric
open scoped Convolution ENNReal RealInnerProductSpace Topology
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "multR" => ContinuousLinearMap.lsmul ℝ ℝ

private theorem integral_product_bound {f g : E → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ y, f y * g y) ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  have h := real_inner_le_norm (hf.toLp f) (hg.toLp g)
  rw [L2.inner_def, Lp.norm_toLp, Lp.norm_toLp] at h
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [RCLike.inner_apply, conj_trivial, hx, hy, mul_comm]

/-- The derivative of an average is bounded by the product of two
quadratic norms. The bound is uniform in the evaluation point. -/
theorem convolution_slope {u ρ : E → ℝ} (hu : MemLp u 2 volume)
    (hs : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ) (x : E) :
    ‖fderiv ℝ (u ⋆[multR, volume] ρ) x‖ ≤
      (eLpNorm u 2 volume).toReal * (eLpNorm (fderiv ℝ ρ) 2 volume).toReal := by
  have hg : MemLp (fderiv ℝ ρ) 2 volume :=
    (hs.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have hm := Measure.measurePreserving_sub_left volume x
  have h := integral_product_bound hu.norm (hg.comp_measurePreserving hm).norm
  rw [eLpNorm_norm _ hu.aestronglyMeasurable,
    eLpNorm_norm _ (hg.comp_measurePreserving hm).aestronglyMeasurable,
    eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hm] at h
  rw [(hc.hasFDerivAt_convolution_right (L := multR) (hu.locallyIntegrable (by norm_num))
    hs x).fderiv, convolution_def]
  refine (norm_integral_le_integral_norm _).trans (le_trans (le_of_eq (integral_congr_ae ?_)) h)
  filter_upwards with y
  change ‖u y • fderiv ℝ ρ (x - y)‖ = ‖u y‖ * ‖fderiv ℝ ρ (x - y)‖
  exact norm_smul _ _

/-- Scaling a kernel of mass one costs one inverse radius for the
derivative and the inverse square root of the volume scale for L². -/
theorem scaled_convolution_slope {u ρ : E → ℝ} (hu : MemLp u 2 volume)
    (hs : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ) {R : ℝ} (hr : 0 < R) (x : E) :
    ‖fderiv ℝ (fun z => (R ^ d)⁻¹ * (u ⋆[multR, volume] (fun y => ρ (R⁻¹ • y))) z) x‖ ≤
      (eLpNorm u 2 volume).toReal * (eLpNorm (fderiv ℝ ρ) 2 volume).toReal /
        (R * Real.sqrt (R ^ d)) := by
  have ht : ContDiff ℝ 1 (fun y => ρ (R⁻¹ • y)) :=
    hs.comp (show ContDiff ℝ 1 (fun y : E => R⁻¹ • y) by fun_prop)
  have htc := hc.comp_smul (inv_ne_zero hr.ne')
  have hd := htc.hasFDerivAt_convolution_right (L := multR)
    (hu.locallyIntegrable (by norm_num)) ht x
  rw [fderiv_const_mul hd.differentiableAt, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (convolution_slope hu ht htc x) (by positivity)).trans_eq ?_
  have he : fderiv ℝ (fun y => ρ (R⁻¹ • y)) =
      R⁻¹ • (fun y => fderiv ℝ ρ (R⁻¹ • y)) :=
    funext (fderiv_comp_smul (hs.differentiable one_ne_zero) _)
  erw [he, eLpNorm_const_smul R⁻¹ (fun y : E => fderiv ℝ ρ (R⁻¹ • y)) 2 volume,
    eLpNorm_comp_smul_eq (hs.continuous_fderiv (by simp)).stronglyMeasurable
      (inv_ne_zero hr.ne') (by norm_num) (by norm_num)]
  simp only [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hr d),
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (pow_pos hr d).le,
    ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, ← ofReal_norm,
    ENNReal.toReal_ofReal (inv_pos.mpr hr).le, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  field_simp
  rw [Real.sq_sqrt (pow_pos hr d).le]
  ring

open EllipticPdes.Extension EllipticPdes.Campanato.Haar

/-- Local reproduction at scale R gives the boundary decay estimate.
The input u can be a cut-off of the oscillation about a constant c.
Only reproduction near the upper half-ball is used. -/
theorem reproduced_decay {n : ℕ} {j : Fin (n + 1)}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x j = 0)
    {u ρ w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu : MemLp u 2 volume)
    (hs : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ)
    {r R s c : ℝ} (hr : 0 < r) (hR : r ≤ R) (hp : |s| = 1) (hz : s * w x = w x)
    (hrep : ∀ y ∈ ball x R, 0 ≤ y j → w =ᶠ[𝓝 y] fun z =>
      c + (R ^ (n + 1))⁻¹ * (u ⋆[multR, volume] (fun t => ρ (R⁻¹ • t))) z) :
    let v := signedExt j s w
    let M := (eLpNorm u 2 volume).toReal * (eLpNorm (fderiv ℝ ρ) 2 volume).toReal
    (∫ y in ball x r, (v y - ballAverage v x r) ^ 2) ≤
      2 * (M / (R * Real.sqrt (R ^ (n + 1)))) ^ 2 *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) * r ^ (n + 1 + 2) := by
  have hpos := hr.trans_le hR
  let K := fun t : EuclideanSpace ℝ (Fin (n + 1)) => ρ (R⁻¹ • t)
  have ht : ContDiff ℝ 1 K := hs.comp
    (show ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin (n + 1)) => R⁻¹ • y) by fun_prop)
  have hd (y) := ((hc.comp_smul (inv_ne_zero hpos.ne')).hasFDerivAt_convolution_right
    (L := multR) (hu.locallyIntegrable (by norm_num)) ht y).differentiableAt.const_mul
      (R ^ (n + 1))⁻¹
  intro v M
  simpa only [finrank_euclideanSpace_fin] using reflected_decay hx hr hR
    (L := M / (R * Real.sqrt (R ^ (n + 1)))) (by unfold M; positivity) hp hz
    (fun y hy ha => ((hd y).const_add c).congr_of_eventuallyEq (hrep y hy ha))
    (fun y hy ha => by
      rw [(hrep y hy ha).fderiv_eq, fderiv_const_add]
      exact scaled_convolution_slope hu hs hc hpos y)

end EllipticPdes.Regularity
