/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.RadialAverage

/-! # Cancellation against the Poisson Hessian away from the data -/

@[expose] public section
noncomputable section
open MeasureTheory Metric EllipticPdes.Sobolev EllipticPdes.Classical
namespace EllipticPdes.Regularity
open WholeSpace
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A mean-zero test on a small ball gains a factor r/R when the
Poisson datum vanishes on the concentric ball of radius 4R. -/
theorem poisson_atom (i j : Fin d) :
    ∃ (S : EucL2 d →L[ℝ] EucL2 d) (C : ℝ), ‖S‖ ≤ 1 ∧ 0 ≤ C ∧
      (∀ (f : EucL2 d) (φ : E → ℝ), IsTestFn Set.univ φ →
        -(∫ x, S f x * laplacianSum φ x) = ∫ x, f x * partialD i (partialD j φ) x) ∧
      ∀ (f : EucL2 d) {x : E} {r R : ℝ}, 0 < r → r ≤ R →
      (∀ᵐ y ∂volume.restrict (ball x (4 * R)), f y = 0) →
      ∀ b : E → ℝ, IntegrableOn b (ball x r) → (∫ y in ball x r, b y) = 0 →
      |∫ y in ball x r, S f y * b y| ≤
        ‖f‖ * C / (R * Real.sqrt (R ^ d)) * r * ∫ y in ball x r, |b y| := by
  obtain ⟨S, hn, he⟩ := negative_poisson_l2 i j
  obtain ⟨C, hc, hs⟩ := harmonic_slope d
  refine ⟨S, C, hn, hc, he, ?_⟩
  intro f x r R hr hR hf b hb hz
  have hp := hr.trans_le hR
  obtain ⟨w, hw, hd, hg⟩ := hs (Lp.memLp (S f)) (measurableSet_ball (x := x) (ε := r)) hp
    (by
      intro z hzx ψ hψ
      apply neg_eq_zero.mp
      rw [show -(∫ y, S f y * laplacianSum ψ y) = _ from
        he f ψ ⟨hψ.1, hψ.2.1, Set.subset_univ _⟩]
      apply integral_eq_zero_of_ae
      filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hf] with y hy
      by_cases h : partialD i (partialD j ψ) y = 0
      · exact mul_eq_zero_of_right _ h
      have hm := ((hψ.partialD j).partialD i).2.2 (subset_tsupport _ h)
      rw [hy (mem_ball.mpr (lt_of_le_of_lt (dist_triangle y z x)
        (by linarith [mem_ball.mp hm, mem_ball.mp hzx]))), zero_mul, Pi.zero_apply])
  let B := ‖f‖ * C / (R * Real.sqrt (R ^ d))
  have hB : 0 ≤ B := by unfold B; positivity
  have hl : ∀ y ∈ ball x r, |w y - w x| ≤ B * r := by
    intro y hy
    have hn' : ‖S f‖ ≤ ‖f‖ := (S.le_opNorm f).trans (by
      simpa using mul_le_mul_of_nonneg_right hn (norm_nonneg f))
    have h := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd.differentiable (by simp) z) (fun z _ => hg z) (mem_ball_self hr) hy
    rw [Real.norm_eq_abs, ← dist_eq_norm, ← Lp.norm_def] at h
    exact h.trans (mul_le_mul (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hn' hc) (by positivity)) (mem_ball.mp hy).le dist_nonneg hB)
  have hi : IntegrableOn (fun y => (S f y - w x) * b y) (ball x r) :=
    Integrable.mono' (hb.abs.const_mul (B * r))
      (((Lp.aestronglyMeasurable (S f)).restrict.sub aestronglyMeasurable_const).mul
        hb.aestronglyMeasurable) (by
      filter_upwards [hw, ae_restrict_mem measurableSet_ball] with y hy hm
      rw [Real.norm_eq_abs, abs_mul, ← hy]
      exact mul_le_mul_of_nonneg_right (hl y hm) (abs_nonneg _))
  have heq := integral_add hi (hb.const_mul (w x))
  simp only [sub_mul, sub_add_cancel, integral_const_mul, hz, mul_zero, add_zero] at heq
  rw [heq, ← integral_const_mul]
  simp only [← sub_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae hi.abs (hb.abs.const_mul _)
  filter_upwards [hw, ae_restrict_mem measurableSet_ball] with y hy hm
  rw [abs_mul, ← hy]
  exact mul_le_mul_of_nonneg_right (hl y hm) (abs_nonneg _)

/-- On a selected cell, replace the input by its signed mean. The
constant part has controlled quadratic energy and the remainder is
an admissible mean-zero test for the off-support estimate. -/
theorem split_cell {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : 0 < μ.real s) {f : X → ℝ} (hf : IntegrableOn f s μ)
    {M : ℝ} (hm : (∫ x in s, |f x| ∂μ) ≤ M * μ.real s) :
    ∃ c : ℝ, |c| ≤ M ∧ (∫ _ in s, c ^ 2 ∂μ) ≤ M * (∫ x in s, |f x| ∂μ) ∧
      IntegrableOn (fun x => f x - c) s μ ∧ (∫ x in s, f x - c ∂μ) = 0 ∧
      (∫ x in s, |f x - c| ∂μ) ≤ 2 * (∫ x in s, |f x| ∂μ) := by
  let c := (∫ x in s, f x ∂μ) / μ.real s
  have he : c * μ.real s = ∫ x in s, f x ∂μ := div_mul_cancel₀ _ hs.ne'
  have hb : |c| * μ.real s ≤ ∫ x in s, |f x| ∂μ := by
    simpa only [← he, abs_mul, abs_of_pos hs] using
      (abs_integral_le_integral_abs (μ := μ.restrict s) (f := f))
  have hc := le_of_mul_le_mul_right (hb.trans hm) hs
  have ht : μ s ≠ ⊤ := by
    intro h
    simp [Measure.real, h] at hs
  have hi : IntegrableOn (fun _ => c) s μ := integrableOn_const ht
  refine ⟨c, hc, ?_, hf.sub hi, ?_, ?_⟩
  · rw [setIntegral_const, smul_eq_mul, ← sq_abs]
    calc
      _ = |c| * (|c| * μ.real s) := by ring
      _ ≤ M * (∫ x in s, |f x| ∂μ) :=
        mul_le_mul hc hb (by positivity) ((abs_nonneg c).trans hc)
  · rw [integral_sub hf hi, setIntegral_const, smul_eq_mul, mul_comm, he, sub_self]
  · refine (integral_mono (hf.sub hi).abs (hf.abs.add hi.abs)
      (fun x => abs_sub _ _)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hf.abs hi.abs, setIntegral_const, smul_eq_mul, mul_comm]
    linarith

end EllipticPdes.Regularity
