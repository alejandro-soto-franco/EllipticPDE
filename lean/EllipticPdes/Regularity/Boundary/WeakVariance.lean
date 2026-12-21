/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.TangentialLimit
public import EllipticPdes.Regularity.Boundary.HessianIteration

/-! # Oscillation of weak tangential Hessian entries -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticPdes.Sobolev Metric
open scoped Topology RealInnerProductSpace NNReal ENNReal
open Set Filter EllipticPdes.Extension EllipticPdes.Classical
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- Test weak convergence against the centred limit. The comparison
constant may depend on the approximant and need never converge. -/
theorem weak_variance_bound {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {q : ℕ → X → ℝ} {z : X → ℝ} {B : ℝ}
    (hz : MemLp z 2 μ) (hq : ∀ n, MemLp (q n) 2 μ)
    (hw : ∀ p : X → ℝ, MemLp p 2 μ →
      Tendsto (fun n => ∫ x, q n x * p x ∂μ) atTop (𝓝 (∫ x, z x * p x ∂μ)))
    (hb : ∀ᶠ n in atTop, ∃ c : ℝ, (∫ x, (q n x - c)^2 ∂μ) ≤ B) :
    (∫ x, (z x - average μ z)^2 ∂μ) ≤ B := by
  let m := average μ z
  let w := fun x => z x - m
  have hm : MemLp w 2 μ := hz.sub (memLp_const m)
  have h0 : ∫ x, w x ∂μ = 0 := integral_sub_average μ z
  have shift {f : X → ℝ} (hf : MemLp f 2 μ) (c : ℝ) :
      (∫ x, f x * w x ∂μ) = ∫ x, (f x - c) * w x ∂μ := by
    simp_rw [sub_mul]
    rw [integral_sub (show Integrable (fun x => f x * w x) μ from hf.integrable_mul hm) ((hm.integrable (by norm_num)).const_mul c),
      integral_const_mul,h0,mul_zero,sub_zero]
  have h := hw w hm
  rw [shift hz m] at h
  change Tendsto _ _ (𝓝 (∫ x, w x * w x ∂μ)) at h
  simp only [← sq] at h
  let I := ∫ x, w x ^ 2 ∂μ
  have hi : I ≤ (B + I) / 2 := by
    apply le_of_tendsto h
    filter_upwards [hb] with n hn
    obtain ⟨c,hc⟩ := hn
    rw [shift (hq n) c]
    have hs : MemLp (fun x => q n x - c) 2 μ := (hq n).sub (memLp_const c)
    refine le_trans ?_ (div_le_div_of_nonneg_right (add_le_add_left hc I) (by norm_num : (0:ℝ) ≤ 2))
    unfold I
    rw [← integral_add hs.integrable_sq hm.integrable_sq, ← integral_div]
    apply integral_mono (hs.integrable_mul hm) ((hs.integrable_sq.add hm.integrable_sq).div_const 2)
    intro x
    dsimp
    nlinarith [sq_nonneg (q n x - c - w x)]
  change I ≤ B
  linarith

/-- Common scales for weak Hessian entries over any family of charts
with the indicated comparison constants and outer energy bound. -/
theorem uniform_tangential_variance {ρ C L K β : ℝ} (hρ : 0 < ρ)
    (hc : 0 ≤ C) (hl : 0 ≤ L) (hk : 0 ≤ K) (hβ : 0 < β) (hβ1 : β < 1) (R : ℝ) :
    ∃ a s M : ℝ, 0 < a ∧ 4*a ≤ 1 ∧ 0 < s ∧ s ≤ ρ ∧ 0 ≤ M ∧
    ∀ (Q : FluxL2 d) (k : Fin d),
      HessianComparison (𝓝 0) (quotientGradient Q k) ρ C L K β →
      (∀ h : ℝ, |h| < ρ → ∀ i, (∫ x in halfBall d ρ, (diffQuot k.succ h (Q i) x)^2) ≤ R^2) →
      ∀ i, ∃ z : EucL2 (d+1), ‖z‖ ≤ |R| ∧
        (∀ φ, IsTestFn (halfBall d ρ) φ →
          (∫ x, Q i x * partialD k.succ φ x) = - ∫ x, z x * φ x) ∧
        ∀ n : ℕ, let V := halfBall d (s*a^n)
                 (∫ x in V, (z x - average (volume.restrict V) (⇑z))^2) ≤
                   volume.real (ball (0 : E) (s*a^(n+1))) * (M*(a^β)^n)^2 := by
  obtain ⟨a,s,M,ha,h4,hs,hsρ,hm,hdec⟩ :=
    uniform_hessian_scales (d := d) (𝓝 (0 : ℝ)) hρ hc hl hk hβ hβ1 (2*R^2)
  refine ⟨a,s,M,ha,h4,hs,hsρ,hm,?_⟩
  intro Q k hcomp hb i
  obtain ⟨z,hz,⟨δ,ht,hw⟩,hd⟩ := local_quotient_limit_with_tests
    (measurableSet_halfBall d ρ) hρ (fun h hh => hb h hh i)
  refine ⟨z,hz,hd,?_⟩
  intro n
  let V := halfBall d (s*a^n)
  have hV := measurableSet_halfBall d (s*a^n)
  have hsub : V ⊆ halfBall d ρ := inter_subset_inter_left _ (ball_subset_ball
    ((mul_le_of_le_one_right hs.le (pow_le_one₀ ha.le (by linarith : a ≤ 1))).trans hsρ))
  have : IsFiniteMeasure (volume.restrict V) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top⟩
  apply weak_variance_bound ((Lp.memLp z).restrict V)
    (fun m => (Lp.memLp (diffQuot k.succ (δ m) (Q i))).restrict V) (hw V hsub hV)
  have ho : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ j,
      (∫ y in ball 0 ρ, (reflectedGradient (quotientGradient Q k h) j y)^2) ≤ 2*R^2 := by
    filter_upwards [ball_mem_nhds (0:ℝ) hρ] with h hh j
    rw [reflected_ball_energy]
    exact mul_le_mul_of_nonneg_left (hb h (by simpa [mem_ball,Real.dist_eq] using hh) j)
      (by norm_num)
  filter_upwards [ht.eventually (hdec _ hcomp ho n)] with m hm'
  let H := quotientGradient Q k (δ m)
  let v := reflectedGradient H i
  let c := EllipticPdes.Campanato.Haar.ballAverage v 0 (s*a^n)
  refine ⟨c, le_trans ?_ (hm' i).1⟩
  have hv : MemLp (fun x => v x - c) 2 (volume.restrict (ball 0 (s*a^n))) :=
    ((reflectedGradient_mem H i).restrict _).sub (memLp_const _)
  refine le_trans ?_ (setIntegral_mono_set hv.integrable_sq
    (Eventually.of_forall fun x => sq_nonneg _) (show V ⊆ ball 0 (s*a^n) from
      Set.inter_subset_left).eventuallyLE)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hV] with x hx
  have he : v x = H i x := ite_eq_left (le_of_lt hx.2)
  exact congrArg (fun y : ℝ => (y - c)^2) he.symm

/-- Restriction to intermediate radii preserves the rate. The constant
on each half-ball is the mean on its next larger geometric scale. -/
theorem half_ball_rate (z : EucL2 (d+1)) {s a M β : ℝ} (hβ : 0 < β) (hs : 0 < s)
    (ha : 0 < a) (ha1 : a < 1) (hm : 0 ≤ M)
    (he : ∀ n : ℕ, let V := halfBall d (s*a^n)
                   (∫ x in V, (z x - average (volume.restrict V) (⇑z))^2) ≤
                     volume.real (ball (0 : E) (s*a^(n+1))) * (M*(a^β)^n)^2) :
    ∀ r : ℝ, 0 < r → r ≤ s → ∃ c : ℝ,
      (∫ x in halfBall d r, (z x - c)^2) ≤
        volume.real (ball (0 : E) r) * (M / a^β * (r/s)^β)^2 := by
  intro r hr hrs
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near_of_lt_one (div_pos hr hs)
    ((div_le_one hs).mpr hrs) ha ha1
  have hlow : s * a^(n+1) ≤ r := by rw [mul_comm]; exact ((lt_div_iff₀ hs).mp hl).le
  have hhigh : r ≤ s * a^n := by rw [mul_comm]; exact (div_le_iff₀ hs).mp hu
  have hvol : volume.real (ball (0 : E) (s * a^(n+1))) ≤ volume.real (ball (0 : E) r) :=
    measureReal_mono (ball_subset_ball hlow) measure_ball_lt_top.ne
  have hb := (he n).trans (mul_le_mul_of_nonneg_right hvol (sq_nonneg _))
  have hrate := Real.rpow_le_rpow (by positivity) hl.le hβ.le
  rw [← Real.rpow_natCast_mul ha.le, mul_comm, Real.rpow_mul_natCast ha.le,
    pow_succ] at hrate
  let V := halfBall d (s*a^n)
  let c := average (volume.restrict V) (⇑z)
  have : IsFiniteMeasure (volume.restrict V) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top⟩
  have hi : MemLp (fun x => z x - c) 2 (volume.restrict V) :=
    ((Lp.memLp z).restrict _).sub (memLp_const c)
  have hsub : halfBall d r ⊆ V := inter_subset_inter_left _ (ball_subset_ball hhigh)
  refine ⟨c, (setIntegral_mono_set hi.integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE).trans (hb.trans ?_)⟩
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply pow_le_pow_left₀ (by positivity) _ 2
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < a^β), mul_assoc]
  exact mul_le_mul_of_nonneg_left hrate hm

end EllipticPdes.Regularity
