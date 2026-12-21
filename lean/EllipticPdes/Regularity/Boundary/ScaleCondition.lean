/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.MeanIteration

/-! # A single smallness inequality for geometric boundary scales -/

@[expose] public section
noncomputable section
namespace EllipticPdes.Regularity

/-- Here τ is the volume ratio and κ is the harmonic decay factor.
The forcing input F is its squared L² norm divided by the outer volume,
or any uniform upper bound for that quantity. -/
theorem scale_condition {τ κ C N L M B F r₀ q : ℝ} (ht : 0 ≤ τ) (hk : 0 ≤ κ)
    (hc : 0 ≤ C) (hn : 0 ≤ N) (hf : 0 ≤ F) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (n : ℕ) {r V Z : ℝ} (hr : 0 ≤ r) (hs : r ≤ r₀ * q^n) (hv : 0 ≤ V)
    (hz : Z^2 ≤ V * F) :
    let J := τ * M^2
    let P := 8 * F + 2 * N^3 * L^2 * (J + B^2)
    let D := τ * V * (M * q^n)^2
    let H := N^2 * (D + V * B^2)
    let W := 2 * r * Z + Real.sqrt (N * (L * r)^2 * H)
    8 * r₀^2 * P + 2 * (C * (8 * r₀^2 * P + 2 * J) * κ) ≤ τ * J * q^2 →
    8 * W^2 + 2 * (C * (8 * W^2 + 2 * D) * κ) ≤ τ * (τ * V) * (M * q^(n+1))^2 := by
  intro J P D H W hb
  have hj : 0 ≤ J := by unfold J; positivity
  have hp : 0 ≤ P := by unfold P; positivity
  have hd : D ≤ V * J := by
    have h : (q^n)^2 ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ hq hq')
    calc
      D = V * J * (q^n)^2 := by unfold D J; ring
      _ ≤ V * J := mul_le_of_le_one_right (by positivity) h
  have hH : 0 ≤ H := by unfold H D; positivity
  have hw : W^2 ≤ V * (q^n)^2 * (r₀^2 * P) := by
    have ha : (2 * r * Z)^2 ≤ 4 * r^2 * (V * F) := by
      rw [mul_pow, mul_pow]
      norm_num
      gcongr
    have hb' : (Real.sqrt (N * (L * r)^2 * H))^2 ≤
        N * (L * r)^2 * (N^2 * (V * J + V * B^2)) := by
      rw [Real.sq_sqrt (by positivity)]
      unfold H
      gcongr
    calc
      W^2 ≤ 2 * (2 * r * Z)^2 + 2 * (Real.sqrt (N * (L * r)^2 * H))^2 := by
        unfold W
        linarith only [sq_nonneg (2 * r * Z - Real.sqrt (N * (L * r)^2 * H))]
      _ ≤ V * r^2 * P := by unfold P; linarith only [ha, hb']
      _ ≤ V * (r₀ * q^n)^2 * P := by gcongr
      _ = _ := by ring
  calc
    _ ≤ 8 * (V * (q^n)^2 * (r₀^2 * P)) +
        2 * (C * (8 * (V * (q^n)^2 * (r₀^2 * P)) + 2 * D) * κ) := by gcongr
    _ = V * (q^n)^2 * (8 * r₀^2 * P + 2 * (C * (8 * r₀^2 * P + 2 * J) * κ)) := by
      unfold D J
      ring
    _ ≤ V * (q^n)^2 * (τ * J * q^2) := by gcongr
    _ = _ := by unfold J; rw [pow_succ]; ring

open MeasureTheory Metric EllipticPdes.Campanato.Haar

/-- Specialise the scalar estimate to the radii and volume factors
of the chart iteration. The input Z is the local forcing norm. -/
theorem geometric_scale_condition (d : ℕ) {C L M B F q a : ℝ} (hc : 0 ≤ C)
    (hf : 0 ≤ F) (ha : 0 < a) (haq : a ≤ q) (hq : q ≤ 1)
    (R Z : ℕ → ℝ) (hr : ∀ n, 0 < R n) (hs : ∀ n, R (n+1) = a * R n) :
    let r := fun n => 4 * R n
    let V := fun n => volume.real (ball (0 : EuclideanSpace ℝ (Fin (d+1))) (r n))
    let N := (d+1 : ℝ)
    let τ := a ^ (d+1)
    let κ := (4*a) ^ (d+1+2)
    let J := τ * M^2
    let P := 8 * F + 2 * N^3 * L^2 * (J + B^2)
    let D := fun n : ℕ => V (n+1) * (M * q^n)^2
    (∀ n, Z n ^ 2 ≤ V n * F) →
    8 * r 0 ^ 2 * P + 2 * (C * (8 * r 0 ^ 2 * P + 2 * J) * κ) ≤ τ * J * q^2 →
    ∀ n, let H := N^2 * (D n + V n * B^2)
         let W := 2 * r n * Z n + Real.sqrt (N * (L * r n)^2 * H)
         8 * W^2 + 2 * (C * (8 * W^2 + 2 * D n) *
           (r (n+1) / R n) ^ (d+1+2)) ≤ D (n+1) := by
  intro r V N τ κ J P D hz hb n
  have hp (k) : 0 < r k := mul_pos (by norm_num) (hr k)
  have he (k) : r (k+1) = a * r k := by unfold r; rw [hs]; ring
  have hv (k) : V (k+1) = τ * V k := by
    unfold V τ
    rw [measureReal_ball _ (hp _), measureReal_ball _ (hp _), he, mul_pow,
      finrank_euclideanSpace_fin]
    ring
  have hl (k) : r k ≤ r 0 * q^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [he, pow_succ, ← mul_assoc (r 0), mul_comm a (r k)]
      exact mul_le_mul ih haq ha.le ((hp k).le.trans ih)
  have heq : r (n+1) / R n = 4 * a := by
    unfold r
    rw [hs, ← mul_assoc, mul_div_cancel_right₀ _ (hr n).ne']
  dsimp only [D]
  rw [hv (n+1), hv n, heq]
  exact scale_condition (τ := τ) (κ := κ) (N := N) (L := L) (B := B) (M := M)
    (by unfold τ; positivity) (by unfold κ; positivity) hc (by unfold N; positivity)
    hf (ha.le.trans haq) hq n (hp n).le (hl n) ENNReal.toReal_nonneg (hz n) hb

/-- A pointwise bound on the flattened forcing gives the volume
normalisation in the geometric estimate without a radius loss. -/
theorem forcing_energy_bound {d : ℕ} {r F : ℝ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf : MemLp ((halfBall d r).indicator f) 2 volume)
    (hb : ∀ᵐ x ∂volume.restrict (halfBall d r), |f x| ≤ F) :
    ‖hf.toLp _‖^2 ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin (d + 1))) r) * F^2 := by
  let U := ball (0 : EuclideanSpace ℝ (Fin (d + 1))) r
  rw [L2.norm_sq_eq_integral_sq, ← smul_eq_mul, ← setIntegral_const,
    ← integral_indicator measurableSet_ball]
  have hu : Integrable (U.indicator (fun _ => F^2)) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const measure_ball_lt_top.ne)
  apply integral_mono_ae (Lp.memLp _).integrable_sq hu
  filter_upwards [hf.coeFn_toLp, (ae_restrict_iff' (measurableSet_halfBall d r)).mp hb]
    with x he hx
  rw [he]
  by_cases h : x ∈ halfBall d r
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show x ∈ U from h.1)]
    exact sq_le_sq.mpr ((hx h).trans (le_abs_self _))
  · rw [Set.indicator_of_notMem h, zero_pow (by decide : 2 ≠ 0)]
    exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

open Filter Topology

/-- Choose the contraction first and the outer radius second. Taking
the initial mean bound equal to M makes the limiting mean bound 3M.
Both scales are independent of M, which can then absorb the initial
oscillation and the forcing. -/
theorem choose_scales_rate (d : ℕ) {C L ρ : ℝ} (hρ : 0 < ρ)
    {p : ℝ → Prop} (hp : ∀ᶠ a in 𝓝[>] (0 : ℝ), p a)
    (q : ℝ → ℝ) (hq : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      4 * C * 4 ^ (d + 1 + 2) * a^2 < (q a)^2) :
    ∃ a : ℝ, 0 < a ∧ 4 * a ≤ 1 ∧ p a ∧ ∃ s : ℝ, 0 < s ∧ s ≤ ρ ∧
    ∀ M : ℝ, let τ := a ^ (d + 1)
             let κ := (4 * a) ^ (d + 1 + 2)
             let J := τ * M^2
             let P := 8 * M^2 + 2 * (d + 1 : ℝ)^3 * L^2 * (J + (M + M / (1 - 1/2))^2)
             8 * s^2 * P + 2 * (C * (8 * s^2 * P + 2 * J) * κ) ≤
               τ * J * (q a)^2 := by
  let N := d + 1
  let f := fun a : ℝ => 4 * C * 4 ^ (N + 2) * a^2
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a,hpa,ha,ha',he⟩ := (hp.and (hpos.and
    ((eventually_lt_nhds (show (0 : ℝ) < 1/4 by norm_num)).filter_mono
      nhdsWithin_le_nhds |>.and hq))).exists
  change 0 < a at ha
  let τ := a^N
  let κ := (4*a)^(N+2)
  let P := 8 + 2 * (N : ℝ)^3 * L^2 * (τ + (1 + 1 / (1 - 1/2))^2)
  let g := fun s : ℝ => 8 * s^2 * P + 2 * (C * (8 * s^2 * P + 2 * τ) * κ)
  have hg : g 0 < τ * τ * (q a)^2 := by
    have hh : g 0 = τ * τ * f a := by
      unfold g τ κ f
      rw [mul_pow, pow_add a]
      ring
    rw [hh]
    exact mul_lt_mul_of_pos_left he (by unfold τ; positivity)
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), g s < τ * τ * (q a)^2 := by
    have hcg : Continuous g := by unfold g; fun_prop
    exact hcg.continuousWithinAt.eventually (gt_mem_nhds hg)
  obtain ⟨s,hs,hs',hb⟩ := (hpos.and
    ((eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds |>.and hsmall)).exists
  refine ⟨a,ha,by linarith,hpa,s,hs,hs'.le,?_⟩
  intro M
  have ht := mul_le_mul_of_nonneg_right hb.le (sq_nonneg M)
  unfold g P τ κ N at ht
  push_cast at ht
  dsimp only
  convert ht using 1 <;> ring

/-- Fixed contraction for the gradient iteration. -/
theorem choose_scales_with (d : ℕ) {C L ρ : ℝ} (hρ : 0 < ρ)
    {p : ℝ → Prop} (hp : ∀ᶠ a in 𝓝[>] (0 : ℝ), p a) :
    ∃ a : ℝ, 0 < a ∧ 4 * a ≤ 1 ∧ p a ∧ ∃ s : ℝ, 0 < s ∧ s ≤ ρ ∧
    ∀ M : ℝ, let τ := a ^ (d + 1)
             let κ := (4 * a) ^ (d + 1 + 2)
             let J := τ * M^2
             let P := 8 * M^2 + 2 * (d + 1 : ℝ)^3 * L^2 * (J + (M + M / (1 - 1/2))^2)
             8 * s^2 * P + 2 * (C * (8 * s^2 * P + 2 * J) * κ) ≤
               τ * J * (1/2)^2 := by
  apply choose_scales_rate d (C := C) (L := L) hρ (q := fun _ => 1/2) hp
  have hc : Continuous (fun a : ℝ => 4 * C * 4 ^ (d + 1 + 2) * a^2) := by fun_prop
  exact hc.continuousWithinAt.eventually (gt_mem_nhds (by norm_num))

/-- The unconstrained choice for the first gradient iteration. -/
theorem choose_scales (d : ℕ) {C L ρ : ℝ} (hρ : 0 < ρ) :
    ∃ a : ℝ, 0 < a ∧ 4 * a ≤ 1 ∧ ∃ s : ℝ, 0 < s ∧ s ≤ ρ ∧
    ∀ M : ℝ, let τ := a ^ (d + 1)
             let κ := (4 * a) ^ (d + 1 + 2)
             let J := τ * M^2
             let P := 8 * M^2 + 2 * (d + 1 : ℝ)^3 * L^2 * (J + (M + M / (1 - 1/2))^2)
             8 * s^2 * P + 2 * (C * (8 * s^2 * P + 2 * J) * κ) ≤
               τ * J * (1/2)^2 := by
  obtain ⟨a,ha,h4,_,h⟩ := choose_scales_with d (C := C) (L := L) hρ
    (p := fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
  exact ⟨a,ha,h4,h⟩

end EllipticPdes.Regularity
