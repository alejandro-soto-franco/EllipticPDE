/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.GradientDecay

/-! # Joint control of means and squared oscillations -/

@[expose] public section
noncomputable section
open MeasureTheory Metric EllipticPdes.Campanato.Haar
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- Changing the reference constant adds exactly the squared shift
times the volume. -/
theorem ball_variance {v : E → ℝ} (hv : MemLp v 2 volume) (x : E) (r c : ℝ) :
    (∫ y in ball x r, (v y - c)^2) =
      (∫ y in ball x r, (v y - ballAverage v x r)^2) +
        volume.real (ball x r) * (ballAverage v x r - c)^2 := by
  let μ := volume.restrict (ball x r)
  let m := ballAverage v x r
  have h : MemLp (fun y => v y - m) 2 μ := (hv.restrict _).sub (memLp_const m)
  have hz : ∫ y, v y - m ∂μ = 0 := integral_sub_average μ v
  have hi := (h.integrable (by norm_num)).const_mul (2 * (m - c))
  have he (y) : (v y - c)^2 =
      ((v y - m)^2 + 2 * (m - c) * (v y - m)) + (m - c)^2 := by ring
  simp_rw [he]
  have ha : Integrable (fun y => (v y - m)^2 + 2 * (m - c) * (v y - m)) μ :=
    h.integrable_sq.add hi
  rw [integral_add ha (integrable_const (μ := μ) _), integral_add h.integrable_sq hi,
    integral_const_mul, hz, mul_zero, add_zero, setIntegral_const, smul_eq_mul]

/-- Only the outer oscillation is needed to estimate a change of mean. -/
theorem mean_change {v : E → ℝ} (hv : MemLp v 2 volume) (x : E)
    {r R M : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hm : 0 ≤ M)
    (he : (∫ y in ball x R, (v y - ballAverage v x R)^2) ≤
      volume.real (ball x r) * M^2) :
    |ballAverage v x r - ballAverage v x R| ≤ M := by
  have hi : MemLp (fun y => v y - ballAverage v x R) 2 (volume.restrict (ball x R)) :=
    (hv.restrict _).sub (memLp_const _)
  have h := (setIntegral_mono_set hi.integrable_sq
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (ball_subset_ball hrR).eventuallyLE).trans he
  change (∫ y in ball x r, (v y - ballAverage v x R)^2) ≤ _ at h
  rw [ball_variance hv] at h
  have hp : 0 < volume.real (ball x r) := by
    rw [measureReal_ball_rpow x hr]
    exact mul_pos (by positivity) unitBallVolume_pos
  have hsq := le_of_mul_le_mul_left
    (le_trans (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)) h) hp
  exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg hm)

/-- Simultaneous induction for a family of components. At scale n the
oscillation bound is measured against the volume at scale n+1.
The mean bound is the sum of a geometric series. -/
theorem uniform_mean_iteration {ι : Type*} (v : ι → E → ℝ)
    (hv : ∀ i, MemLp (v i) 2 volume) (x : E) (r : ℕ → ℝ)
    (hr : ∀ n, 0 < r n) (hs : ∀ n, r (n+1) ≤ r n)
    {A M q : ℝ} (hm : 0 ≤ M) (hq : 0 ≤ q) (hlt : q < 1)
    (ha : ∀ i, |ballAverage (v i) x (r 0)| ≤ A) :
    let V := fun n => volume.real (ball x (r n))
    let D := fun i n => ∫ y in ball x (r n), (v i y - ballAverage (v i) x (r n))^2
    let B := A + M / (1 - q)
    (∀ i, D i 0 ≤ V 1 * M^2) →
    (∀ n : ℕ, (∀ i, D i n ≤ V (n+1) * (M * q^n)^2) →
      (∀ i, (∫ y in ball x (r n), (v i y)^2) ≤ V (n+1) * (M * q^n)^2 + V n * B^2) →
      ∀ i, D i (n+1) ≤ V (n+2) * (M * q^(n+1))^2) →
    ∀ n : ℕ, ∀ i, D i n ≤ V (n+1) * (M * q^n)^2 ∧
      |ballAverage (v i) x (r n)| ≤ B := by
  intro V D B hbase hstep
  let L := M / (1 - q)
  have hl : 0 ≤ L := div_nonneg hm (sub_nonneg.mpr hlt.le)
  have he : L * (1 - q) = M := div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
  have aux (n : ℕ) : ∀ i, D i n ≤ V (n+1) * (M * q^n)^2 ∧
      |ballAverage (v i) x (r n)| ≤ B - L * q^n := by
    induction n with
    | zero =>
      intro i
      exact ⟨by simpa using hbase i, by simpa [B, L] using ha i⟩
    | succ n ih =>
      have hen (i) : (∫ y in ball x (r n), (v i y)^2) ≤
          V (n+1) * (M * q^n)^2 + V n * B^2 := by
        have h := ball_variance (hv i) x (r n) 0
        simp only [sub_zero] at h
        rw [h]
        apply add_le_add (ih i).1
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        exact sq_le_sq.mpr ((ih i).2.trans ((sub_le_self _ (by positivity)).trans (le_abs_self B)))
      intro i
      refine ⟨hstep n (fun j => (ih j).1) hen i, ?_⟩
      have h := mean_change (hv i) x (hr (n+1)) (hs n) (by positivity) (ih i).1
      have ht := abs_sub_abs_le_abs_sub (ballAverage (v i) x (r (n+1))) (ballAverage (v i) x (r n))
      rw [pow_succ]
      linarith [(ih i).2, congrArg (fun a => a * q^n) he]
  exact fun n i => ⟨(aux n i).1, (aux n i).2.trans (sub_le_self _ (by positivity))⟩

open EllipticPdes.Extension

/-- The reflected component retains its value on the upper half-ball. -/
def reflectedGradient (Q : FluxL2 d) (i : Fin (d+1)) :=
  signedExt 0 (-reflectSign 0 i) (Q i)

theorem reflectedGradient_mem (Q : FluxL2 d) (i : Fin (d+1)) :
    MemLp (reflectedGradient Q i) 2 volume := by
  have hs : |-reflectSign (0 : Fin (d+1)) i| = 1 := by rw [abs_neg, abs_reflectSign]
  exact (Lp.memLp (reflectedL2 0 hs (Q i))).ae_eq (reflectedL2_ae 0 hs _)

/-- Control the chart energy relative to any constant gradient. -/
theorem half_shift_energy (Q : FluxL2 d) (b : Fin (d+1) → ℝ) {r B : ℝ}
    (h : ∀ i, (∫ y in ball 0 r, (reflectedGradient Q i y - b i)^2) ≤ B) :
    (∫ y in halfBall d r, (∑ i, |Q i y - b i|)^2) ≤ (d+1 : ℝ)^2 * B := by
  let v := reflectedGradient Q
  have hi (i) : IntegrableOn (fun y => (v i y - b i)^2) (ball 0 r) volume :=
    by
      have hm : MemLp (fun y => v i y - b i) 2 (volume.restrict (ball 0 r)) :=
        ((reflectedGradient_mem Q i).restrict _).sub (memLp_const _)
      exact hm.integrable_sq
  have hs : IntegrableOn (fun y => ∑ i, (v i y - b i)^2) (ball 0 r) volume :=
    integrable_finsetSum _ fun i _ => hi i
  have ht := hs.const_mul (d+1 : ℝ)
  have hm := setIntegral_mono_set ht
    (Filter.Eventually.of_forall fun _ => by positivity)
    (show halfBall d r ⊆ ball 0 r from Set.inter_subset_left).eventuallyLE
  refine le_trans ?_ (hm.trans ?_)
  · apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (ht.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl))
    filter_upwards [ae_restrict_mem (measurableSet_halfBall d r)] with y hy
    have he (i) : v i y = Q i y := ite_eq_left (le_of_lt hy.2)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one, sq_abs, he] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => |Q i y - b i|)
  · rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i), sq, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun i _ => h i

/-- Recover the energy appearing in the chart error from the reflected
component energies. -/
theorem half_energy (Q : FluxL2 d) {r B : ℝ}
    (h : ∀ i, (∫ y in ball 0 r, (reflectedGradient Q i y)^2) ≤ B) :
    (∫ y in halfBall d r, (∑ i, |Q i y|)^2) ≤ (d+1 : ℝ)^2 * B := by
  simpa only [sub_zero] using half_shift_energy Q (fun _ => 0) (r := r) (B := B)
    (by simpa only [sub_zero] using h)

/-- Close the coupled induction once the comparison estimate maps
the scalar energy and oscillation bounds into the next scale. -/
theorem gradient_iteration (Q : FluxL2 d) (r : ℕ → ℝ)
    (hr : ∀ n, 0 < r n) (hs : ∀ n, r (n+1) ≤ r n)
    {A M q : ℝ} (hm : 0 ≤ M) (hq : 0 ≤ q) (hlt : q < 1)
    (ha : ∀ i, |ballAverage (reflectedGradient Q i) 0 (r 0)| ≤ A) :
    let V := fun n => volume.real (ball (0 : E) (r n))
    let D := fun n : ℕ => V (n+1) * (M * q^n)^2
    let B := A + M / (1-q)
    (∀ i, gradientExcess Q i (r 0) ≤ D 0) →
    (∀ n, (∫ y in halfBall d (r n), (∑ i, |Q i y|)^2) ≤
      (d+1 : ℝ)^2 * (D n + V n * B^2) →
      ∀ i, gradientExcess Q i (r n) ≤ D n → gradientExcess Q i (r (n+1)) ≤ D (n+1)) →
    ∀ n i, gradientExcess Q i (r n) ≤ D n ∧
      |ballAverage (reflectedGradient Q i) 0 (r n)| ≤ B := by
  intro V D B hb hstep
  apply uniform_mean_iteration _ (reflectedGradient_mem Q) 0 r hr hs hm hq hlt ha
  · simpa [D, gradientExcess, reflectedGradient, V] using hb
  · intro n hn he i
    exact hstep n (half_energy Q he) i (hn i)

end EllipticPdes.Regularity
