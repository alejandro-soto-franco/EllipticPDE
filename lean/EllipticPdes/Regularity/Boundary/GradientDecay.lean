/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.HessianLimit

/-! # Oscillation of the reflected gradient on a graph patch -/

@[expose] public section
noncomputable section
open MeasureTheory Metric EllipticPdes.Extension EllipticPdes.Sobolev
open EllipticPdes.Campanato.Haar
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- Squared oscillation of one component with the parity imposed by
the zero Dirichlet condition. -/
def gradientExcess (Q : FluxL2 d) (i : Fin (d + 1)) (r : ℝ) :=
  let v := signedExt 0 (-reflectSign 0 i) (Q i)
  ∫ y in ball 0 r, (v y - ballAverage v 0 r) ^ 2

theorem gradientExcess_le (Q P : FluxL2 d) (i : Fin (d + 1)) (r : ℝ) :
    gradientExcess Q i r ≤ 8 * ‖Q - P‖ ^ 2 + 2 * gradientExcess P i r := by
  have hs : |-reflectSign (0 : Fin (d+1)) i| = 1 := by rw [abs_neg, abs_reflectSign]
  let T := reflectedL2 (d := d) 0 hs
  let v := signedExt 0 (-reflectSign 0 i) (Q i)
  let w := signedExt 0 (-reflectSign 0 i) (P i)
  let μ : Measure E := volume.restrict (ball 0 r)
  have hv : MemLp v 2 volume := (Lp.memLp (T (Q i))).ae_eq (reflectedL2_ae 0 hs _)
  have hw : MemLp w 2 volume := (Lp.memLp (T (P i))).ae_eq (reflectedL2_ae 0 hs _)
  have he : (∫ x in ball 0 r, (v x - w x)^2) ≤ (2 * ‖Q - P‖)^2 := by
    have h := (reflectedL2_lipschitz (d := d) 0 hs).dist_le_mul (Q i) (P i)
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat] at h
    have hb : ‖T (Q i) - T (P i)‖ ≤ 2 * ‖Q - P‖ :=
      h.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (Q - P) i) (by norm_num))
    refine (setIntegral_le_integral (f := fun x => (v x - w x)^2)
      (hv.sub hw).integrable_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans ?_
    refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hb 2)
    rw [L2.norm_sq_eq_integral_sq]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (T (Q i)) (T (P i)), reflectedL2_ae 0 hs (Q i),
      reflectedL2_ae 0 hs (P i)] with x hx hy hz
    simp only [hx, Pi.sub_apply, T, hy, hz, v, w]
  let m := ballAverage v 0 r
  let c := ballAverage w 0 r
  have h : MemLp (fun y => v y - m) 2 μ := (hv.restrict _).sub (memLp_const m)
  have hw' : MemLp (fun y => w y - c) 2 μ := (hw.restrict _).sub (memLp_const c)
  have hz : ∫ y, v y - m ∂μ = 0 := integral_sub_average μ v
  have hi : Integrable (fun y => (v y - w y)^2) μ := ((hv.sub hw).restrict _).integrable_sq
  have hb : ∀ᵐ y ∂μ, (v y - m)^2 + 2 * (m - c) * (v y - m) ≤
      2 * (v y - w y)^2 + 2 * (w y - c)^2 :=
    Filter.Eventually.of_forall fun y => by
      nlinarith only [sq_nonneg (v y - w y - (w y - c)), sq_nonneg (m - c)]
  have ht := integral_mono_ae
    (h.integrable_sq.add ((h.integrable (by norm_num)).const_mul (2 * (m - c))))
    ((hi.const_mul 2).add (hw'.integrable_sq.const_mul 2)) hb
  simp only [Pi.add_apply] at ht
  rw [integral_add h.integrable_sq ((h.integrable (by norm_num)).const_mul _),
    integral_add (hi.const_mul _) (hw'.integrable_sq.const_mul _), integral_const_mul,
    hz, mul_zero, add_zero, integral_const_mul, integral_const_mul] at ht
  exact ht.trans (add_le_add_left (by linarith only [he] :
    2 * (∫ x in ball 0 r, (v x - w x)^2) ≤ 8 * ‖Q - P‖ ^ 2) _)

/-- Boundary decay for the gradient itself. The two errors account
for the local forcing and for freezing the principal matrix at the
identity. The constant depends only on the dimension. -/
theorem chart_gradient_decay :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r R : ℝ}, 0 < r → r ≤ R →
    ∀ {Ω : Set E} {γ : E → ℝ}, ContDiff ℝ 1 γ →
    IndepCoord 0 γ → halfBall d (4 * R) ⊆ shear 0 γ ⁻¹' Ω →
    ∀ {g : Fin (d + 1) → E → ℝ} {f : E → ℝ},
    (∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x in Ω, ∑ i, g i x * partialD i ψ x = ∫ x in Ω, f x * ψ x) →
    ∀ (hf : MemLp ((halfBall d (4 * R)).indicator (f ∘ shear 0 γ)) 2 volume)
      (F Q : FluxL2 d) {u : EucL2 (d + 1)},
    (∀ i, ∀ᵐ x ∂volume, x ∈ halfBall d (4 * R) → F i x = chartFlux γ g i x) →
    (∀ i, HasWeakDeriv i u (Q i)) →
    (∀ i, IntegrableOn (Q i) (halfSpace 0) volume) →
    (∀ i, ∀ᵐ x ∂volume, x ∉ halfSpace 0 → Q i x = 0) →
    ∀ i, let B := 2 * (4 * R) * ‖hf.toLp _‖ + ‖Q - F‖
         gradientExcess Q i r ≤ 8 * B ^ 2 +
           2 * (C * (8 * B ^ 2 + 2 * gradientExcess Q i (4 * R)) *
             (r / R) ^ (d + 1 + 2)) := by
  obtain ⟨C, hc, hd⟩ := comparison_decay d
  refine ⟨C, hc, ?_⟩
  intro r R hr hR Ω γ hγ hind hpatch g f hw hf F Q u hF hq hi hz i B
  have hp := hr.trans_le hR
  obtain ⟨P, he, hb, ht⟩ :=
    chart_gradient_replacement (R := 4 * R) (by positivity) hγ hind hpatch hw hf F Q hF
  have hdec : gradientExcess P i r ≤
      C * gradientExcess P i (4 * R) * (r / R) ^ (d + 1 + 2) :=
    hd (z := 0) (j := 0) (by simp) hr hR hq hi hz he ht i
  have houter := gradientExcess_le P Q i (4 * R)
  rw [norm_sub_rev] at houter
  have hs : ‖Q - P‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb _
  refine (gradientExcess_le Q P i r).trans (add_le_add
    (mul_le_mul_of_nonneg_left hs (by norm_num)) (mul_le_mul_of_nonneg_left
      (hdec.trans ?_) (by norm_num)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (houter.trans (add_le_add_left (mul_le_mul_of_nonneg_left hs (by norm_num)) _))
    hc) (by positivity)

end EllipticPdes.Regularity
