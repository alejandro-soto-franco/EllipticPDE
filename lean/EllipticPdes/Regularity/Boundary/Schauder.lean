/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.CalderonZygmund
public import EllipticPdes.Campanato.Holder
public import Mathlib.Topology.MetricSpace.Holder

/-! # Normal derivative in the boundary Schauder estimate

The equation determines the normal second derivative distributionally.
Hölder bounds for the tangential diagonal entries pass to this derivative
with an explicit constant, including at the boundary.
-/

@[expose] public section

open MeasureTheory EllipticPdes.Sobolev
open scoped NNReal ENNReal

namespace EllipticPdes.Regularity

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))}

/-- Recover a Hölder representative for the normal second derivative directly
from weak identities on test functions. No pointwise derivatives of u are required. -/
theorem normal_schauder_of_tangential
    {g : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {t : Fin d → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {α C : ℝ≥0} {D : Fin d → ℝ≥0} (ha : 0 < α)
    (hf : HolderOnWith C α f (closure Ω))
    (ht : ∀ i, HolderOnWith (D i) α (t i) (closure Ω))
    (hw : ∀ φ, IsTestFn Ω φ →
      ∑ i, ∫ x in Ω, g i x * partialD i φ x = ∫ x in Ω, f x * φ x)
    (hd : ∀ i : Fin d, ∀ φ, IsTestFn Ω φ →
      ∫ x in Ω, g i.succ x * partialD i.succ φ x = -∫ x in Ω, t i x * φ x) :
    ∃ z, HolderOnWith (C + ∑ i, D i) α z (closure Ω) ∧
      ∀ φ, IsTestFn Ω φ → ∫ x in Ω, g 0 x * partialD 0 φ x = -∫ x in Ω, z x * φ x := by
  let z := fun x => -(f x + ∑ i, t i x)
  refine ⟨z, ?_, ?_⟩
  · intro x hx y hy
    have hb : dist (z x) (z y) ≤ ((C + ∑ i, D i : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
      unfold z
      rw [dist_neg_neg, NNReal.coe_add, NNReal.coe_sum, add_mul, Finset.sum_mul]
      refine (dist_add_add_le _ _ _ _).trans (add_le_add (hf.dist_le hx hy) ?_)
      rw [dist_eq_norm, ← Finset.sum_sub_distrib]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [← dist_eq_norm]; exact (ht i).dist_le hx hy)
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg
      (NNReal.coe_nonneg _), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hb
  · intro φ hφ
    have hint (w : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (hc : ContinuousOn w (closure Ω)) :
        IntegrableOn (fun x => w x * φ x) Ω volume := by
      have hk := ((hc.mono (hφ.2.2.trans subset_closure)).mul
        hφ.1.continuous.continuousOn).integrableOn_compact hφ.2.1 (μ := volume)
      exact (hk.integrable_of_forall_notMem_eq_zero (fun x hx => by
        rw [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hx, mul_zero])).integrableOn
    have he := hw φ hφ
    rw [Fin.sum_univ_succ] at he
    simp only [fun i => hd i φ hφ, Finset.sum_neg_distrib] at he
    simp only [z, neg_mul, add_mul, Finset.sum_mul]
    have hi := fun i => hint (t i) ((ht i).continuousOn ha)
    rw [integral_neg, integral_add (hint f (hf.continuousOn ha))
      (integrable_finsetSum _ (fun i _ => hi i)), integral_finsetSum _ (fun i _ => hi i)]
    linarith

open EllipticPdes.Campanato.Haar Metric

local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- Mean square oscillation divided by the scale of a Hölder field. -/
noncomputable def scaledOscillation (v : E → ℝ) (α : ℝ) (x : E) (r : ℝ) : ℝ :=
  (∫ y in ball x r, (v y - ballAverage v x r) ^ 2) /
    r ^ ((Module.finrank ℝ E : ℝ) + 2 * α)

/-- A one-step decay estimate on an extended tangential derivative yields
a Hölder representative across the flat boundary. Only the oscillation at
radii above R/2 needs an initial bound. -/
theorem holder_of_oscillation_decay {v : E → ℝ} {α R ρ θ A M : ℝ}
    (ha : 0 < α) (hr : 0 < ρ) (hR : 5 * ρ ≤ R)
    (hv : MemLp v 2 (volume.restrict (ball 0 R)))
    (hm : 0 ≤ M) (ht : 0 ≤ θ) (hstable : θ * M ^ 2 + A ≤ M ^ 2)
    (hbase : ∀ x ∈ ball (0 : E) R, ∀ r : ℝ, R / 2 ≤ r → r ≤ R →
      scaledOscillation v α x r ≤ M ^ 2)
    (hstep : ∀ x ∈ ball (0 : E) R, ∀ r : ℝ, 0 < r → r < R / 2 →
      scaledOscillation v α x r ≤ θ * scaledOscillation v α x (2 * r) + A) :
    ∃ w : E → ℝ, w =ᵐ[volume.restrict (ball 0 ρ)] v ∧
      HolderOnWith (Real.toNNReal (campanatoHolderConst E α * M)) (Real.toNNReal α)
        w (ball 0 ρ) := by
  refine ⟨campanatoLimit v, campanato_holderOnWith ha hm hr hR hv ?_⟩
  intro x r hr0 hsub
  have hx := hsub (mem_ball_self hr0)
  have hbound (n : ℕ) : ∀ t : ℝ, 0 < t → t ≤ R → R ≤ 2 ^ n * t →
      scaledOscillation v α x t ≤ M ^ 2 := by
    induction n with
    | zero =>
      intro t ht0 htR h
      rw [pow_zero, one_mul] at h
      exact hbase x hx t (by linarith) htR
    | succ n ih =>
      intro t ht0 htR h
      rcases le_or_gt (R / 2) t with hbig | hsmall
      · exact hbase x hx t hbig htR
      have hprev := ih (2 * t) (by positivity) (by linarith)
        (by rw [pow_succ, mul_assoc] at h; exact h)
      exact (hstep x hx t ht0 hsmall).trans
        ((add_le_add_left (mul_le_mul_of_nonneg_left hprev ht) _).trans hstable)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / r) (show (1 : ℝ) < 2 by norm_num)
  have hrR : r ≤ R := by
    by_contra! h
    obtain ⟨y, hy⟩ := exists_norm_eq E (show 0 ≤ R by linarith)
    have hm' := hsub (show x + y ∈ ball x r by simpa [mem_ball, hy] using h)
    have hn' := hsub (show x - y ∈ ball x r by simpa [mem_ball, hy] using h)
    have htri := norm_sub_le (x + y) (x - y)
    rw [show x + y - (x - y) = (2 : ℝ) • y by rw [two_smul]; abel,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hy] at htri
    simp only [mem_ball, dist_zero_right] at hm' hn'
    linarith
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hr0 _)).mp
    (hbound n r hr0 hrR ((div_lt_iff₀ hr0).mp hn).le)

end EllipticPdes.Regularity
