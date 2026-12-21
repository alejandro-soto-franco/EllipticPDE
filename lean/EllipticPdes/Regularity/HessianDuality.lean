/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.LaplacianDensity

/-! # Duality of the whole-space Hessian test estimates -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticPdes.Sobolev EllipticPdes.Analysis
open scoped ENNReal
namespace EllipticPdes.Regularity.WholeSpace
variable {d : ℕ} {p q : ℝ≥0∞}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem commute (i j : Fin d) (v : tests d) :
    deriv i (deriv j v) = deriv j (deriv i v) :=
  Subtype.ext (partialD_partialD_swap (test v).1 j i)

variable [p.HolderConjugate q] [Fact (1 ≤ p)] [Fact (1 ≤ q)]

private theorem pair_deriv (i : Fin d) (v u : tests d) :
    lpDualMap volume p q (cls q (deriv i v)) (cls p u) =
    -lpDualMap volume p q (cls q v) (cls p (deriv i u)) := by
  rw [lpDualMap_apply, lpDualMap_apply]
  have h := setIntegral_mul_partialD (test u).1 (test v) i
  rw [Measure.restrict_univ] at h
  refine Eq.trans (integral_congr_ae ?_) (h.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [cls_ae p u, cls_ae q (deriv i v)] with x hx hy
    rw [hx, hy]
    rfl
  · filter_upwards [cls_ae p (deriv i u), cls_ae q v] with x hx hy
    rw [hx, hy]
    rfl

/-- Exchange the Laplacian and a Hessian entry under the dual pairing. -/
theorem pair_hessian (i j : Fin d) (v u : tests d) :
    lpDualMap volume p q (cls q (deriv i (deriv j v))) (cls p (lap d u)) =
      lpDualMap volume p q (cls q (lap d v)) (cls p (deriv i (deriv j u))) := by
  simp only [lap, LinearMap.sum_apply, LinearMap.comp_apply, map_sum,
    sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pair_deriv, pair_deriv j, neg_neg, pair_deriv k, pair_deriv k, neg_neg,
    commute i k, commute i k, commute j k, commute j k, commute j i]

private theorem dual_norm {X : Type} [MeasurableSpace X] {μ : Measure X} (v : Lp ℝ q μ) :
    ‖lpDualMap μ p q v‖ ≤ ‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  have h := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1)
    (Lp.aestronglyMeasurable u) (Lp.aestronglyMeasurable v)
  rw [eLpNorm_one_eq_lintegral_enorm
    ((Lp.aestronglyMeasurable u).smul (Lp.aestronglyMeasurable v))] at h
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp u).ne (Lp.memLp v).ne) h
  rw [ENNReal.toReal_mul] at ht
  rw [lpDualMap_apply, mul_comm, Lp.norm_def, Lp.norm_def]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  simpa only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, ofReal_norm] using ht

/-- A test estimate passes to the conjugate exponent with exactly the
same constant. Density is used only on the side with the known bound. -/
theorem conjugate_entry_bound (hp : 1 < p) (ht : p ≠ ∞) (i j : Fin d)
    {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ u : tests d, ‖cls p (deriv i (deriv j u))‖ ≤ C * ‖cls p (lap d u)‖)
    (v : tests d) : ‖cls q (deriv i (deriv j v))‖ ≤ C * ‖cls q (lap d v)‖ := by
  obtain ⟨S, ⟨hs, hn⟩, _⟩ := unique_poisson_lp hp ht i j hb
  let T := lpDualMap (volume : Measure E) p q
  have he : T (cls q (deriv i (deriv j v))) = (T (cls q (lap d v))).comp S := by
    have hd := dense_laplacians (Nat.zero_lt_of_lt i.isLt) hp ht
    apply DFunLike.coe_injective
    apply hd.equalizer (T _).continuous ((T _).comp S).continuous
    funext u
    change T _ (cls p (lap d u)) = T _ (S (cls p (lap d u)))
    rw [hs]
    exact pair_hessian i j v u
  refine (norm_le_norm_lpDualMap (p := p) _).trans ?_
  rw [he]
  refine ((T _).opNorm_comp_le S).trans ?_
  rw [mul_comm C]
  exact mul_le_mul (dual_norm _) (S.opNorm_le_bound hc hn) (norm_nonneg _) (norm_nonneg _)

end EllipticPdes.Regularity.WholeSpace
