/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.GradientDecay

/-! # Localising the gradient comparison error -/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric EllipticPdes.Extension
open scoped NNReal
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- The chart enters through its prescribed Lipschitz bound. -/
theorem common_local_flux (c : CkChart (d + 1) 3) (hc : c.dir = 0)
    (hn : ∀ i j, shearMatrix 0 c.graph 0 i j = if i = j then 1 else 0)
    {K : Set E} (L : ℝ≥0) :
    LipschitzOnWith L (shearMatrix 0 c.graph) K → ∀ R : ℝ, 0 < R → ball 0 R ⊆ K →
    ∀ (Q : FluxL2 d) (g : Fin (d+1) → E → ℝ),
    (∀ i, ∀ᵐ x ∂volume, x ∈ halfBall d R → Q i x = shearGrad 0 c.graph g i x) →
    ∃ F : FluxL2 d,
      (∀ j, ∀ᵐ x ∂volume, x ∈ halfBall d R → F j x = chartFlux c.graph g j x) ∧
      (∀ j, ∀ᵐ x ∂volume, x ∉ halfBall d R → F j x = Q j x) ∧
      ‖Q - F‖ ^ 2 ≤ (d + 1 : ℝ) * ((L : ℝ) * R) ^ 2 *
        ∫ x in halfBall d R, (∑ i, |Q i x|) ^ 2 := by
  intro hl
  have hsm := (shearMatrix_smooth c).continuous
  rw [hc] at hsm
  intro R hr hK Q g hg
  let U := halfBall d R
  have hu := measurableSet_halfBall d R
  let A := shearMatrix 0 c.graph
  let H := fun x : E => ∑ i, |Q i x|
  let D := fun j => U.indicator (fun x => ∑ i, (A x i j - A 0 i j) * Q i x)
  have hH : MemLp H 2 volume :=
    memLp_finsetSum Finset.univ (f := fun i x => |Q i x|) fun i _ => (Lp.memLp (Q i)).norm
  have hbound (j) (x : E) : |D j x| ≤ (L : ℝ) * R * U.indicator H x := by
    by_cases hx : x ∈ U
    · unfold D H
      rw [indicator_of_mem hx, indicator_of_mem hx, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      have he : |A x i j - A 0 i j| ≤ ‖A x - A 0‖ :=
        (norm_le_pi_norm ((A x - A 0) i) j).trans (norm_le_pi_norm _ i)
      refine he.trans ?_
      rw [← dist_eq_norm]
      exact (hl.dist_le_mul _ (hK hx.1) _ (hK (mem_ball_self hr))).trans
        (mul_le_mul_of_nonneg_left (mem_ball.mp hx.1).le L.coe_nonneg)
    · simp [D, hx]
  have hm := (hH.indicator hu.nullMeasurableSet).const_mul ((L : ℝ) * R)
  have hd (j) : MemLp (D j) 2 volume := by
    apply hm.mono
    · apply AEStronglyMeasurable.indicator _ hu
      apply Finset.aestronglyMeasurable_fun_sum
      intro i _
      have hi : Continuous fun x => A x i j := by unfold A; fun_prop
      exact (hi.aestronglyMeasurable.sub aestronglyMeasurable_const).mul
        (Lp.aestronglyMeasurable _)
    · exact Filter.Eventually.of_forall fun x => (hbound j x).trans (le_abs_self _)
  let W : FluxL2 d := WithLp.toLp 2 fun j => (hd j).toLp _
  have hw (j) : ⇑(W j) =ᵐ[volume] D j := (hd j).coeFn_toLp
  refine ⟨Q + W, ?_, ?_, ?_⟩
  · intro j
    filter_upwards [Lp.coeFn_add (Q j) (W j), hw j, ae_all_iff.mpr hg] with x he hy hz hx
    change (Q j + W j) x = _
    rw [he, Pi.add_apply, hy]
    unfold D chartFlux A
    rw [indicator_of_mem hx]
    simp only [sub_mul, Finset.sum_sub_distrib, hn, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_sub_cancel]
    simp only [fun i => hz i hx]
  · intro j
    filter_upwards [Lp.coeFn_add (Q j) (W j), hw j] with x he hy hx
    change (Q j + W j) x = _
    rw [he, Pi.add_apply, hy, show D j x = 0 from indicator_of_notMem hx _, add_zero]
  · have hcomp (j) : ‖W j‖ ^ 2 ≤ ((L : ℝ) * R)^2 * ∫ x in U, H x ^ 2 := by
      rw [L2.norm_sq_eq_integral_sq]
      refine (integral_mono_ae (Lp.memLp (W j)).integrable_sq hm.integrable_sq ?_).trans_eq ?_
      · filter_upwards [hw j] with x hx
        rw [hx]
        exact sq_le_sq.mpr ((hbound j x).trans (le_abs_self _))
      · rw [← integral_indicator hu, ← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          by_cases hx : x ∈ halfBall d R <;> simp [hx, mul_pow]
    rw [show Q - (Q + W) = -W by abel, norm_neg, PiLp.norm_sq_eq_of_L2]
    refine (Finset.sum_le_sum (s := Finset.univ) fun j _ => hcomp j).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_assoc, U, H]

/-- On a normalised chart extend the flux by the gradient outside the
patch. The same Lipschitz constant works at every smaller radius. -/
theorem local_flux (c : CkChart (d + 1) 3) (hc : c.dir = 0)
    (hn : ∀ i j, shearMatrix 0 c.graph 0 i j = if i = j then 1 else 0)
    {K : Set E} (hk : IsCompact K) :
    ∃ L : ℝ≥0, ∀ R : ℝ, 0 < R → ball 0 R ⊆ K →
    ∀ (Q : FluxL2 d) (g : Fin (d+1) → E → ℝ),
    (∀ i, ∀ᵐ x ∂volume, x ∈ halfBall d R → Q i x = shearGrad 0 c.graph g i x) →
    ∃ F : FluxL2 d,
      (∀ j, ∀ᵐ x ∂volume, x ∈ halfBall d R → F j x = chartFlux c.graph g j x) ∧
      (∀ j, ∀ᵐ x ∂volume, x ∉ halfBall d R → F j x = Q j x) ∧
      ‖Q - F‖ ^ 2 ≤ (d + 1 : ℝ) * ((L : ℝ) * R) ^ 2 *
        ∫ x in halfBall d R, (∑ i, |Q i x|) ^ 2 := by
  obtain ⟨L, hl, _⟩ := shearMatrix_lipschitz c hk
  rw [hc] at hl
  exact ⟨L, common_local_flux c hc hn L hl⟩

open EllipticPdes.Sobolev

/-- The chart enters through its prescribed Lipschitz bound. -/
theorem common_local_gradient_decay :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : CkChart (d + 1) 3) (_hc : c.dir = 0)
    (_hn : ∀ i j, shearMatrix 0 c.graph 0 i j = if i = j then 1 else 0)
    {K : Set E} (L : ℝ≥0), LipschitzOnWith L (shearMatrix 0 c.graph) K →
    ∀ {r R : ℝ}, 0 < r → r ≤ R → ball 0 (4 * R) ⊆ K →
    ∀ {Ω : Set E}, halfBall d (4 * R) ⊆ shear 0 c.graph ⁻¹' Ω →
    ∀ {g : Fin (d+1) → E → ℝ} {f : E → ℝ},
    (∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x in Ω, ∑ i, g i x * partialD i ψ x = ∫ x in Ω, f x * ψ x) →
    ∀ (hf : MemLp ((halfBall d (4 * R)).indicator (f ∘ shear 0 c.graph)) 2 volume)
      (Q : FluxL2 d) {u : EucL2 (d + 1)},
    (∀ i, ∀ᵐ x ∂volume, x ∈ halfBall d (4 * R) → Q i x = shearGrad 0 c.graph g i x) →
    (∀ i, HasWeakDeriv i u (Q i)) →
    (∀ i, IntegrableOn (Q i) (halfSpace 0) volume) →
    (∀ i, ∀ᵐ x ∂volume, x ∉ halfSpace 0 → Q i x = 0) →
    ∀ i, let B := 2 * (4 * R) * ‖hf.toLp _‖ + Real.sqrt ((d + 1 : ℝ) *
           ((L : ℝ) * (4 * R)) ^ 2 * ∫ x in halfBall d (4 * R), (∑ j, |Q j x|) ^ 2)
         gradientExcess Q i r ≤ 8 * B ^ 2 +
           2 * (C * (8 * B ^ 2 + 2 * gradientExcess Q i (4 * R)) *
             (r / R) ^ (d + 1 + 2)) := by
  obtain ⟨C, hC, hdec⟩ := chart_gradient_decay (d := d)
  refine ⟨C,hC,?_⟩
  intro c hc hn K L hLip
  have hl := common_local_flux c hc hn L hLip
  intro r R hr hR hb Ω hpatch g f hw hf Q u hg hq hi hz i B
  have hp := hr.trans_le hR
  obtain ⟨F, hF, _, he⟩ := hl (4 * R) (by positivity) hb Q g hg
  have hγ : ContDiff ℝ 1 c.graph := c.graph_contDiff.of_le (by norm_num)
  have hind := c.graph_indep
  rw [hc] at hind
  have h := hdec hr hR hγ hind hpatch hw hf F Q hF hq hi hz i
  have hB : 2 * (4 * R) * ‖hf.toLp _‖ + ‖Q - F‖ ≤ B :=
    add_le_add_right (Real.le_sqrt_of_sq_le he) _
  refine h.trans ?_
  gcongr

/-- The comparison error depends only on the forcing and the local
gradient energy. Both constants are independent of the two radii. -/
theorem local_gradient_decay (c : CkChart (d + 1) 3) (hc : c.dir = 0)
    (hn : ∀ i j, shearMatrix 0 c.graph 0 i j = if i = j then 1 else 0)
    {K : Set E} (hk : IsCompact K) :
    ∃ (C : ℝ) (L : ℝ≥0), 0 ≤ C ∧ ∀ {r R : ℝ}, 0 < r → r ≤ R → ball 0 (4 * R) ⊆ K →
    ∀ {Ω : Set E}, halfBall d (4 * R) ⊆ shear 0 c.graph ⁻¹' Ω →
    ∀ {g : Fin (d+1) → E → ℝ} {f : E → ℝ},
    (∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x in Ω, ∑ i, g i x * partialD i ψ x = ∫ x in Ω, f x * ψ x) →
    ∀ (hf : MemLp ((halfBall d (4 * R)).indicator (f ∘ shear 0 c.graph)) 2 volume)
      (Q : FluxL2 d) {u : EucL2 (d + 1)},
    (∀ i, ∀ᵐ x ∂volume, x ∈ halfBall d (4 * R) → Q i x = shearGrad 0 c.graph g i x) →
    (∀ i, HasWeakDeriv i u (Q i)) →
    (∀ i, IntegrableOn (Q i) (halfSpace 0) volume) →
    (∀ i, ∀ᵐ x ∂volume, x ∉ halfSpace 0 → Q i x = 0) →
    ∀ i, let B := 2 * (4 * R) * ‖hf.toLp _‖ + Real.sqrt ((d + 1 : ℝ) *
           ((L : ℝ) * (4 * R)) ^ 2 * ∫ x in halfBall d (4 * R), (∑ j, |Q j x|) ^ 2)
         gradientExcess Q i r ≤ 8 * B ^ 2 +
           2 * (C * (8 * B ^ 2 + 2 * gradientExcess Q i (4 * R)) *
             (r / R) ^ (d + 1 + 2)) := by
  obtain ⟨L, hl, _⟩ := shearMatrix_lipschitz c hk
  rw [hc] at hl
  obtain ⟨C,hC,h⟩ := common_local_gradient_decay (d := d)
  exact ⟨C,L,hC,h c hc hn L hl⟩

end EllipticPdes.Regularity
