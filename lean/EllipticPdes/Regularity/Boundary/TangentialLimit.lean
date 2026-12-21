/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.DirichletPatch
public import EllipticPdes.Regularity.Boundary.WeightedFlux

/-! # Tangential Hessian entries of weak Dirichlet solutions -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticPdes.Sobolev Metric
open scoped Topology RealInnerProductSpace NNReal ENNReal
open Set Filter EllipticPdes.Extension EllipticPdes.Classical
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- A bound on one open patch suffices. Truncate the quotients before
taking a weak limit and move the differences to the test function. -/
theorem local_quotient_limit_with_tests {U : Set E} (hu : MeasurableSet U)
    {g : EucL2 (d+1)} {k : Fin (d+1)} {r M : ℝ} (hr : 0 < r)
    (hb : ∀ h : ℝ, |h| < r → (∫ x in U, (diffQuot k h g x)^2) ≤ M^2) :
    ∃ z : EucL2 (d+1), ‖z‖ ≤ |M| ∧
      (∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
        ∀ V ⊆ U, MeasurableSet V → ∀ p : E → ℝ, MemLp p 2 (volume.restrict V) →
          Tendsto (fun n => ∫ x in V, diffQuot k (δ n) g x * p x)
            atTop (𝓝 (∫ x in V, z x * p x))) ∧
      ∀ φ, IsTestFn U φ → (∫ x, g x * partialD k φ x) = - ∫ x, z x * φ x := by
  let η := fun n : ℕ => (r/2) * (1 / ((n : ℝ) + 1))
  have hp (n) : 0 < η n := by unfold η; positivity
  have ht : Tendsto η atTop (𝓝 0) := by
    simpa [η] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (r/2)
  let q := fun n => diffQuot k (η n) g
  have hm (n) := (Lp.memLp (q n)).indicator hu.nullMeasurableSet
  let X := fun n => (hm n).toLp _
  have he (n) : ⇑(X n) =ᵐ[volume] U.indicator (⇑(q n)) := (hm n).coeFn_toLp
  have hn (n) : ‖X n‖ ≤ |M| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs,L2.norm_sq_eq_integral_sq]
    have hs : |η n| < r := by
      rw [abs_of_pos (hp n)]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (half_pos hr).le
        (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
          (by simp : (1 : ℝ) ≤ n + 1) |>.trans (by norm_num))) (half_lt_self hr)
    refine le_trans ?_ (hb _ hs)
    rw [← integral_indicator hu]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [he n] with x hx
    by_cases h : x ∈ U <;> simp [hx,h,q]
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨z,σ,hσ,hz,hlim⟩ := exists_weak_limit_of_bounded_hilbert hn
  refine ⟨z,hz,?_,?_⟩
  · refine ⟨η ∘ σ, ht.comp hσ.tendsto_atTop, ?_⟩
    intro V hv hV p hP
    have hm := (memLp_indicator_iff_restrict hV.nullMeasurableSet).mpr hP
    have eq (w : EucL2 (d+1)) : ⟪w, hm.toLp _⟫ = ∫ x in V, w x * p x := by
      rw [inner_eq_integral_toLp, ← integral_indicator hV]
      simp [Set.indicator_mul_right]
    have h := hlim (hm.toLp _)
    simp only [eq] at h
    refine h.congr fun n => ?_
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (he (σ n)), ae_restrict_mem hV] with x hx hxV
    rw [hx, indicator_of_mem (hv hxV)]
    rfl
  intro φ t
  have hφ : MemLp φ 2 volume := t.1.continuous.memLp_of_hasCompactSupport t.2.1
  have hd : MemLp (partialD k φ) 2 volume :=
    (t.continuous_partialD k).memLp_of_hasCompactSupport (t.hasCompactSupport_partialD k)
  have hneg : Tendsto (fun n => -(η (σ n))) atTop (𝓝 0) := by
    simpa using (ht.comp hσ.tendsto_atTop).neg
  have hstrong := tendsto_diffQuot_partialD k t.1 t.2.1 hφ hd _
    (fun n => neg_ne_zero.mpr (hp (σ n)).ne') hneg
  have ht' : Tendsto (fun n => ⟪X (σ n), hφ.toLp _⟫) atTop (𝓝 (-⟪g,hd.toLp _⟫)) := by
    refine (tendsto_const_nhds.inner hstrong).neg.congr (fun n => ?_)
    rw [← diffQuot_inner_adjoint, inner_eq_integral_toLp, inner_eq_integral_toLp]
    apply integral_congr_ae
    filter_upwards [he (σ n)] with x hx
    by_cases h : x ∈ U
    · rw [hx,indicator_of_mem h]
    · rw [show φ x = 0 from image_eq_zero_of_notMem_tsupport (mt (@t.2.2 x) h),
        mul_zero,mul_zero]
  have ha := tendsto_nhds_unique (hlim (hφ.toLp _)) ht'
  rw [inner_eq_integral_toLp,inner_eq_integral_toLp] at ha
  rw [ha,neg_neg]

/-- Forget the convergent subsequence when only the derivative is needed. -/
theorem local_quotient_limit {U : Set E} (hu : MeasurableSet U)
    {g : EucL2 (d+1)} {k : Fin (d+1)} {r M : ℝ} (hr : 0 < r)
    (hb : ∀ h : ℝ, |h| < r → (∫ x in U, (diffQuot k h g x)^2) ≤ M^2) :
    ∃ z : EucL2 (d+1), ‖z‖ ≤ |M| ∧
      ∀ φ, IsTestFn U φ → (∫ x, g x * partialD k φ x) = - ∫ x, z x * φ x := by
  obtain ⟨z,hz,_,hd⟩ := local_quotient_limit_with_tests hu hr hb
  exact ⟨z,hz,hd⟩

/-- All tangential derivatives of the flattened gradient are locally
square integrable up to the flat face. Both orders of each mixed
derivative have the same representative. The radius is fixed by the
chart before choosing the domain data or the weak solution. -/
theorem dirichlet_tangential_hessian (c : CkChart (d+1) 3) (hc : c.dir = 0)
    (hn : ∀ i j, shearMatrix 0 c.graph 0 i j = if i = j then 1 else 0)
    {ρ : ℝ} (hr : 0 < ρ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ ρ / 8 ∧
    ∀ {Ω : Set E}, MeasurableSet Ω →
    (∀ x ∈ ball (0 : E) ρ, shear 0 c.graph x ∈ Ω ↔ x ∈ halfSpace 0) →
    ∀ (u : H01 Ω) {f : E → ℝ}, AEStronglyMeasurable (f ∘ shear 0 c.graph) volume →
    (∃ B : ℝ, ∀ x ∈ halfBall d (ρ / 2), |f (shear 0 c.graph x)| ≤ B) →
    (∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x in Ω, ∑ i : Fin (d+1), (u : H1amb Ω) i.succ x * partialD i ψ x =
        ∫ x in Ω, f x * ψ x) →
    let G := shearGrad 0 c.graph (fun i => ⇑((u : H1amb Ω) i.succ))
    ∀ (k : Fin d) (i : Fin (d+1)), ∃ z : EucL2 (d+1),
      ∀ φ, IsTestFn (halfBall d s) φ →
        (∫ x in halfBall d s, G i x * partialD k.succ φ x) =
          (- ∫ x in halfBall d s, z x * φ x) ∧
        (∫ x in halfBall d s, G k.succ x * partialD i φ x) =
          - ∫ x in halfBall d s, z x * φ x := by
  obtain ⟨L,hl⟩ := chart_tangential_energy c hc hn (isCompact_closedBall (0 : E) ρ)
  let N := 8 * (d+1 : ℝ) * L
  have hN : 0 ≤ N := by unfold N; positivity
  let r := min (ρ/4) (1 / (N+1))
  have hp : 0 < r := by unfold r; positivity
  have hsmall : r ≤ ρ/4 := min_le_left _ _
  have hs : 4 * (d+1 : ℝ) * (L * (2*r)) ≤ 1 := by
    have ha := (le_div_iff₀ (by positivity : 0 < N+1)).mp (show r ≤ 1 / (N+1) from min_le_right _ _)
    unfold N at ha
    linarith
  have hsub : ball (0 : E) (2*r) ⊆ ball 0 (ρ/2) := ball_subset_ball (by linarith)
  have hsub' : ball (0 : E) (ρ/2) ⊆ ball 0 ρ := ball_subset_ball (by linarith)
  obtain ⟨A,_,ha⟩ := hl hp ((hsub.trans hsub').trans ball_subset_closedBall) hs
  refine ⟨r/2, half_pos hp, by linarith, ?_⟩
  intro Ω ho hpatch u f hf hB hw G k i
  obtain ⟨B,hb⟩ := hB
  have hind := c.graph_indep
  rw [hc] at hind
  obtain ⟨p,Y,hy,hzero,hg⟩ := dirichlet_patch ho u (c.graph_contDiff.of_le (by norm_num))
    hind hr hpatch
  obtain ⟨w,Q,hq,_,hz,he⟩ := patch_potential hr p Y hy hzero
  have hQ (j) : ∀ᵐ x ∂volume, x ∈ halfBall d (2*r) → Q j x = G j x := by
    filter_upwards [hg,he] with x hx hy' hx'
    exact ((hy' (hsub hx'.1)).2 j).trans
      ((hx ⟨hsub' (hsub hx'.1),hx'.2⟩).2 j)
  have ht : halfBall d (2*r) ⊆ shear 0 c.graph ⁻¹' Ω :=
    fun x hx => (hpatch x (hsub' (hsub hx.1))).mpr hx.2
  have hbound := ha ht hw hf (abs_nonneg B) 0
    (fun x hx => by simpa using (hb x ⟨hsub hx.1,hx.2⟩).trans (le_abs_self B))
    Q hQ hq (hz.mono fun _ hx h => hx (not_lt.mpr h.le)) k
  have hcomp (h : ℝ) (hh : |h| < r) :=
    (Finset.single_le_sum (f := fun j => ∫ x in halfBall d (r/2), (diffQuot k.succ h (Q j) x)^2)
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)).trans (hbound h hh)
  obtain ⟨z,_,hd⟩ := local_quotient_limit (measurableSet_halfBall d (r/2)) hp hcomp
  refine ⟨z,?_⟩
  intro φ t
  have pair (j l : Fin (d+1)) :
      (∫ x in halfBall d (r/2), G j x * partialD l φ x) = ∫ x, Q j x * partialD l φ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => mul_eq_zero_of_right _
      (image_eq_zero_of_notMem_tsupport fun h => hx (t.2.2 (tsupport_partialD_subset l φ h))))]
    apply integral_congr_ae
    filter_upwards [hQ j] with x hx
    by_cases hh : partialD l φ x = 0
    · simp [hh]
    have hu := t.2.2 (tsupport_partialD_subset l φ (subset_tsupport _ hh))
    rw [hx ⟨ball_subset_ball (by linarith : r/2 ≤ 2*r) hu.1,hu.2⟩]
  rw [pair, pair, setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => mul_eq_zero_of_right _
    (image_eq_zero_of_notMem_tsupport fun h => hx (t.2.2 h)))]
  have h₁ := hq i _ (t.partialD k.succ).1 (t.partialD k.succ).2.1
  have h₂ := hq k.succ _ (t.partialD i).1 (t.partialD i).2.1
  rw [partialD_partialD_swap t.1 k.succ i] at h₁
  exact ⟨hd φ t, (neg_injective (h₂.symm.trans h₁)).trans (hd φ t)⟩

end EllipticPdes.Regularity
