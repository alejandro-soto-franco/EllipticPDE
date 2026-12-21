/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Embedding.DirichletSemilinear
public import EllipticPdes.Embedding.InteriorHolder
public import EllipticPdes.Embedding.ConstOfGradZero
public import EllipticPdes.Extension.C1Invariance
public import EllipticPdes.Extension.CkBoundary
public import EllipticPdes.Regularity.PointwiseEquation
public import EllipticPdes.Regularity.SmoothGlue

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Tactic.Linarith

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! # Subcritical power bootstrap

The iteration uses reciprocal exponents. A global elliptic estimate must
supply the improvement of integrability at each step.
-/

@[expose] public section

open scoped NNReal

namespace EllipticPdes.Regularity

/-- On a compact set, taking a power at least one preserves the Hölder exponent,
including at the zero boundary values of a Dirichlet solution. -/
theorem holder_power {X : Type*} [MetricSpace X] {K : Set X} (hK : IsCompact K)
    {u : X → ℝ} {C α : ℝ≥0} (ha : 0 < α) (hu : HolderOnWith C α u K)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ D, HolderOnWith D α (fun x => u x ^ p) K := by
  have hf : ContDiff ℝ 1 (fun t : ℝ => t ^ p) := by
    simpa using Real.contDiff_rpow_const_of_le (n := 1) (p := p) (by simpa using hp)
  obtain ⟨L, hL⟩ := hf.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hK.image_of_continuousOn (hu.continuousOn ha))
  exact ⟨L * C, by simpa [Function.comp_def] using
    (holderOnWith_one.mpr hL).comp hu (Set.mapsTo_image u K)⟩

/-- In units r = n/s the Sobolev step sends r to p(r-1)-1.
Below the critical power every step loses at least the initial positive gap.
The final index gives the threshold s ≥ np/(1+p). -/
theorem power_bootstrap_finite {n p : ℝ} (hp : 1 < p)
    (hsub : p * (n - 2) < n + 2) :
    ∃ k : ℕ, ((fun r : ℝ => p * (r - 1) - 1)^[k]) (n / 2) ≤ 1 + 1 / p := by
  let f := fun r : ℝ => p * (r - 1) - 1
  let δ := n / 2 - f (n / 2)
  have hδ : 0 < δ := by unfold δ f; linarith
  have bound (k : ℕ) : f^[k] (n / 2) ≤ n / 2 - k * δ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : f^[k] (n / 2) ≤ n / 2 :=
        ih.trans (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hδ.le))
      rw [Function.iterate_succ_apply', Nat.cast_succ]
      have h := mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hk)
      change p * (f^[k] (n / 2) - 1) - 1 ≤ _
      unfold δ f at *
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((n / 2 - (1 + 1 / p)) / δ)
  exact ⟨k, (bound k).trans (by linarith [(div_lt_iff₀ hδ).mp hk])⟩

/-- Stop at the first crossing. This avoids applying the subcritical Sobolev
formula at or beyond its singular endpoint. -/
theorem power_bootstrap_threshold {n p : ℝ} (hn : 2 < n) (hp : 1 < p)
    (hsub : p * (n - 2) < n + 2) (P : ℝ → Prop) (hbase : P (n / 2))
    (hstep : ∀ r, 1 + 1 / p < r → r ≤ n / 2 → P r → P (p * (r - 1) - 1)) :
    ∃ r, 0 < r ∧ r ≤ 1 + 1 / p ∧ P r := by
  let f := fun r : ℝ => p * (r - 1) - 1
  have hp0 : 0 < p := by linarith
  obtain ⟨k, hk⟩ := power_bootstrap_finite hp hsub
  by_contra h
  have advance (j : ℕ) : 0 < f^[j] (n / 2) ∧ f^[j] (n / 2) ≤ n / 2 ∧ P (f^[j] (n / 2)) := by
    induction j with
    | zero => exact ⟨by simp; linarith, le_rfl, hbase⟩
    | succ j ih =>
      have ht : 1 + 1 / p < f^[j] (n / 2) :=
        lt_of_not_ge fun hle => h ⟨_, ih.1, hle, ih.2.2⟩
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ?_, hstep _ ht ih.2.1 ih.2.2⟩
      · have hlt := (div_lt_iff₀ hp0).mp
          (show 1 / p < f^[j] (n / 2) - 1 by linarith)
        change 0 < p * (f^[j] (n / 2) - 1) - 1
        linarith
      · change p * (f^[j] (n / 2) - 1) - 1 ≤ n / 2
        linarith [mul_le_mul_of_nonneg_left ih.2.1 hp0.le]
  exact h ⟨_, (advance k).1, hk, (advance k).2.2⟩

open MeasureTheory
open scoped ENNReal

/-- Transfer the final integrability exponent to the right hand side. -/
theorem memLp_power {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : X → ℝ}
    {p : ℝ} (hp : 0 < p) {n : ℝ≥0∞} (hu : MemLp u (n * ENNReal.ofReal p) μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ u x) : MemLp (fun x => u x ^ p) n μ := by
  have h := hu.norm_rpow_div (ENNReal.ofReal p)
  rw [ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le] at h
  apply h.ae_eq
  filter_upwards [hn] with x hx
  simp [Real.norm_eq_abs, abs_of_nonneg hx]

open EllipticPdes.Sobolev
open scoped RealInnerProductSpace

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- The identity diffusion with zero lower order terms. -/
private def poissonOp (d : ℕ) : FullEllipticOp d where
  a _ i j := if i = j then 1 else 0
  lam := 1
  Λ := 1
  lam_pos := one_pos
  Λ_nonneg := zero_le_one
  measurable _ _ := measurable_const
  bdd := by intro i j; filter_upwards with x; split <;> simp
  elliptic := by filter_upwards with x; intro ξ; simp [sq]
  b := 0
  c := 0
  Bsup := 0
  Csup := 0
  Bsup_nonneg := le_rfl
  Csup_nonneg := le_rfl
  b_meas _ := measurable_const
  c_meas := measurable_const
  b_bdd := by simp
  c_bdd := by simp

private theorem poisson_form (u v : H01 Ω) :
    (poissonOp d).fullBilin Ω u v = laplaceBilin Ω u v := by
  have hb (i : Fin d) (g : L2D Ω) : (poissonOp d).bAct i g = 0 :=
    norm_le_zero_iff.mp (by simpa [poissonOp] using (poissonOp d).norm_bAct_le i g)
  have hc (g : L2D Ω) : (poissonOp d).cAct g = 0 :=
    norm_le_zero_iff.mp (by simpa [poissonOp] using (poissonOp d).norm_cAct_le g)
  have ha (i j : Fin d) (g : L2D Ω) :
      (poissonOp d).toEllipticCoeff.actL i j g = if i = j then g else 0 := by
    apply Lp.ext
    filter_upwards [(poissonOp d).toEllipticCoeff.actL_coeFn i j g,
      Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx hz
    rw [hx]
    split <;> simp_all only [poissonOp, ite_true, ite_false, one_mul, zero_mul, Pi.zero_apply]
  simp only [FullEllipticOp.fullBilin_apply, EllipticCoeff.bilin_apply,
    FullEllipticOp.lowerBilin_apply, hb, hc, ha, inner_zero_left, Finset.sum_const_zero,
    add_zero, laplaceBilin_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · simp

/-- A C² representative of a weak Poisson solution satisfies the equation
at every interior point when the forcing has a continuous representative. -/
theorem poisson_pointwise_of_weak (ho : IsOpen Ω) (u : H01 Ω) (f : L2D Ω)
    {v g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiffOn ℝ 2 v Ω) (hg : ContinuousOn g Ω)
    (hvu : v =ᵐ[volume.restrict Ω] ⇑((u : H1amb Ω) 0))
    (hgf : g =ᵐ[volume.restrict Ω] ⇑f)
    (hw : ∀ w : H01 Ω, laplaceBilin Ω u w =
      ∫ x in Ω, f x * (w : H1amb Ω) 0 x) :
    ∀ x ∈ Ω, -(∑ i, partialD i (partialD i v) x) = g x := by
  have hA : IsC1Coeff (poissonOp d).toEllipticCoeff :=
    ⟨fun _ _ => contDiff_const, 0, le_rfl, by intros; simp [poissonOp]⟩
  have he := weakSolution_ae_eq_of_contDiffOn (poissonOp d) ho.measurableSet hA u f
    (fun w => (poisson_form u w).trans (hw w)) ho (Set.Subset.refl Ω) hvu hv
  have hcont (i : Fin d) : ContinuousOn (partialD i (partialD i v)) Ω := by
    have hi : ContDiffOn ℝ 1 (partialD i v) Ω :=
      (hv.fderiv_of_isOpen ho (by norm_num)).clm_apply contDiffOn_const
    exact (hi.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const
  refine eqOn_of_ae_eq_of_continuousOn ho
    (f := fun x => -(∑ i, partialD i (partialD i v) x))
    (continuousOn_finsetSum _ (fun i _ => hcont i)).neg hg ?_
  filter_upwards [ae_restrict_of_ae he, ae_restrict_mem ho.measurableSet, hgf] with x hx hm hf
  rw [hf]
  have hz (i j : Fin d) : partialD j (fun y => (poissonOp d).a y i j * partialD i v y) x =
      if i = j then partialD i (partialD i v) x else 0 := by
    split
    · subst j; simp [poissonOp]
    · rename_i hij; simp [poissonOp, hij, partialD]
  have h := hx hm
  simp only [hz, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  simpa [poissonOp] using h

/-- The continuous extension bounds the forcing in L². Interior C² regularity
then suffices for the classical equation and strict positivity. -/
theorem power_classical_of_representative (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsPreconnected Ω) (hd : 0 < d) {p : ℝ} (hp : 1 < p)
    (u : H01 Ω) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiffOn ℝ 2 v Ω) (hcl : ContinuousOn v (closure Ω))
    (hvu : v =ᵐ[volume.restrict Ω] ⇑((u : H1amb Ω) 0))
    (hn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ v x)
    (hne : ¬ v =ᵐ[volume.restrict Ω] 0)
    (hw : ∀ w : H01 Ω, laplaceBilin Ω u w =
      ∫ x in Ω, v x ^ p * (w : H1amb Ω) 0 x) :
    (∀ x ∈ Ω, -(∑ i, partialD i (partialD i v) x) = v x ^ p) ∧
    ∀ x ∈ Ω, 0 < v x := by
  have hg : ContinuousOn (fun x => v x ^ p) (closure Ω) :=
    hcl.rpow_const fun _ _ => Or.inr (by linarith)
  have hg2 : MemLp (fun x => v x ^ p) 2 (volume.restrict Ω) := by
    apply (memLp_two_iff_integrable_sq
      ((hg.mono subset_closure).aestronglyMeasurable ho.measurableSet)).mpr
    exact ((hg.pow 2).integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have he := poisson_pointwise_of_weak ho u (hg2.toLp _) hv (hg.mono subset_closure)
    hvu hg2.coeFn_toLp.symm (fun w => (hw w).trans (integral_congr_ae (by
      filter_upwards [hg2.coeFn_toLp] with x hx
      rw [hx])))
  refine ⟨he, Embedding.power_solution_pos hd ho hc hv ?_ ?_ he⟩
  · have hmax := eqOn_of_ae_eq_of_continuousOn ho
      (hv.continuousOn.sup continuousOn_const) hv.continuousOn
      (show (fun x => max (v x) 0) =ᵐ[volume.restrict Ω] v from
        hn.mono fun _ hx => max_eq_left hx)
    exact fun x hx => (le_max_right (v x) 0).trans_eq (hmax hx)
  · by_contra! hz
    exact hne ((ae_restrict_mem ho.measurableSet).mono fun x hx => hz x hx)

open EllipticPdes.Embedding

/-- Apply the classical upgrade directly to the data from the variational theorem.
The remaining regularity input is a continuous representative which is C² inside. -/
theorem power_classical_of_rellich {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : IsPreconnected Ω)
    (hd : 2 < d) (hq : ((2 : ℝ≥0) : ℝ)⁻¹ - (d : ℝ)⁻¹ ≤ (q : ℝ)⁻¹)
    (hq2 : 2 < (q : ℝ)) (u : H01 Ω) (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    let T := rellichEmbL ho.measurableSet hb hd hq
    0 < ‖T u‖ → (∀ᵐ x ∂volume.restrict Ω, 0 ≤ T u x) →
    (∀ w : H01 Ω, laplaceBilin Ω u w =
      ∫ x in Ω, T u x ^ ((q : ℝ) - 1) * T w x) →
    v =ᵐ[volume.restrict Ω] ⇑(T u) → ContDiffOn ℝ 2 v Ω →
    ContinuousOn v (closure Ω) →
    (∀ x ∈ Ω, -(∑ i, partialD i (partialD i v) x) = v x ^ ((q : ℝ) - 1)) ∧
    ∀ x ∈ Ω, 0 < v x := by
  intro T hp hn hw hv hi hcl
  have rep (w : H01 Ω) : ⇑(T w) =ᵐ[volume.restrict Ω] ⇑((w : H1amb Ω) 0) :=
    coeFn_sobolevEmbL _ w
  refine power_classical_of_representative ho hb hc (by omega) (by linarith) u hi hcl
    (hv.trans (rep u)) ?_ ?_ ?_
  · filter_upwards [hv, hn] with x hx h
    exact hx.symm ▸ h
  · intro hz
    exact (norm_pos_iff.mp hp) (Lp.ext ((hv.symm.trans hz).trans (Lp.coeFn_zero ℝ _ _).symm))
  · intro w
    refine (hw w).trans (integral_congr_ae ?_)
    filter_upwards [hv, rep w] with x hx hy
    rw [hx, hy]

open Set Metric

/-- Recover the zero boundary values from the Sobolev class. Exterior points
must accumulate at each boundary point so continuity determines the trace. -/
theorem holder_zero_trace_of_grad (hd : 0 < d) (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (he : frontier Ω ⊆ closure (interior Ωᶜ))
    {p : ℝ} (hp : (d : ℝ) < p) (u : H01 Ω)
    (hg : ∀ i : Fin d, MemLp ((u : H1amb Ω) i.succ) (ENNReal.ofReal p)
      (volume.restrict Ω)) :
    ∃ (v : EuclideanSpace ℝ (Fin d) → ℝ) (C : ℝ≥0),
      v =ᵐ[volume.restrict Ω] ⇑((u : H1amb Ω) 0) ∧
      HolderOnWith C (morreyExponent d p) v (closure Ω) ∧
      EqOn v 0 (frontier Ω) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨r, hr⟩ := hb.closure.subset_ball 0
  let B := ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (max r 1)
  have hB : closure Ω ⊆ B := hr.trans (ball_subset_ball (le_max_left _ _))
  have hBo : IsOpen B := isOpen_ball
  have hm := ho.measurableSet
  have hgrad (i : Fin (n + 1)) :
      MemLp (extendL2 hm ((u : H1amb Ω) i.succ)) (ENNReal.ofReal p) volume :=
    ((memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr (hg i)).ae_eq
      (coeFn_extendL2 hm _).symm
  obtain ⟨C, hC⟩ := morrey_ball hd hp 0 (show 0 < max r 1 by positivity)
  obtain ⟨v, hv, hhol⟩ := hC _ _
    ((Lp.memLp (extendL2 hm ((u : H1amb Ω) 0))).restrict B |>.integrable (by norm_num))
    (fun i => (hgrad i).restrict B) (hasWeakGradOn_extendL2 hm u B)
  have hae : v =ᵐ[volume.restrict B] Ω.indicator ⇑((u : H1amb Ω) 0) :=
    hv.trans (ae_restrict_of_ae (coeFn_extendL2 hm _))
  refine ⟨v, _, ?_, hhol.mono hB, ?_⟩
  · filter_upwards [hae.filter_mono (ae_mono (Measure.restrict_mono
      (subset_closure.trans hB) le_rfl)), ae_restrict_mem hm] with x hx hxΩ
    exact hx.trans (indicator_of_mem hxΩ _)
  · have ha : 0 < morreyExponent (n+1) p := by
      have hp0 : 0 < p := lt_trans (by positivity) hp
      exact Real.toNNReal_pos.mpr (sub_pos.mpr ((div_lt_one hp0).mpr hp))
    have hc : ContinuousOn v B := hhol.continuousOn ha
    let E := B ∩ interior Ωᶜ
    have hE : IsOpen E := hBo.inter isOpen_interior
    have hz : EqOn v 0 E := by
      refine eqOn_of_ae_eq_of_continuousOn hE (hc.mono inter_subset_left) continuousOn_const ?_
      filter_upwards [hae.filter_mono (ae_mono (Measure.restrict_mono
        (show E ⊆ B from inter_subset_left) le_rfl)), ae_restrict_mem hE.measurableSet]
        with x hx hxE
      exact hx.trans (indicator_of_notMem (interior_subset hxE.2) _)
    have hz' : EqOn v 0 (B ∩ closure E) :=
      hz.of_subset_closure (hc.mono inter_subset_left) continuousOn_const
        (subset_inter inter_subset_left subset_closure) inter_subset_right
    intro x hx
    have hxB := hB (frontier_subset_closure hx)
    exact hz' ⟨hxB, hBo.inter_closure ⟨hxB, he hx⟩⟩

open EllipticPdes.Extension

/-- Moving down the graph coordinate gives exterior points arbitrarily close
to every boundary point. -/
theorem frontier_approached_from_outside (h : HasC1Boundary Ω) :
    frontier Ω ⊆ closure (interior Ωᶜ) := by
  intro x hx
  obtain ⟨c, hc⟩ := h x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t := min ε c.radius / 2
  have ht : 0 < t := by unfold t; exact half_pos (lt_min hε c.radius_pos)
  have hlt : t < min ε c.radius := half_lt_self (lt_min hε c.radius_pos)
  let y := c.motion.symm (c.motion x + (-t) • EuclideanSpace.single c.dir (1 : ℝ))
  have hy : c.motion y = c.motion x + (-t) • EuclideanSpace.single c.dir (1 : ℝ) :=
    c.motion.apply_symm_apply _
  have hd : dist x y = t := by
    rw [← c.motion.isometry.dist_eq, hy, dist_self_add_right, norm_smul]
    simp [Real.norm_eq_abs, abs_of_pos ht]
  refine ⟨y, ?_, hd.trans_lt (lt_min_iff.mp hlt).1⟩
  have hbelow : c.motion y c.dir < c.graph (c.motion y) := by
    rw [hy, c.graph_indep _ _, c.graph_motion_eq_of_mem_frontier hc hx]
    simp [ht]
  have hball : y ∈ ball x c.radius := by
    rw [mem_ball, dist_comm, hd]
    exact (lt_min_iff.mp hlt).2
  refine mem_interior.mpr ⟨{z | c.motion z c.dir < c.graph (c.motion z)} ∩ ball x c.radius,
    ?_, (isOpen_lt ((EuclideanSpace.proj c.dir : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp
      c.motion.continuous) (c.graph_contDiff.continuous.comp c.motion.continuous)).inter
        isOpen_ball, hbelow, hball⟩
  rintro z ⟨hz, hzb⟩ hzin
  have hm : z ∈ Ω ∩ ball x c.radius := ⟨hzin, hzb⟩
  rw [c.fits_ball hc] at hm
  exact (lt_asymm (a := c.motion z c.dir) (b := c.graph (c.motion z)) hz hm.1)

/-- Morrey gives both the Dirichlet representative and Hölder forcing from
the gradient bound alone. The exponent is 1 − d/p. -/
theorem power_boundary_data_of_grad {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : HasC1Boundary Ω)
    (hd : 2 < d) (hq : ((2 : ℝ≥0) : ℝ)⁻¹ - (d : ℝ)⁻¹ ≤ (q : ℝ)⁻¹)
    (hq2 : 2 < (q : ℝ)) {p : ℝ} (hp : (d : ℝ) < p) (u : H01 Ω)
    (hg : ∀ i : Fin d, MemLp ((u : H1amb Ω) i.succ) (ENNReal.ofReal p)
      (volume.restrict Ω)) :
    let T := rellichEmbL ho.measurableSet hb hd hq
    ∃ (v : EuclideanSpace ℝ (Fin d) → ℝ) (C D : ℝ≥0),
      v =ᵐ[volume.restrict Ω] ⇑(T u) ∧ EqOn v 0 (frontier Ω) ∧
      HolderOnWith C (morreyExponent d p) v (closure Ω) ∧
      HolderOnWith D (morreyExponent d p) (fun x => v x ^ ((q : ℝ) - 1)) (closure Ω) := by
  intro T
  obtain ⟨v, C, hv, hh, hz⟩ := holder_zero_trace_of_grad (by omega) ho hb
    (frontier_approached_from_outside hc) hp u hg
  have ha : 0 < morreyExponent d p :=
    Real.toNNReal_pos.mpr (sub_pos.mpr ((div_lt_one (lt_of_le_of_lt
      (Nat.cast_nonneg _) hp)).mpr hp))
  obtain ⟨D, hD⟩ := holder_power hb.isCompact_closure ha hh
    (show 1 ≤ (q : ℝ) - 1 by linarith)
  have hrep : ⇑(T u) =ᵐ[volume.restrict Ω] ⇑((u : H1amb Ω) 0) := coeFn_sobolevEmbL _ u
  exact ⟨v, C, D, hv.trans hrep.symm, hz, hh, hD⟩

/-- A positive boundary value would make a truncation constant and positive
inside a small ball, with zero extension vanishing on its exterior portion.
The extended truncation has zero weak gradient on the whole ball. -/
theorem boundary_nonpos_of_H01 (hd : 0 < d) (ho : IsOpen Ω) (hc : HasC1Boundary Ω)
    (u : H01 Ω) {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContinuousOn v (closure Ω))
    (he : v =ᵐ[volume.restrict Ω] ⇑((u : H1amb Ω) 0)) {x} (hx : x ∈ frontier Ω) :
    v x ≤ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  by_contra! hp
  let a := v x / 2
  have ha : 0 < a := half_pos hp
  obtain ⟨r, hr, hnear⟩ := Metric.continuousWithinAt_iff.mp
    (hv x (frontier_subset_closure hx)) a ha
  let B := ball x r
  have hB : IsOpen B := isOpen_ball
  have hlarge (y) (hy : y ∈ Ω) (hyB : y ∈ B) : a < v y := by
    have h := hnear (subset_closure hy) hyB
    rw [Real.dist_eq] at h
    unfold a at *
    linarith [(abs_lt.mp h).1]
  obtain ⟨P, hP, hp0, hpg⟩ := exists_mem_H01_posPart_sub_const ho u.2 (le_refl (0 : ℝ))
  obtain ⟨Q, hQ, hq0, hqg⟩ := exists_mem_H01_posPart_sub_const ho u.2 ha.le
  let w : H01 Ω := ⟨P - Q, (H01 Ω).sub_mem hP hQ⟩
  have hm := ho.measurableSet
  have hcoord (j : Fin (n + 1 + 1)) :
      ⇑(extendL2 hm ((w : H1amb Ω) j)) =ᵐ[volume]
        Ω.indicator (fun y => P j y - Q j y) := by
    refine (coeFn_extendL2 hm _).trans ?_
    have hsub := (ae_restrict_iff' hm).mp (Lp.coeFn_sub (P j) (Q j))
    filter_upwards [hsub] with y hy
    by_cases h : y ∈ Ω
    · rw [indicator_of_mem h, indicator_of_mem h]
      exact hy h
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  have hw := hasWeakGradOn_extendL2 hm w B
  have hzero : HasWeakGradOn B (extendL2 hm ((w : H1amb Ω) 0)) (fun _ _ => 0) := by
    refine hw.congr_ae Filter.EventuallyEq.rfl fun i => ?_
    filter_upwards [ae_restrict_of_ae (hcoord i.succ), ae_restrict_mem hB.measurableSet,
      ae_restrict_of_ae ((ae_restrict_iff' hm).mp he),
      ae_restrict_of_ae ((ae_restrict_iff' hm).mp (hpg i)),
      ae_restrict_of_ae ((ae_restrict_iff' hm).mp (hqg i))] with y hy hyB h1 h2 h3
    rw [hy]
    by_cases h : y ∈ Ω
    · have hl := hlarge y h hyB
      rw [indicator_of_mem h, h2 h, h3 h, ← h1 h, ite_eq_left (ha.trans hl),
        ite_eq_left hl, sub_self]
    · exact indicator_of_notMem h _
  obtain ⟨c, hconst⟩ := ae_const_of_hasWeakGradOn_zero hB (convex_ball x r).isPreconnected
    ((Lp.memLp (extendL2 hm ((w : H1amb Ω) 0))).restrict B |>.integrable (by norm_num)) hzero
  have hin : EqOn (fun _ => a) (fun _ => c) (B ∩ Ω) := by
    refine eqOn_of_ae_eq_of_continuousOn (hB.inter ho) continuousOn_const continuousOn_const ?_
    filter_upwards [ae_restrict_of_ae (hcoord 0),
      ae_restrict_mem (hB.inter ho).measurableSet,
      hconst.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)),
      he.filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl)),
      hp0.filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl)),
      hq0.filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))]
      with y hy hyB h1 h2 h3 h4
    have hl := hlarge y hyB.2 hyB.1
    rw [hy, indicator_of_mem hyB.2, h3, h4, ← h2, sub_zero, max_eq_left (ha.trans hl).le,
      max_eq_left (sub_pos.mpr hl).le, sub_sub_cancel] at h1
    exact h1
  have hout : EqOn (fun _ => (0 : ℝ)) (fun _ => c) (B ∩ interior Ωᶜ) := by
    refine eqOn_of_ae_eq_of_continuousOn (hB.inter isOpen_interior)
      continuousOn_const continuousOn_const ?_
    filter_upwards [ae_restrict_of_ae (hcoord 0),
      ae_restrict_mem (hB.inter isOpen_interior).measurableSet,
      hconst.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))]
      with y hy hyB h1
    rw [hy, indicator_of_notMem (interior_subset hyB.2)] at h1
    exact h1
  have hi : a = c := hin.closure continuous_const continuous_const
    (hB.inter_closure ⟨mem_ball_self hr, frontier_subset_closure hx⟩)
  have hext : 0 = c := hout.closure continuous_const continuous_const
    (hB.inter_closure ⟨mem_ball_self hr, frontier_approached_from_outside hc hx⟩)
  exact ha.ne (hext.trans hi.symm)

/-- Every continuous representative of a zero trace Sobolev function
vanishes on the boundary of a C¹ domain. -/
theorem boundary_zero_of_H01 (hd : 0 < d) (ho : IsOpen Ω) (hc : HasC1Boundary Ω)
    (u : H01 Ω) {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContinuousOn v (closure Ω))
    (he : v =ᵐ[volume.restrict Ω] ⇑((u : H1amb Ω) 0)) : EqOn v 0 (frontier Ω) := by
  have hneg : (-v) =ᵐ[volume.restrict Ω] ⇑(((-u : H01 Ω) : H1amb Ω) 0) := by
    rw [Submodule.coe_neg, PiLp.neg_apply]
    filter_upwards [he, Lp.coeFn_neg ((u : H1amb Ω) 0)] with y hy hneg
    simp only [Pi.neg_apply, hneg, hy]
  intro x hx
  exact le_antisymm (boundary_nonpos_of_H01 hd ho hc u hv he hx)
    (neg_nonpos.mp (boundary_nonpos_of_H01 hd ho hc (-u) hv.neg hneg hx))

end EllipticPdes.Regularity
