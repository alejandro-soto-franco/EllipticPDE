/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.FrozenTest
public import EllipticPdes.Regularity.Boundary.ChartEnergy
public import EllipticPdes.Regularity.Boundary.PatchClosure

/-! # Absorbing the weighted coefficient error -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticPdes.Sobolev Metric
open scoped Topology RealInnerProductSpace NNReal ENNReal
open Set Filter EllipticPdes.Extension
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- Each component is dominated by a sum of absolute values.
Cauchy gives one dimension factor for each summation. -/
theorem flux_norm_domination (P Y Q : FluxL2 d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : ∀ j, ∀ᵐ x ∂volume, |P j x| ≤
      a * (∑ i, |Y i x|) + b * (∑ i, |Q i x|)) :
    ‖P‖ ≤ 2 * (d+1 : ℝ) * (a * ‖Y‖ + b * ‖Q‖) := by
  let n := (d+1 : ℝ)
  let S := fun (V : FluxL2 d) (x : E) => ∑ i, (V i x)^2
  have hi (V : FluxL2 d) : Integrable (S V) volume :=
    integrable_finsetSum _ fun i _ => (Lp.memLp (V i)).integrable_sq
  have hs (V : FluxL2 d) : (∫ x, S V x) = ‖V‖^2 := by
    unfold S
    rw [PiLp.norm_sq_eq_of_L2, integral_finsetSum _ (fun i _ => (Lp.memLp (V i)).integrable_sq)]
    exact Finset.sum_congr rfl fun i _ => (L2.norm_sq_eq_integral_sq _).symm
  have hc (V : FluxL2 d) (x : E) : (∑ i, |V i x|)^2 ≤ n * S V x := by
    simpa [n,S,Finset.sum_const,nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => |V i x|)
  have h (j) : ‖P j‖^2 ≤ 2 * n * (a^2 * ‖Y‖^2 + b^2 * ‖Q‖^2) := by
    have hu := ((hi Y).const_mul (a^2)).add ((hi Q).const_mul (b^2))
    rw [L2.norm_sq_eq_integral_sq, ← hs, ← hs, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi Y).const_mul _) ((hi Q).const_mul _), ← integral_const_mul]
    apply integral_mono_ae (Lp.memLp (P j)).integrable_sq (hu.const_mul _)
    filter_upwards [he j] with x hx
    have ht := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at ht
    simp only [Pi.add_apply]
    refine ht.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left (hc Y x) (sq_nonneg a),
      mul_le_mul_of_nonneg_left (hc Q x) (sq_nonneg b),
      sq_nonneg (a * (∑ i, |Y i x|) - b * (∑ i, |Q i x|))]
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum (s := Finset.univ) fun j _ => h j).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  change n * (2 * n * _) ≤ (2 * n * _)^2
  rw [mul_pow (2*n)]
  have ha' := mul_nonneg ha (norm_nonneg Y)
  have hb' := mul_nonneg hb (norm_nonneg Q)
  have hl : a^2 * ‖Y‖^2 + b^2 * ‖Q‖^2 ≤ (a*‖Y‖ + b*‖Q‖)^2 := by
    nlinarith [mul_nonneg ha' hb']
  rw [← mul_assoc]
  exact mul_le_mul (by nlinarith [sq_nonneg n]) hl (by positivity) (sq_nonneg _)


/-- Test with the squared cutoff. The coefficient error needs only one
factor of χ because the other stays on the test gradient. -/
theorem weighted_test {U : Set E} (hu : MeasurableSet U)
    {H D W V T Z P : FluxL2 d} {χ : E → ℝ}
    (hw : ∀ φ, ∀ t : IsTestFn U φ, ⟪W, testGradient t⟫ = 0)
    (ht : T ∈ (patchGradients U).topologicalClosure)
    (hc : ∀ x, |χ x| ≤ 1)
    (hv : ∀ i, ∀ᵐ x ∂volume, V i x = χ x * H i x + Z i x)
    (he : ∀ i, ∀ᵐ x ∂volume, T i x = χ x * (V i x + Z i x))
    (hp : ∀ i, ⇑(P i) =ᵐ[volume] U.indicator (fun x => χ x * (H i x - D i x))) :
    ‖V‖ ≤ ‖D-W‖ + ‖P‖ + ‖Z‖ := by
  have hz : ⟪W,T⟫ = 0 := by
    have hs : ((patchGradients U).topologicalClosure : Set (FluxL2 d)) ⊆
        {Y | ⟪W,Y⟫ = 0} := by
      rw [Submodule.topologicalClosure_coe]
      apply closure_minimal _ (isClosed_eq (by fun_prop) continuous_const)
      rintro _ ⟨φ,t,rfl⟩
      exact hw φ t
    exact hs ht
  have hn : ‖T‖ ≤ ‖V + Z‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_le_sum
    intro i _
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine le_trans (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) ?_) (one_mul _).le
    filter_upwards [he i, Lp.coeFn_add (V i) (Z i)] with x hx hy
    change ‖T i x‖ ≤ 1 * ‖(V i + Z i) x‖
    rw [hx, hy, Pi.add_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _)
  have hid : ⟪H,T⟫ = ⟪V-Z,V+Z⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [PiLp.sub_apply, PiLp.add_apply, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv i, he i, Lp.coeFn_sub (V i) (Z i),
      Lp.coeFn_add (V i) (Z i)] with x hx hy hu ha
    simp only [RCLike.inner_apply, conj_trivial, hu, ha, Pi.sub_apply, Pi.add_apply, hy, hx]
    ring
  have hpair : ⟪H-D,T⟫ = ⟪P,V+Z⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [PiLp.sub_apply, PiLp.add_apply, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp i, he i, Lp.coeFn_sub (H i) (D i), Lp.coeFn_add (V i) (Z i),
      patch_zero_outside hu ht i] with x hx hy hs ha ho
    simp only [RCLike.inner_apply, conj_trivial, hs, ha, Pi.sub_apply, Pi.add_apply,hx]
    by_cases hm : x ∈ U
    · rw [Set.indicator_of_mem hm,hy]
      ring
    · rw [Set.indicator_of_notMem hm,ho hm,mul_zero,zero_mul]
  have hb := add_le_add ((real_inner_le_norm (D-W) T).trans
    (mul_le_mul_of_nonneg_left (hn.trans (norm_add_le _ _)) (norm_nonneg _)))
    ((real_inner_le_norm P (V+Z)).trans
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)))
  rw [← hpair, inner_sub_left, inner_sub_left, hz, sub_zero, ← add_mul] at hb
  rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm Z V,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hid
  by_contra! h
  have hpos : 0 < ‖V‖ + ‖Z‖ := by
    linarith [norm_nonneg (D-W), norm_nonneg P, norm_nonneg Z]
  nlinarith [mul_pos (sub_pos.mpr h) hpos]

/-- A small patch absorbs the weighted quotient term. The constants
are independent of the step, including steps arbitrarily close to zero. -/
theorem weighted_absorption {U : Set E} (hu : MeasurableSet U)
    {H D W V T Z Q : FluxL2 d} {χ : E → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 4 * (d+1 : ℝ) * a ≤ 1)
    (hw : ∀ φ, ∀ t : IsTestFn U φ, ⟪W, testGradient t⟫ = 0)
    (ht : T ∈ (patchGradients U).topologicalClosure)
    (hχ : AEStronglyMeasurable χ volume) (hc : ∀ x, |χ x| ≤ 1)
    (hv : ∀ i, ∀ᵐ x ∂volume, V i x = χ x * H i x + Z i x)
    (he : ∀ i, ∀ᵐ x ∂volume, T i x = χ x * (V i x + Z i x))
    (herr : ∀ j, ∀ᵐ x ∂volume.restrict U, |D j x - H j x| ≤
      a * (∑ i, |H i x|) + b * (∑ i, |Q i x|)) :
    ‖V‖ ≤ 2 * ‖D-W‖ + 4 * (d+1 : ℝ) * b * ‖Q‖ + 3 * ‖Z‖ := by
  let e := fun j => U.indicator (fun x => χ x * (H j x - D j x))
  have hm (j) : MemLp (e j) 2 volume := by
    have hmχ : MemLp χ ∞ volume := memLp_top_of_bound hχ 1 (ae_of_all _ hc)
    have hi : MemLp (fun x => χ x * (H j x - D j x)) 2 volume :=
      hmχ.fun_mul ((Lp.memLp (H j)).sub (Lp.memLp (D j)))
    exact hi.indicator hu.nullMeasurableSet
  let P : FluxL2 d := WithLp.toLp 2 fun i => (hm i).toLp _
  have hp (i) : ⇑(P i) =ᵐ[volume] e i := (hm i).coeFn_toLp
  have h := weighted_test hu hw ht hc hv he hp
  have hbound : ‖P‖ ≤ 2 * (d+1 : ℝ) * (a * ‖V-Z‖ + b * ‖Q‖) := by
    apply flux_norm_domination _ _ _ ha hb
    intro j
    filter_upwards [hp j, (ae_restrict_iff' hu).mp (herr j), ae_all_iff.mpr hv,
      ae_all_iff.mpr (fun i => Lp.coeFn_sub (V i) (Z i))] with x hx hy hz hsub
    rw [hx]
    by_cases hx' : x ∈ U
    · have heq : |χ x| * (∑ i, |H i x|) = ∑ i, |(V-Z) i x| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [PiLp.sub_apply,hsub i,Pi.sub_apply,hz i,add_sub_cancel_right,abs_mul]
      unfold e
      rw [indicator_of_mem hx', abs_mul, abs_sub_comm]
      refine (mul_le_mul_of_nonneg_left (hy hx') (abs_nonneg _)).trans ?_
      rw [mul_add, mul_left_comm, heq]
      exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) (hc x))
    · unfold e
      rw [indicator_of_notMem hx',abs_zero]
      positivity
  have ht' := mul_le_mul_of_nonneg_left (norm_sub_le V Z) ha
  have hl := h.trans (add_le_add_left (add_le_add_right (hbound.trans
    (mul_le_mul_of_nonneg_left (add_le_add_left ht' _) (by positivity))) _) _)
  linarith [mul_le_mul_of_nonneg_right hs (add_nonneg (norm_nonneg V) (norm_nonneg Z))]

/-- A normalised shear gives the coefficient bounds used in absorption. -/
theorem chart_quotient_defect (c : CkChart (d+1) 3) (hc : c.dir = 0)
    (hn : ∀ i j, shearMatrix 0 c.graph 0 i j = if i = j then 1 else 0)
    {K : Set E} (hk : IsCompact K) :
    ∃ L : ℝ≥0, ∀ {r : ℝ}, ball 0 (2*r) ⊆ K → ∀ (k : Fin d) {h : ℝ}, |h| < r →
    ∀ (F Q : FluxL2 d) (g : Fin (d+1) → E → ℝ),
    (∀ i, ∀ᵐ x ∂volume, x ∈ halfBall d (2*r) → F i x = chartFlux c.graph g i x) →
    (∀ i, ∀ᵐ x ∂volume, x ∈ halfBall d (2*r) → Q i x = shearGrad 0 c.graph g i x) →
    let H := quotientGradient Q k h
    let D := quotientGradient F k h
    ∀ j, ∀ᵐ x ∂volume.restrict (halfBall d r), |D j x - H j x| ≤
      (L : ℝ) * (2*r) * (∑ i, |H i x|) + L * (∑ i, |Q i x|) := by
  have ha := chart_scale c hk
  rw [hc] at ha
  obtain ⟨L,hl⟩ := ha
  refine ⟨L,?_⟩
  intro r hr k h hh F Q g hF hQ H D j
  have hpos := (abs_nonneg h).trans_lt hh
  have hs : ball (0 : E) r ⊆ ball 0 (2*r) := ball_subset_ball (by linarith)
  have hv (x : E) (hx : x ∈ ball 0 r) : x + hshift k.succ h ∈ K := by
    apply hr
    rw [mem_ball_zero_iff]
    refine (norm_add_le _ _).trans_lt ?_
    rw [show ‖hshift k.succ h‖ = |h| by simp [hshift, norm_smul]]
    linarith [mem_ball_zero_iff.mp hx]
  filter_upwards [ae_restrict_mem (measurableSet_halfBall d r), quotient_patch_ae k hh hF j,
    ae_all_iff.mpr (quotient_patch_ae k hh hQ), ae_restrict_of_ae (ae_all_iff.mpr hQ)]
      with x hx hd hg hq
  let G := fun y i => shearGrad 0 c.graph g i y
  have he := frozen_flux_remainder (A := shearMatrix 0 c.graph) (z := 0) (x := x)
    (v := hshift k.succ h) (h := h) (r := r) (L := L) j G (fun _ => 0)
    (fun i => hl 0 r (hs.trans hr) k h hv x hx.1 i j)
  simp only [mul_zero,Finset.sum_const_zero,sub_zero,abs_zero,add_zero,hn,ite_mul,
    one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at he
  unfold D H
  simp only [hd,hg,fun i => hq i ⟨hs hx.1,hx.2⟩]
  exact he.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith : r + |h| ≤ 2*r) L.coe_nonneg)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)) _)

/-- On a sufficiently small normalised patch the weak equation alone
bounds the tangential quotients in L². Neither the cutoff constant A
nor the right hand side depends on the step. -/
theorem chart_tangential_energy (c : CkChart (d+1) 3) (hc : c.dir = 0)
    (hn : ∀ i j, shearMatrix 0 c.graph 0 i j = if i = j then 1 else 0)
    {K : Set E} (hk : IsCompact K) :
    ∃ L : ℝ≥0, ∀ {r : ℝ}, 0 < r → ball 0 (2*r) ⊆ K →
    4 * (d+1 : ℝ) * (L * (2*r)) ≤ 1 →
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {Ω : Set E}, halfBall d (2*r) ⊆ shear 0 c.graph ⁻¹' Ω →
    ∀ {g : Fin (d+1) → E → ℝ} {f : E → ℝ},
    (∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x in Ω, ∑ i, g i x * partialD i ψ x = ∫ x in Ω, f x * ψ x) →
    AEStronglyMeasurable (f ∘ shear 0 c.graph) volume →
    ∀ {B : ℝ}, 0 ≤ B → ∀ a : ℝ, (∀ x ∈ halfBall d (2*r), |f (shear 0 c.graph x) - a| ≤ B) →
    ∀ (Q : FluxL2 d) {u : EucL2 (d+1)},
    (∀ i, ∀ᵐ x ∂volume, x ∈ halfBall d (2*r) → Q i x = shearGrad 0 c.graph g i x) →
    (∀ i, HasWeakDeriv i u (Q i)) →
    (∀ᵐ x ∂volume, x 0 < 0 → u x = 0 ∧ ∀ i, Q i x = 0) →
    ∀ (k : Fin d) (h : ℝ), |h| < r →
    (∑ i, ∫ x in halfBall d (r/2), (diffQuot k.succ h (Q i) x)^2) ≤
      (2 * (B * Real.sqrt (volume.real (halfBall d (2*r)))) +
        4 * (d+1 : ℝ) * L * ‖Q‖ + A * ‖Q k.succ‖)^2 := by
  obtain ⟨L,hdef⟩ := chart_quotient_defect c hc hn hk
  obtain ⟨_,hl⟩ := local_flux c hc hn hk
  refine ⟨L,?_⟩
  intro r hr hK hs
  obtain ⟨A,hA,hi⟩ := quotient_inner_energy (d := d) hr
  refine ⟨A,hA,?_⟩
  intro Ω hpatch g f hw hf B hb a ho Q u hg hq hz k h hh
  obtain ⟨F,hF,_,_⟩ := hl _ (by positivity) hK Q g hg
  have hind := c.graph_indep
  rw [hc] at hind
  have hshift' : r + ‖hshift k.succ h‖ ≤ 2*r := by
    rw [show ‖hshift k.succ h‖ = |h| by simp [hshift, norm_smul]]
    linarith
  obtain ⟨W,_,hm,ht⟩ := quotient_patch_projection k h a hshift'
    (c.graph_contDiff.of_le (by norm_num)) hind hpatch hw hf hb ho F F (fun _ => 0) hF
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),integral_zero,
    Finset.sum_const_zero,Real.sqrt_zero,add_zero] at hm
  apply hi hq hz k h
  intro V T Z χ hT hχ hc' hv he
  have hu := weighted_absorption (measurableSet_halfBall d r) (by positivity) L.coe_nonneg
    hs ht hT hχ hc' hv he (hdef hK k hh F Q g hF hg)
  exact hu.trans (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hm
    (by norm_num)) _) _)

end EllipticPdes.Regularity
