/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.GoodPart
public import EllipticPdes.Regularity.BadSum

/-! # Exceptional volume and exterior mass for the dyadic decomposition -/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric EllipticPdes.Analysis.FrechetKolmogorov
open scoped ENNReal
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Volume ratio for the fourfold dilation of the covering ball. -/
def coverRatio (d : ℕ) : ℝ :=
  (4 * (Real.sqrt d + 1)) ^ d *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)

theorem dyadic_cover (hd : 0 < d) {a : Set E} (ha : a ∈ dyadicGrid d) :
    ∃ x : E, ∃ r : ℝ, 0 < r ∧ a ⊆ ball x r ∧
      volume (ball x (4 * r)) = ENNReal.ofReal (coverRatio d) * volume a := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨⟨m,k⟩, rfl⟩ := ha
  let r := (2 : ℝ) ^ m
  have hr : 0 < r := by unfold r; positivity
  have hn : (cube r k).Nonempty := by
    by_contra! he
    have hv := volume_real_cube hr.le k
    rw [he, measureReal_empty] at hv
    exact (by positivity : 0 < r ^ d).ne hv
  obtain ⟨x,h⟩ := hn
  refine ⟨x, (Real.sqrt d + 1) * r, by positivity, ?_, ?_⟩
  · intro y hy
    rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
    have hl : (∑ i, ‖(y - x) i‖ ^ 2) ≤ ∑ _ : Fin d, r ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (coord_dist_lt_of_mem_cube hy h i).le 2
    refine lt_of_le_of_lt (Real.sqrt_le_sqrt hl) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]
    linarith
  · change volume _ = _ * volume (cube r k)
    rw [Measure.addHaar_ball _ _ (by positivity), finrank_euclideanSpace_fin, volume_cube,
      ← mul_assoc, mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr.le,
      coverRatio, ENNReal.ofReal_mul (by positivity), Measure.real,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    ac_rfl

/-- The bad part has controlled exterior mass and the good part has
controlled energy, with a common exceptional set for all cubes. -/
theorem dyadic_exterior (hd : 0 < d) (S : EucL2 d →L[ℝ] EucL2 d)
    {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ (x : E) (r : ℝ), 0 < r → ∀ b : EucL2 d,
      (∀ᵐ y ∂volume, y ∉ ball x r → b y = 0) → (∫ y in ball x r, b y) = 0 →
      (∫⁻ y in (ball x (4 * r))ᶜ, ENNReal.ofReal |ContinuousLinearMap.adjoint S b y|) ≤
        ENNReal.ofReal (K * ∫ y in ball x r, |b y|))
    {f : E → ℝ} (hc : Continuous f) (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    {t : ℝ} (ht : 0 < t) :
    ∃ (G : EucL2 d) (U : Set E), MeasurableSet U ∧
      ‖G‖ ^ 2 ≤ 2 ^ d * t * (∫ x, |f x|) ∧
      ENNReal.ofReal t * volume U ≤ ENNReal.ofReal (coverRatio d) *
        ENNReal.ofReal (∫ x, |f x|) ∧
      (∫⁻ x in Uᶜ, ENNReal.ofReal |ContinuousLinearMap.adjoint S (hf₂.toLp f - G) x|) ≤
        ENNReal.ofReal (K * 2 * ∫ x, |f x|) := by
  obtain ⟨T, hs, hc', hd', g, _, hg, _, ho, he, hm⟩ := dyadic_good_part hd hc hf ht
  have : Countable T := hc'.to_subtype
  let A := fun a : T => a.val
  have ha (a : T) : MeasurableSet (A a) ∧ volume (A a) ≠ ⊤ := by
    obtain ⟨p, hp⟩ := hs a.property
    unfold A
    rw [← hp]
    exact ⟨measurableSet_cube _ _, volume_cube_ne_top _ _⟩
  have hp : Pairwise (Function.onFun Disjoint A) :=
    fun a b hn => hd' a.property b.property (fun he => hn (Subtype.ext he))
  choose x r hr hx hv using fun a : T => dyadic_cover hd (hs a.property)
  let G := hg.toLp g
  let b := hf₂.toLp f - G
  have hb : ⇑b =ᵐ[volume] fun y => f y - g y :=
    (Lp.coeFn_sub _ _).trans (hf₂.coeFn_toLp.sub hg.coeFn_toLp)
  refine ⟨G, ⋃ a, ball (x a) (4 * r a), MeasurableSet.iUnion fun _ => measurableSet_ball,
    ?_, ?_, ?_⟩
  · rw [L2.norm_sq_eq_integral_sq]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) he
    filter_upwards [hg.coeFn_toLp] with y hy
    exact congrArg (fun z : ℝ => z ^ 2) hy
  · rw [ofReal_integral_eq_lintegral_ofReal hf.abs (Filter.Eventually.of_forall
      fun _ => abs_nonneg _)]
    refine enlarged_cells (fun a => (ha a).1) hp ?_ (fun a => (hv a).le)
    intro a
    rw [← ofReal_integral_eq_lintegral_ofReal hf.abs.integrableOn
      (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
    have hh := ENNReal.ofReal_le_ofReal (hm _ a.property).1.le
    rwa [ENNReal.ofReal_mul ht.le, Measure.real, ENNReal.ofReal_toReal (ha a).2] at hh
  · refine bad_exterior S hk h (fun a => (ha a).1) hp hr hx b ?_ hf ?_ ?_
    · filter_upwards [hb] with y hy hn
      rw [hy, ho y (by simpa [A, sUnion_eq_iUnion] using hn), sub_self]
    · intro a
      exact (integral_congr_ae (ae_restrict_of_ae hb)).trans (hm _ a.property).2.1
    · intro a
      refine le_trans (le_of_eq (integral_congr_ae ?_)) (hm _ a.property).2.2
      filter_upwards [ae_restrict_of_ae hb] with y hy
      exact congrArg abs hy

/-- Weak estimate at level 2t. The three terms pay for the enlarged
cubes, the energy of the good part and the exterior mass. -/
theorem weak_of_decomposition (S : EucL2 d →L[ℝ] EucL2 d) (hs : ‖S‖ ≤ 1)
    (F G : EucL2 d) {U : Set E} (hu : MeasurableSet U)
    {t m K : ℝ} (ht : 0 < t) (hk : 0 ≤ K)
    (he : ‖G‖ ^ 2 ≤ 2 ^ d * t * m)
    (hv : ENNReal.ofReal t * volume U ≤ ENNReal.ofReal (coverRatio d) * ENNReal.ofReal m)
    (hb : (∫⁻ x in Uᶜ, ENNReal.ofReal |ContinuousLinearMap.adjoint S (F - G) x|) ≤
      ENNReal.ofReal (K * 2 * m)) :
    ENNReal.ofReal t * volume {x | 2 * t < |ContinuousLinearMap.adjoint S F x|} ≤
      ENNReal.ofReal (coverRatio d + 2 ^ d + K * 2) * ENNReal.ofReal m := by
  let T := ContinuousLinearMap.adjoint S
  let A := {x | 2 * t < |T F x|}
  have ha : MeasurableSet A :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable (T F)).measurable.norm
  have hn : ‖T G‖ ≤ ‖G‖ := (T.le_opNorm G).trans (by
    unfold T
    rw [ContinuousLinearMap.adjoint.norm_map]
    simpa using mul_le_mul_of_nonneg_right hs (norm_nonneg G))
  have hi := ((Lp.memLp (T G)).integrable_sq).div_const t
  have hq : (∫⁻ x, ENNReal.ofReal ((T G x)^2 / t)) ≤ ENNReal.ofReal (2 ^ d * m) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
      fun x => div_nonneg (sq_nonneg _) ht.le), integral_div, ← L2.norm_sq_eq_integral_sq]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ ht, mul_right_comm]
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans he
  have ht' : ENNReal.ofReal t * volume (A ∩ Uᶜ) ≤
      ENNReal.ofReal (2 ^ d * m) + ENNReal.ofReal (K * 2 * m) := by
    rw [← setLIntegral_const]
    refine le_trans ?_ (add_le_add (le_trans (setLIntegral_le_lintegral (A ∩ Uᶜ) _) hq)
      (le_trans (lintegral_mono_set (show A ∩ Uᶜ ⊆ Uᶜ from inter_subset_right)) hb))
    rw [← lintegral_add_left (by fun_prop)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (ha.inter hu.compl),
      ae_restrict_of_ae (Lp.coeFn_sub (T F) (T G))] with x hx hx'
    change _ ≤ _ + ENNReal.ofReal |T (F - G) x|
    rw [map_sub, hx', Pi.sub_apply, ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hlarge : 2 * t < |T F x| := hx.1
    by_cases h : t ≤ |T G x|
    · refine le_trans ((le_div_iff₀ ht).mpr ?_) (le_add_of_nonneg_right (abs_nonneg _))
      rw [← sq_abs, ← sq]
      exact pow_le_pow_left₀ ht.le h 2
    · linarith [abs_sub_abs_le_abs_sub (T F x) (T G x), div_nonneg (sq_nonneg (T G x)) ht.le]
  have hc : 0 ≤ coverRatio d := by unfold coverRatio; positivity
  refine le_trans (mul_le_mul_right ((measure_mono (show A ⊆ U ∪ A ∩ Uᶜ by
    intro x hx
    exact (em (x ∈ U)).imp_right fun h => ⟨hx,h⟩)).trans
    (measure_union_le _ _)) _) ?_
  rw [mul_add]
  refine (add_le_add hv ht').trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ d),
    ENNReal.ofReal_mul (by positivity : 0 ≤ K * 2),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hc (by positivity)]
  ring

open EllipticPdes.Sobolev EllipticPdes.Classical

/-- Weak type (1,1) for the adjoint of a distributional Poisson solver
on continuous inputs in L¹ ∩ L². -/
theorem poisson_weak (i j : Fin d) :
    ∃ (S : EucL2 d →L[ℝ] EucL2 d) (C : ℝ), ‖S‖ ≤ 1 ∧ 0 ≤ C ∧
      (∀ (f : EucL2 d) (φ : E → ℝ), IsTestFn Set.univ φ →
        -(∫ x, S f x * laplacianSum φ x) = ∫ x, f x * partialD i (partialD j φ) x) ∧
      ∀ {f : E → ℝ}, Continuous f → Integrable f volume → ∀ (hf : MemLp f 2 volume)
        {t : ℝ}, 0 < t →
        ENNReal.ofReal t * volume {x | 2 * t < |ContinuousLinearMap.adjoint S (hf.toLp f) x|} ≤
          ENNReal.ofReal C * ENNReal.ofReal (∫ x, |f x|) := by
  obtain ⟨S, K, hs, hk, he, h⟩ := poisson_exterior i j
  have hc : 0 ≤ coverRatio d := by unfold coverRatio; positivity
  refine ⟨S, coverRatio d + 2 ^ d + K * 2, hs, by positivity, he, ?_⟩
  intro f hcont hi hf t ht
  obtain ⟨G, U, hu, hg, hv, hb⟩ :=
    dyadic_exterior (Nat.zero_lt_of_lt i.isLt) S hk h hcont hi hf ht
  exact weak_of_decomposition S hs _ G hu ht hk hg hv hb

end EllipticPdes.Regularity
