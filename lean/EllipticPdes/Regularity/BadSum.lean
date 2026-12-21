/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Exterior

/-! # Summing exterior estimates by duality -/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Sum the exterior bounds on disjoint pieces by moving the operator
onto a bounded test supported outside the enlarged cells. -/
theorem bad_sum {ι : Type*} [Countable ι] (S : EucL2 d →L[ℝ] EucL2 d)
    {A B : ι → Set E} (ha : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A))
    (hb : ∀ i, MeasurableSet (B i)) (b : EucL2 d)
    (hz : ∀ᵐ x ∂volume, x ∉ ⋃ i, A i → b x = 0)
    {f : E → ℝ} (hf : Integrable f volume) {K : ℝ} (hk : 0 ≤ K)
    (hpiece : ∀ i, ∀ v : EucL2 d, ⇑v =ᵐ[volume] (A i).indicator b →
      (∫⁻ x in (B i)ᶜ, ENNReal.ofReal |ContinuousLinearMap.adjoint S v x|) ≤
        ENNReal.ofReal (K * ∫ x in A i, |f x|))
    {U : Set E} (hu : MeasurableSet U) (ht : volume U ≠ ⊤)
    (hout : ∀ i, Disjoint U (B i)) :
    (∫⁻ x in U, ENNReal.ofReal |ContinuousLinearMap.adjoint S b x|) ≤
      ENNReal.ofReal (K * ∫ x, |f x|) := by
  obtain ⟨g, hg, hg', _, he⟩ := bounded_sign_test (ContinuousLinearMap.adjoint S b) hu ht
  rw [he, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  let p := fun x => ⟪S g x, b x⟫
  have hp := L2.integrable_inner (𝕜 := ℝ) (S g) b
  have hU := MeasurableSet.iUnion ha
  have heq : (∫ x, p x) = ∫ x in ⋃ i, A i, p x := by
    rw [← integral_indicator hU]
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    by_cases h : x ∈ ⋃ i, A i
    · rw [indicator_of_mem h]
    · simp [indicator_of_notMem h, p, hx h]
  rw [heq]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (setIntegral_le_integral (s := ⋃ i, A i)
    hf.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)) hk)
  refine hasSum_le (fun i => ?_) (hasSum_integral_iUnion ha hd hp.integrableOn)
    ((hasSum_integral_iUnion ha hd hf.abs.integrableOn).mul_left K)
  let hv := (Lp.memLp b).indicator (ha i).nullMeasurableSet
  let v := hv.toLp _
  have hv' : ⇑v =ᵐ[volume] (A i).indicator b := hv.coeFn_toLp
  have hpair : (∫ x in A i, p x) = ⟪g, ContinuousLinearMap.adjoint S v⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, ← integral_indicator (ha i)]
    apply integral_congr_ae
    filter_upwards [hv'] with x hx
    rw [hx]
    by_cases h : x ∈ A i <;> simp [h, p]
  rw [hpair, L2.inner_def]
  let w := ContinuousLinearMap.adjoint S v
  have hi := (L2.integrable_inner (𝕜 := ℝ) g w).abs
  refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hk (integral_nonneg fun _ =>
    abs_nonneg _))).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
  refine le_trans ?_ (hpiece i v hv')
  rw [← lintegral_indicator (hb i).compl]
  apply lintegral_mono_ae
  filter_upwards [hg, hg'] with x hx hx'
  rw [RCLike.inner_apply, conj_trivial, abs_mul]
  by_cases h : x ∈ B i
  · have h0 := hx (fun he => disjoint_left.mp (hout i) he h)
    simp [h, h0]
  · rw [indicator_of_mem (mem_compl h)]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (abs_nonneg _) hx')

/-- The exterior estimate survives a countable disjoint decomposition.
The covering balls may overlap. -/
theorem bad_exterior {ι : Type*} [Countable ι] (S : EucL2 d →L[ℝ] EucL2 d)
    {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ (x : E) (r : ℝ), 0 < r → ∀ b : EucL2 d,
      (∀ᵐ y ∂volume, y ∉ ball x r → b y = 0) → (∫ y in ball x r, b y) = 0 →
      (∫⁻ y in (ball x (4 * r))ᶜ, ENNReal.ofReal |ContinuousLinearMap.adjoint S b y|) ≤
        ENNReal.ofReal (K * ∫ y in ball x r, |b y|))
    {A : ι → Set E} (ha : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A))
    {x : ι → E} {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ i, A i ⊆ ball (x i) (r i))
    (b : EucL2 d) (hz : ∀ᵐ y ∂volume, y ∉ ⋃ i, A i → b y = 0)
    {f : E → ℝ} (hf : Integrable f volume)
    (hm : ∀ i, (∫ y in A i, b y) = 0)
    (hl : ∀ i, (∫ y in A i, |b y|) ≤ 2 * ∫ y in A i, |f y|) :
    (∫⁻ y in (⋃ i, ball (x i) (4 * r i))ᶜ, ENNReal.ofReal |ContinuousLinearMap.adjoint S b y|) ≤
      ENNReal.ofReal (K * 2 * ∫ y, |f y|) := by
  let B := fun i => ball (x i) (4 * r i)
  let U := (⋃ i, B i)ᶜ
  let V := fun n : ℕ => U ∩ ball (0 : E) n
  have hu : U = ⋃ n, V n := by simp [V, ← inter_iUnion, iUnion_ball_nat]
  have hv : Monotone V := fun _ _ hn => inter_subset_inter_right _ (ball_subset_ball
    (Nat.cast_le.mpr hn))
  change (∫⁻ y in U, ENNReal.ofReal |ContinuousLinearMap.adjoint S b y|) ≤ _
  rw [hu, setLIntegral_iUnion_of_directed _ hv.directed_le]
  apply iSup_le
  intro n
  refine bad_sum S ha hd (B := B) (fun _ => measurableSet_ball) b hz hf
    (mul_nonneg hk (by norm_num)) ?_
    (((MeasurableSet.iUnion fun i => (measurableSet_ball : MeasurableSet (B i))).compl).inter
      measurableSet_ball)
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne ?_
  · intro i v he
    have hs : ∀ᵐ y ∂volume, y ∉ ball (x i) (r i) → v y = 0 := by
      filter_upwards [he] with y hy hn
      rw [hy, indicator_of_notMem (fun h' => hn (hc i h'))]
    have eq (p : ℝ → ℝ) (hp : p 0 = 0) :
        (∫ y in ball (x i) (r i), p (v y)) = ∫ y in A i, p (b y) := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator (ha i)]
      apply integral_congr_ae
      filter_upwards [he] with y hy
      by_cases ha' : y ∈ A i
      · simp [hy, ha', hc i ha']
      · by_cases h' : y ∈ ball (x i) (r i) <;> simp [hy, ha', h', hp]
    refine (h _ _ (hr i) v hs ((eq id rfl).trans (hm i))).trans ?_
    rw [eq abs abs_zero, mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hl i) hk)
  · intro i
    exact disjoint_left.mpr fun _ hy hi => hy.1 (mem_iUnion.mpr ⟨i, hi⟩)

end EllipticPdes.Regularity
