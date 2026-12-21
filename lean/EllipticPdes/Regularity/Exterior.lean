/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.BadCells

/-! # Exterior L¹ control for the adjoint Poisson Hessian -/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric EllipticPdes.Sobolev EllipticPdes.Classical
open scoped ENNReal RealInnerProductSpace
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A signed indicator realises the absolute mass as a Hilbert pairing.
Its squared norm is the volume of the set, including the zero set. -/
theorem bounded_sign_test (u : EucL2 d) {A : Set E} (ha : MeasurableSet A)
    (ht : volume A ≠ ⊤) :
    ∃ g : EucL2 d, (∀ᵐ x ∂volume, x ∉ A → g x = 0) ∧
      (∀ᵐ x ∂volume, |g x| ≤ 1) ∧ ‖g‖ ^ 2 = volume.real A ∧
      (∫⁻ x in A, ENNReal.ofReal |u x|) = ENNReal.ofReal ⟪g, u⟫ := by
  let s := fun x => if 0 ≤ u x then (1 : ℝ) else -1
  have hm : Measurable s := Measurable.ite
    (measurableSet_le measurable_const (Lp.stronglyMeasurable u).measurable)
    measurable_const measurable_const
  have hf : MemLp (A.indicator s) 2 volume := by
    apply (memLp_indicator_const 2 ha.nullMeasurableSet (1 : ℝ) (Or.inr ht)).mono
      (hm.indicator ha).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ A <;> simp [hx, s]; split <;> simp
  let g := hf.toLp _
  have he : ⇑g =ᵐ[volume] A.indicator s := hf.coeFn_toLp
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · filter_upwards [he] with x hx h
    rw [hx, indicator_of_notMem h]
  · filter_upwards [he] with x hx
    rw [hx]
    by_cases h : x ∈ A <;> simp [h, s]; split <;> simp
  · rw [L2.norm_sq_eq_integral_sq]
    have hh : (fun x => g x ^ 2) =ᵐ[volume] A.indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [he] with x hx
      rw [hx]
      by_cases h : x ∈ A <;> simp [h, s]
    rw [integral_congr_ae hh, integral_indicator ha, setIntegral_const, smul_eq_mul, mul_one]
  · have hi : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using ht.lt_top⟩
    rw [← ofReal_integral_eq_lintegral_ofReal
      (((Lp.memLp u).restrict A).integrable (by norm_num)).abs
      (Filter.Eventually.of_forall fun _ => abs_nonneg _), L2.inner_def, ← integral_indicator ha]
    congr 1
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx]
    by_cases h : x ∈ A
    · simp only [indicator_of_mem h, s]
      split
      · simp [abs_of_nonneg ‹_›]
      · simp [abs_of_neg (lt_of_not_ge ‹_›)]
    · simp [h]

theorem sign_test (u : EucL2 d) {A : Set E} (ha : MeasurableSet A)
    (ht : volume A ≠ ⊤) :
    ∃ g : EucL2 d, (∀ᵐ x ∂volume, x ∉ A → g x = 0) ∧
      ‖g‖ ^ 2 = volume.real A ∧
      (∫⁻ x in A, ENNReal.ofReal |u x|) = ENNReal.ofReal ⟪g, u⟫ := by
  obtain ⟨g, hg, _, hn, he⟩ := bounded_sign_test u ha ht
  exact ⟨g, hg, hn, he⟩

/-- The adjoint sends every mean-zero L² input supported on a ball
to an L¹ function outside the fourfold dilation, uniformly in radius. -/
theorem poisson_exterior (i j : Fin d) :
    ∃ (S : EucL2 d →L[ℝ] EucL2 d) (K : ℝ), ‖S‖ ≤ 1 ∧ 0 ≤ K ∧
      (∀ (f : EucL2 d) (φ : E → ℝ), IsTestFn Set.univ φ →
        -(∫ x, S f x * laplacianSum φ x) = ∫ x, f x * partialD i (partialD j φ) x) ∧
      ∀ (x : E) (r : ℝ), 0 < r → ∀ b : EucL2 d,
      (∀ᵐ y ∂volume, y ∉ ball x r → b y = 0) → (∫ y in ball x r, b y) = 0 →
      (∫⁻ y in (ball x (4 * r))ᶜ, ENNReal.ofReal |ContinuousLinearMap.adjoint S b y|) ≤
        ENNReal.ofReal (K * ∫ y in ball x r, |b y|) := by
  have : Nonempty (Fin d) := ⟨i⟩
  obtain ⟨S, C, hs, hc, he, h⟩ := poisson_shells i j
  let M := Real.sqrt (8 ^ d * volume.real (ball (0 : E) 1))
  have hm : 0 ≤ M := Real.sqrt_nonneg _
  refine ⟨S, 2 * M * C, hs, by positivity, he, ?_⟩
  intro x r hr b hb hz
  let R := fun n : ℕ => 4 * (2 ^ n * r)
  let A := fun n : ℕ => ball x (R (n+1)) \ ball x (R n)
  have hA (n) : MeasurableSet (A n) := measurableSet_ball.diff measurableSet_ball
  have hd : Pairwise (Function.onFun Disjoint A) := by
    have aux (n m : ℕ) (hn : n < m) : Disjoint (A n) (A m) := by
      have hl : R (n+1) ≤ R m := by
        unfold R
        gcongr
        · norm_num
        · exact hn
      exact Set.disjoint_left.mpr fun _ hy hy' => hy'.2 (ball_subset_ball hl hy.1)
    intro n m hn
    exact (lt_or_gt_of_ne hn).elim (aux n m) (fun h' => (aux m n h').symm)
  have hu : (ball x (4 * r))ᶜ = ⋃ n, A n := by
    ext y
    simp only [mem_compl_iff, mem_ball, not_lt, mem_iUnion, A, mem_sdiff]
    constructor
    · intro hy
      obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near ((one_le_div (by positivity)).mpr hy)
        (by norm_num : (1 : ℝ) < 2)
      exact ⟨n, by unfold R; linarith [(div_lt_iff₀ (by positivity)).mp hhi],
        by unfold R; linarith [(le_div_iff₀ (by positivity)).mp hlo]⟩
    · rintro ⟨n, _, hn⟩
      exact le_trans (by unfold R; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]) hn
  let u := ContinuousLinearMap.adjoint S b
  have ht (n) : volume (A n) ≤ volume (ball x (R (n+1))) := measure_mono sdiff_subset
  choose g hg hn hg' using fun n => sign_test u (hA n)
    ((ht n).trans_lt measure_ball_lt_top).ne
  have hzero (n) : ∀ᵐ y ∂volume.restrict (ball x (R n)), g n y = 0 := by
    filter_upwards [ae_restrict_of_ae (hg n), ae_restrict_mem measurableSet_ball] with y hy hmem
    exact hy fun ha => ha.2 hmem
  have hnorm (n) : ‖g n‖ ≤ M * Real.sqrt ((2 ^ n * r) ^ d) := by
    have hR : R (n+1) = 8 * (2 ^ n * r) := by unfold R; rw [pow_succ]; ring
    have hv : 0 ≤ volume.real (ball (0 : E) 1) := ENNReal.toReal_nonneg
    apply le_of_sq_le_sq _ (by positivity)
    rw [hn, mul_pow, Real.sq_sqrt (by positivity)]
    refine (ENNReal.toReal_mono measure_ball_lt_top.ne (ht n)).trans_eq ?_
    rw [hR, Measure.addHaar_ball _ _ (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin,
      Real.sq_sqrt (by positivity), mul_pow, Measure.real]
    ring
  obtain ⟨hsum, hbound⟩ := h x r M hr hm g hzero hnorm b
    (((Lp.memLp b).restrict _).integrable (by norm_num)) hz
  rw [hu, lintegral_iUnion hA hd]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hbound)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => abs_nonneg _) hsum]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [hg', show u = ContinuousLinearMap.adjoint S b from rfl,
    ContinuousLinearMap.adjoint_inner_right]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (le_abs_self _)
  apply le_of_eq
  rw [L2.inner_def, ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [hb] with y hy
  rw [RCLike.inner_apply, conj_trivial]
  by_cases hy' : y ∈ ball x r
  · simp [hy', mul_comm]
  · simp [hy', hy hy']

end EllipticPdes.Regularity
