/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Stopping
public import EllipticPdes.Analysis.FrechetKolmogorov

/-! # The Euclidean dyadic stopping family -/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric EllipticPdes.Analysis.FrechetKolmogorov
open scoped Topology
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Half-open cubes at all integer scales, including scales larger than one. -/
def dyadicGrid (d : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  range fun p : ℤ × (Fin d → ℤ) => cube ((2 : ℝ) ^ p.1) p.2

private theorem parent_cube (m : ℤ) (k : Fin d → ℤ) :
    cube ((2 : ℝ) ^ m) k ⊆ cube ((2 : ℝ) ^ (m+1)) (fun i => k i / 2) := by
  intro x hx
  rw [mem_cube] at hx ⊢
  intro i
  obtain ⟨hl, hu⟩ := hx i
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  constructor
  · rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show 2 * (k i / 2) ≤ k i by omega)) (by positivity)) hl
  · rw [mul_assoc]
    exact lt_of_lt_of_le hu (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show k i + 1 ≤ 2 * (k i / 2 + 1) by omega)) (by positivity))

private theorem cube_order {m n : ℤ} (hm : m ≤ n) (k l : Fin d → ℤ) :
    cube ((2 : ℝ) ^ m) k ⊆ cube ((2 : ℝ) ^ n) l ∨
      Disjoint (cube ((2 : ℝ) ^ m) k) (cube ((2 : ℝ) ^ n) l) := by
  have aux (p : ℕ) : ∃ j, cube ((2 : ℝ) ^ m) k ⊆ cube ((2 : ℝ) ^ (m + p)) j := by
    induction p with
    | zero => exact ⟨k, by simp⟩
    | succ p ih =>
      obtain ⟨j, hj⟩ := ih
      rw [Nat.cast_succ, ← add_assoc]
      exact ⟨_, hj.trans (parent_cube _ j)⟩
  obtain ⟨j, hj⟩ := aux (n - m).toNat
  rw [show m + ((n - m).toNat : ℤ) = n by omega] at hj
  by_cases he : j = l
  · exact Or.inl (he ▸ hj)
  · exact Or.inr ((cube_disjoint (by positivity) he).mono_left hj)

private theorem cube_growth (hd : 0 < d) {m n : ℤ} (hm : m < n)
    (k l : Fin d → ℤ) :
    2 * volume.real (cube ((2 : ℝ) ^ m) k) ≤ volume.real (cube ((2 : ℝ) ^ n) l) := by
  rw [volume_real_cube (by positivity), volume_real_cube (by positivity)]
  calc
    _ ≤ (2 : ℝ) ^ d * (2 ^ m) ^ d := by
      gcongr
      exact le_self_pow₀ (by norm_num) hd.ne'
    _ = ((2 : ℝ) ^ (m + 1)) ^ d := by rw [zpow_add₀ (by norm_num), zpow_one, mul_comm, mul_pow]
    _ ≤ _ := by gcongr <;> norm_num; omega

private theorem grid_basis (x : E) (U : Set E) (hu : U ∈ 𝓝 x) :
    ∃ a ∈ dyadicGrid d, x ∈ a ∧ a ⊆ U := by
  obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (Real.sqrt d + 1) by positivity)
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  let m := -(n : ℤ)
  let r := (2 : ℝ) ^ m
  have hr : 0 < r := by unfold r; positivity
  have hs : r < ε / (Real.sqrt d + 1) := by simpa [r, m, zpow_neg] using hn
  have hx : x ∈ closedBall (0 : E) ‖x‖ := by simp
  obtain ⟨k, hk⟩ := mem_iUnion.mp (closedBall_subset_iUnion_cube hr _ hx)
  obtain ⟨_, h⟩ := mem_iUnion.mp hk
  refine ⟨cube r k, ⟨(m,k), rfl⟩, h, fun y hy => hb ?_⟩
  rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  have hl : (∑ i, ‖(y - x) i‖ ^ 2) ≤ ∑ _ : Fin d, r ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (coord_dist_lt_of_mem_cube hy h i).le 2
  refine lt_of_le_of_lt (Real.sqrt_le_sqrt hl) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]
  linarith [(lt_div_iff₀ (by positivity)).mp hs]

/-- Stop on the maximal cubes of average absolute value greater
than t. The upper bound uses the exact volume ratio of parent to child. -/
theorem dyadic_stopping (hd : 0 < d) {f : E → ℝ} (hc : Continuous f)
    (hf : Integrable f volume) {t : ℝ} (ht : 0 < t) :
    ∃ T ⊆ dyadicGrid d, T.Countable ∧ T.PairwiseDisjoint id ∧
      (∀ x ∉ ⋃₀ T, |f x| ≤ t) ∧
      ∀ a ∈ T, t * volume.real a < ∫ x in a, |f x| ∧
        (∫ x in a, |f x|) ≤ 2 ^ d * t * volume.real a := by
  have hv : ∀ a ∈ dyadicGrid d, 0 < volume.real a := by
    rintro _ ⟨⟨m,k⟩, rfl⟩
    rw [volume_real_cube (by positivity)]
    positivity
  refine stop_averages (countable_range _) ?_ hv ?_ ?_ ?_ grid_basis hc hf ht
  · rintro _ ⟨⟨m,k⟩, rfl⟩
    exact measurableSet_cube _ _
  · rintro _ ⟨⟨m,k⟩, rfl⟩ _ ⟨⟨n,l⟩, rfl⟩
    rcases le_total m n with h | h
    · exact (cube_order h k l).imp_right Or.inr
    · exact Or.inr ((cube_order h l k).imp_right (fun hd => hd.symm))
  · rintro a ha b hb hab
    have hn : a.Nonempty := by
      by_contra! h
      have := hv a ha
      simp [h] at this
    obtain ⟨⟨m,k⟩, rfl⟩ := ha
    obtain ⟨⟨n,l⟩, rfl⟩ := hb
    rcases lt_or_ge m n with h | h
    · exact cube_growth hd h k l
    · obtain ⟨x,hx⟩ := hn
      rcases cube_order h l k with he | he
      · exact (hab.2 he).elim
      · exact (Set.disjoint_left.mp he (hab.1 hx) hx).elim
  · rintro a ha
    have hpos := hv a ha
    obtain ⟨⟨m,k⟩, rfl⟩ := ha
    let l := fun i => k i / 2
    refine ⟨_, ⟨(m+1,l), rfl⟩, ⟨parent_cube m k, ?_⟩, ?_⟩
    · intro h
      have he := Set.Subset.antisymm (parent_cube m k) h
      have hg := cube_growth hd (show m < m+1 by omega) k l
      change 0 < volume.real (cube ((2 : ℝ) ^ m) k) at hpos
      rw [← he] at hg
      linarith
    · change volume.real (cube ((2 : ℝ) ^ (m+1)) l) ≤
        2 ^ d * volume.real (cube ((2 : ℝ) ^ m) k)
      rw [volume_real_cube (by positivity), volume_real_cube (by positivity),
        zpow_add₀ (by norm_num), zpow_one, mul_pow, mul_comm]

end EllipticPdes.Regularity
