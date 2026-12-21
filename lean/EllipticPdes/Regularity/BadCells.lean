/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Atom

/-! # Maximal bad cells and annular cancellation -/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric EllipticPdes.Sobolev EllipticPdes.Classical
open scoped ENNReal
namespace EllipticPdes.Regularity

/-- Select maximal cells from a nested or disjoint family. Only the
bad ancestors of each individual cell need to be finite. -/
theorem select_cells {X : Type*} (S : Set (Set X))
    (ht : ∀ a ∈ S, ∀ b ∈ S, a ⊆ b ∨ b ⊆ a ∨ Disjoint a b)
    (hf : ∀ a ∈ S, {b ∈ S | a ⊆ b}.Finite) :
    ∃ T ⊆ S, T.PairwiseDisjoint id ∧ ⋃₀ T = ⋃₀ S ∧
      ∀ a ∈ T, ∀ b ∈ S, a ⊆ b → a = b := by
  let T := {a | Maximal (fun b => b ∈ S) a}
  have hs : T ⊆ S := fun _ h => h.1
  have hm : ∀ a ∈ T, ∀ b ∈ S, a ⊆ b → a = b :=
    fun _ h _ hb hab => le_antisymm hab (h.2 hb hab)
  refine ⟨T, hs, ?_, Subset.antisymm (sUnion_mono hs) ?_, hm⟩
  · intro a ha b hb hn
    rcases ht a (hs ha) b (hs hb) with h | h | h
    · exact (hn (hm a ha b (hs hb) h)).elim
    · exact (hn (hm b hb a (hs ha) h).symm).elim
    · exact h
  · rintro x ⟨a, ha, hx⟩
    obtain ⟨b, hab, hb⟩ := (hf a ha).exists_le_maximal (a := a) ⟨ha, le_rfl⟩
    exact ⟨b, ⟨hb.1.1, fun _ hc hbc => hb.2 ⟨hc, hab.trans hbc⟩ hbc⟩, hab hx⟩

/-- The enlarged exceptional set costs at most the dilation factor
times the input mass divided by the threshold. -/
theorem enlarged_cells {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} [Countable ι] {A B : ι → Set X} (ha : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) {f : X → ℝ≥0∞} {t K : ℝ≥0∞}
    (hb : ∀ i, t * μ (A i) ≤ ∫⁻ x in A i, f x ∂μ)
    (hk : ∀ i, μ (B i) ≤ K * μ (A i)) :
    t * μ (⋃ i, B i) ≤ K * ∫⁻ x, f x ∂μ := by
  refine (mul_le_mul_right (measure_iUnion_le B) t).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine le_trans (b := ∑' i, K * ∫⁻ x in A i, f x ∂μ) ?_ ?_
  · apply ENNReal.tsum_le_tsum
    intro i
    refine (mul_le_mul_right (hk i) t).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_right (hb i) K
  · rw [ENNReal.tsum_mul_left, ← lintegral_iUnion ha hd]
    exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Sum the dual pairings over shells with inner radius 4 · 2ⁿr.
The normalisation M bounds the shell L² norm divided by (2ⁿr)^(d/2).
No global summability of the shell data is required. -/
theorem poisson_shells (i j : Fin d) :
    ∃ (S : EucL2 d →L[ℝ] EucL2 d) (C : ℝ), ‖S‖ ≤ 1 ∧ 0 ≤ C ∧
      (∀ (f : EucL2 d) (φ : E → ℝ), IsTestFn Set.univ φ →
        -(∫ x, S f x * laplacianSum φ x) = ∫ x, f x * partialD i (partialD j φ) x) ∧
      ∀ (x : E) (r M : ℝ), 0 < r → 0 ≤ M →
      ∀ (g : ℕ → EucL2 d),
      (∀ n, ∀ᵐ y ∂volume.restrict (ball x (4 * (2 ^ n * r))), g n y = 0) →
      (∀ n, ‖g n‖ ≤ M * Real.sqrt ((2 ^ n * r) ^ d)) →
      ∀ b : E → ℝ, IntegrableOn b (ball x r) → (∫ y in ball x r, b y) = 0 →
      let P := fun n => |∫ y in ball x r, S (g n) y * b y|
      Summable P ∧ ∑' n, P n ≤ 2 * M * C * ∫ y in ball x r, |b y| := by
  obtain ⟨S, C, hs, hc, he, ha⟩ := poisson_atom i j
  refine ⟨S, C, hs, hc, he, ?_⟩
  intro x r M hr hm g hg hn b hb hz P
  let B := ∫ y in ball x r, |b y|
  have hB : 0 ≤ B := integral_nonneg fun _ => abs_nonneg _
  have ht := (hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
    (by norm_num)).mul_right (M * C * B)
  have hle (n : ℕ) : P n ≤ (2 : ℝ)⁻¹ ^ n * (M * C * B) := by
    have hR : r ≤ 2 ^ n * r := le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num))
    have hpos : 0 < Real.sqrt ((2 ^ n * r) ^ d) := by positivity
    refine (ha (g n) hr hR (hg n) b hb hz).trans ?_
    change _ * B ≤ _
    calc
      _ ≤ M * Real.sqrt ((2 ^ n * r) ^ d) * C /
          (2 ^ n * r * Real.sqrt ((2 ^ n * r) ^ d)) * r * B := by gcongr; exact hn n
      _ = _ := by rw [inv_pow]; field_simp
  have hp := Summable.of_nonneg_of_le (fun n => abs_nonneg _) hle ht.summable
  refine ⟨hp, (hp.tsum_le_tsum hle ht.summable).trans_eq ?_⟩
  rw [ht.tsum_eq]
  unfold B
  ring

end EllipticPdes.Regularity
