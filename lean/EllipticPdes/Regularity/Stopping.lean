/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.BadCells

/-! # Stopping at large averages on a nested family -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace EllipticPdes.Regularity
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A strict increase in cell volume by a factor of two prevents
an infinite ascent through cells whose averages exceed t. -/
private theorem maximal_bad {S : Set (Set X)} {f : X → ℝ} (hf : Integrable f μ)
    {t : ℝ} (ht : 0 < t) (hv : ∀ a ∈ S, 0 < μ.real a)
    (hg : ∀ a ∈ S, ∀ b ∈ S, a ⊂ b → 2 * μ.real a ≤ μ.real b)
    (hb : ∀ a ∈ S, t * μ.real a < ∫ x in a, |f x| ∂μ)
    {a : Set X} (ha : a ∈ S) :
    ∃ b, a ⊆ b ∧ Maximal (fun c => c ∈ S) b := by
  by_contra h
  have grow (n : ℕ) : ∃ b ∈ S, a ⊆ b ∧ 2 ^ n * μ.real a ≤ μ.real b := by
    induction n with
    | zero => exact ⟨a, ha, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨b, hb', hab, hn⟩ := ih
      have hn' : ¬ ∀ ⦃c⦄, c ∈ S → b ⊆ c → c ⊆ b :=
        fun he => h ⟨b, hab, hb', he⟩
      push Not at hn'
      obtain ⟨c, hc, hbc, hcb⟩ := hn'
      refine ⟨c, hc, hab.trans hbc, le_trans ?_ (hg b hb' c hc ⟨hbc, hcb⟩)⟩
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hn (by norm_num)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((∫ x, |f x| ∂μ) / (t * μ.real a))
    (by norm_num : (1 : ℝ) < 2)
  obtain ⟨b, hbs, _, hgb⟩ := grow n
  have he := (hb b hbs).trans_le
    (setIntegral_le_integral hf.abs (Filter.Eventually.of_forall fun x => abs_nonneg _))
  linarith [(div_lt_iff₀ (mul_pos ht (hv a ha))).mp hn, mul_le_mul_of_nonneg_left hgb ht.le]

open scoped Topology

/-- For continuous integrable input the neighbourhood basis gives
pointwise control outside the stopping cells. Their upper mass bound
comes from a larger cell whose volume is at most K times as large. -/
theorem stop_averages [TopologicalSpace X] {D : Set (Set X)}
    (hd : D.Countable) (hm : ∀ a ∈ D, MeasurableSet a) (hv : ∀ a ∈ D, 0 < μ.real a)
    (htree : ∀ a ∈ D, ∀ b ∈ D, a ⊆ b ∨ b ⊆ a ∨ Disjoint a b)
    (hg : ∀ a ∈ D, ∀ b ∈ D, a ⊂ b → 2 * μ.real a ≤ μ.real b)
    {K : ℝ} (hp : ∀ a ∈ D, ∃ b ∈ D, a ⊂ b ∧ μ.real b ≤ K * μ.real a)
    (hbase : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ a ∈ D, x ∈ a ∧ a ⊆ U)
    {f : X → ℝ} (hc : Continuous f) (hf : Integrable f μ) {t : ℝ} (ht : 0 < t) :
    ∃ T ⊆ D, T.Countable ∧ T.PairwiseDisjoint id ∧
      (∀ x ∉ ⋃₀ T, |f x| ≤ t) ∧
      ∀ a ∈ T, t * μ.real a < ∫ x in a, |f x| ∂μ ∧
        (∫ x in a, |f x| ∂μ) ≤ K * t * μ.real a := by
  let S := {a ∈ D | t * μ.real a < ∫ x in a, |f x| ∂μ}
  let T := {a | Maximal (fun b => b ∈ S) a}
  have hsub : T ⊆ D := fun _ h => h.1.1
  refine ⟨T, hsub, hd.mono hsub, ?_, ?_, ?_⟩
  · intro a ha b hb hn
    rcases htree a (hsub ha) b (hsub hb) with h | h | h
    · exact (hn (le_antisymm h (ha.2 hb.1 h))).elim
    · exact (hn (le_antisymm (hb.2 ha.1 h) h)).elim
    · exact h
  · intro x hx
    by_contra! hh
    obtain ⟨s, hts, hs⟩ := exists_between hh
    obtain ⟨a, ha, hxa, hu⟩ := hbase x {y | s < |f y|}
      ((isOpen_lt continuous_const hc.abs).mem_nhds hs)
    have hfin : μ a ≠ ⊤ := by
      intro h
      simpa [Measure.real, h] using hv a ha
    have hi := setIntegral_mono_on (integrableOn_const (C := s) hfin) hf.abs.integrableOn
      (hm a ha) (fun y hy => le_of_lt (hu hy))
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hi
    have hbad : a ∈ S := ⟨ha, (mul_lt_mul_of_pos_right hts (hv a ha)).trans_le hi⟩
    obtain ⟨b, hab, hb⟩ := maximal_bad (S := S) hf ht (fun c h => hv c h.1)
      (fun c h e h' => hg c h.1 e h'.1) (fun _ h => h.2) hbad
    exact hx ⟨b, hb, hab hxa⟩
  · intro a ha
    obtain ⟨b, hb, hab, hvol⟩ := hp a (hsub ha)
    have hgood : (∫ x in b, |f x| ∂μ) ≤ t * μ.real b := by
      by_contra! hh
      exact hab.2 (ha.2 ⟨hb, hh⟩ hab.1)
    refine ⟨ha.1.2, (setIntegral_mono_set hf.abs.integrableOn
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) (Filter.Eventually.of_forall
        fun _ => @hab.1 _)).trans (hgood.trans ?_)⟩
    linarith [mul_le_mul_of_nonneg_left hvol ht.le]

end EllipticPdes.Regularity
