/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.LocalFlux
public import EllipticPdes.Regularity.Boundary.MeanIteration
public import EllipticPdes.Regularity.Boundary.PatchPotential

/-! # Iterating the weak equation on a normalised chart -/

@[expose] public section
noncomputable section
open MeasureTheory Metric EllipticPdes.Sobolev EllipticPdes.Extension
open EllipticPdes.Campanato.Haar
open scoped NNReal
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- The chart enters through its prescribed Lipschitz bound. -/
theorem common_chart_iteration :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : CkChart (d + 1) 3) (_hc : c.dir = 0)
    (_hn : ∀ i j, shearMatrix 0 c.graph 0 i j = if i = j then 1 else 0)
    {K : Set E} (L : ℝ≥0), LipschitzOnWith L (shearMatrix 0 c.graph) K →
    ∀ {ρ : ℝ}, 0 < ρ → ∀ (p : L2D (ball (0 : E) ρ)) (G : Fin (d+1) → L2D (ball (0 : E) ρ)),
    (∀ i, HasWeakDerivOn (ball 0 ρ) i p (G i)) →
    (∀ᵐ x ∂volume.restrict (ball 0 ρ), x ∉ halfSpace 0 → p x = 0 ∧ ∀ i, G i x = 0) →
    ∃ Q : FluxL2 d, (∀ᵐ x ∂volume, x ∈ ball 0 (ρ/2) → ∀ i, Q i x = G i x) ∧
    ∀ {Ω : Set E} {g : Fin (d+1) → E → ℝ} {f : E → ℝ},
    halfBall d (ρ/2) ⊆ shear 0 c.graph ⁻¹' Ω →
    (∀ i, ∀ᵐ x ∂volume, x ∈ halfBall d (ρ/2) → G i x = shearGrad 0 c.graph g i x) →
    (∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x in Ω, ∑ i, g i x * partialD i ψ x = ∫ x in Ω, f x * ψ x) →
    ∀ R : ℕ → ℝ, (∀ n, 0 < R n) → (∀ n, 4 * R (n+1) ≤ R n) →
    4 * R 0 ≤ ρ/2 → ball 0 (4 * R 0) ⊆ K →
    ∀ (hf : ∀ n, MemLp ((halfBall d (4 * R n)).indicator (f ∘ shear 0 c.graph)) 2 volume)
      {A M q : ℝ}, 0 ≤ M → 0 ≤ q → q < 1 →
    let r := fun n => 4 * R n
    let V := fun n => volume.real (ball (0 : E) (r n))
    let D := fun n : ℕ => V (n+1) * (M * q^n)^2
    let B := A + M / (1-q)
    (∀ i, |ballAverage (reflectedGradient Q i) 0 (r 0)| ≤ A) →
    (∀ i, gradientExcess Q i (r 0) ≤ D 0) →
    (∀ n, let H := (d+1 : ℝ)^2 * (D n + V n * B^2)
          let W := 2 * r n * ‖(hf n).toLp _‖ +
            Real.sqrt ((d+1 : ℝ) * ((L : ℝ) * r n)^2 * H)
          8 * W^2 + 2 * (C * (8 * W^2 + 2 * D n) *
            (r (n+1) / R n) ^ (d+1+2)) ≤ D (n+1)) →
    ∀ n i, gradientExcess Q i (r n) ≤ D n ∧
      |ballAverage (reflectedGradient Q i) 0 (r n)| ≤ B := by
  obtain ⟨C,hC,hl⟩ := common_local_gradient_decay (d := d)
  refine ⟨C,hC,?_⟩
  intro c hc hn K L hLip ρ hρ p G hw hz
  obtain ⟨u,Q,hq,hi,hzero,he⟩ := patch_potential hρ p G hw hz
  refine ⟨Q, he.mono fun _ h hx => (h hx).2, ?_⟩
  intro Ω g f ho hg hweak R hr hs h0 hb hf A M q hm hq0 hq1 r V D B ha hbase hstable
  have hp (n) : 0 < r n := mul_pos (by norm_num) (hr n)
  have hmono : Antitone r := antitone_nat_of_succ_le fun n =>
    (hs n).trans (by unfold r; linarith [hr n])
  apply gradient_iteration Q r hp (fun n => hmono (Nat.le_succ _)) hm hq0 hq1 ha hbase
  intro n hen i hex
  have hsub : ball (0 : E) (r n) ⊆ ball 0 (r 0) := ball_subset_ball (hmono (Nat.zero_le n))
  have hsmall : halfBall d (r n) ⊆ halfBall d (ρ/2) :=
    Set.inter_subset_inter_left _ (hsub.trans (ball_subset_ball h0))
  have hg' (j) : ∀ᵐ x ∂volume, x ∈ halfBall d (r n) → Q j x = shearGrad 0 c.graph g j x := by
    filter_upwards [he, hg j] with x hx hy h
    exact ((hx (hsmall h).1).2 j).trans (hy (hsmall h))
  have h := hl c hc hn L hLip (hp (n+1)) (hs n) (hsub.trans hb) (hsmall.trans ho) hweak (hf n) Q hg' hq
    (fun j => (hi j).integrableOn) (fun j => hzero.mono fun _ h hx => (h hx).2 j) i
  refine h.trans (le_trans ?_ (hstable n))
  have hn' := hr n
  have hn'' := hr (n+1)
  gcongr

/-- A scalar smallness condition suffices at each scale. The induction
does not assume bounds on the inner averages or the inner gradient
energy. The outer diameter must fit inside the cutoff region. -/
theorem chart_iteration (c : CkChart (d + 1) 3) (hc : c.dir = 0)
    (hn : ∀ i j, shearMatrix 0 c.graph 0 i j = if i = j then 1 else 0)
    {K : Set E} (hk : IsCompact K) :
    ∃ (C : ℝ) (L : ℝ≥0), 0 ≤ C ∧
    ∀ {ρ : ℝ}, 0 < ρ → ∀ (p : L2D (ball (0 : E) ρ)) (G : Fin (d+1) → L2D (ball (0 : E) ρ)),
    (∀ i, HasWeakDerivOn (ball 0 ρ) i p (G i)) →
    (∀ᵐ x ∂volume.restrict (ball 0 ρ), x ∉ halfSpace 0 → p x = 0 ∧ ∀ i, G i x = 0) →
    ∃ Q : FluxL2 d, (∀ᵐ x ∂volume, x ∈ ball 0 (ρ/2) → ∀ i, Q i x = G i x) ∧
    ∀ {Ω : Set E} {g : Fin (d+1) → E → ℝ} {f : E → ℝ},
    halfBall d (ρ/2) ⊆ shear 0 c.graph ⁻¹' Ω →
    (∀ i, ∀ᵐ x ∂volume, x ∈ halfBall d (ρ/2) → G i x = shearGrad 0 c.graph g i x) →
    (∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x in Ω, ∑ i, g i x * partialD i ψ x = ∫ x in Ω, f x * ψ x) →
    ∀ R : ℕ → ℝ, (∀ n, 0 < R n) → (∀ n, 4 * R (n+1) ≤ R n) →
    4 * R 0 ≤ ρ/2 → ball 0 (4 * R 0) ⊆ K →
    ∀ (hf : ∀ n, MemLp ((halfBall d (4 * R n)).indicator (f ∘ shear 0 c.graph)) 2 volume)
      {A M q : ℝ}, 0 ≤ M → 0 ≤ q → q < 1 →
    let r := fun n => 4 * R n
    let V := fun n => volume.real (ball (0 : E) (r n))
    let D := fun n : ℕ => V (n+1) * (M * q^n)^2
    let B := A + M / (1-q)
    (∀ i, |ballAverage (reflectedGradient Q i) 0 (r 0)| ≤ A) →
    (∀ i, gradientExcess Q i (r 0) ≤ D 0) →
    (∀ n, let H := (d+1 : ℝ)^2 * (D n + V n * B^2)
          let W := 2 * r n * ‖(hf n).toLp _‖ +
            Real.sqrt ((d+1 : ℝ) * ((L : ℝ) * r n)^2 * H)
          8 * W^2 + 2 * (C * (8 * W^2 + 2 * D n) *
            (r (n+1) / R n) ^ (d+1+2)) ≤ D (n+1)) →
    ∀ n i, gradientExcess Q i (r n) ≤ D n ∧
      |ballAverage (reflectedGradient Q i) 0 (r n)| ≤ B := by
  obtain ⟨L, hl, _⟩ := shearMatrix_lipschitz c hk
  rw [hc] at hl
  obtain ⟨C,hC,h⟩ := common_chart_iteration (d := d)
  exact ⟨C,L,hC,h c hc hn L hl⟩

end EllipticPdes.Regularity
