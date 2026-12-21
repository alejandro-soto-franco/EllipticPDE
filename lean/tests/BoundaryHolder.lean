import EllipticPdes.Regularity.Boundary.NormalHolder
import EllipticPdes.Regularity.Boundary.WeakVariance
open MeasureTheory Metric Filter EllipticPdes.Extension EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology NNReal
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin (n+1))

example (r : ℝ) (p : ℝ≥0) (hr : 0 < r) (hp : 0 < p) (hu : p ≤ 1)
    (A : X → Fin (n+1) → Fin (n+1) → ℝ)
    (G : Fin (n+1) → X → ℝ) (f : X → ℝ)
    (smooth : ∀ i j, ContDiff ℝ 2 (fun x => A x i j))
    (nonzero : ∀ x, A x 0 0 ≠ 0) :
    let U := halfBall n r
    let H := fun g : X → ℝ => ∃ C, HolderOnWith C p g (closure U)
    let D := fun i j : Fin (n+1) => ∃ v : X → ℝ, H v ∧ ∀ φ, IsTestFn U φ →
      (∫ x in U, G j x * partialD i φ x) = - ∫ x in U, v x * φ x
    H f → (∀ j, H (G j)) → (∀ (k : Fin n) j, D k.succ j) →
    (∀ k : Fin n, D 0 k.succ) →
    (∀ φ, IsTestFn U φ →
      (∫ x, ∑ j, (∑ i, A x i j * G i x) * partialD j φ x) = ∫ x, f x * φ x) →
    D 0 0 := by
  intro U H D hf hg ht hm hw
  exact (normal_holder_from_flux hr hp hu smooth nonzero hg
    (fun k j => ⟨hg j,ht k j⟩) (fun k => ⟨hg _,hm k⟩) hf hw).2

example {ρ C L K β : ℝ} (hr : 0 < ρ) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (hk : 0 ≤ K) (hβ : 0 < β) (hβ1 : β < 1) (R : ℝ) :
    ∃ s B : ℝ, 0 < s ∧ s ≤ ρ ∧
    ∀ (Q : FluxL2 n) (k : Fin n),
      HessianComparison (𝓝 0) (quotientGradient Q k) ρ C L K β →
      (∀ h : ℝ, |h| < ρ → ∀ j, (∫ x in halfBall n ρ, (diffQuot k.succ h (Q j) x)^2) ≤ R^2) →
      ∀ j, ∃ z : EucL2 (n+1),
        (∀ φ, IsTestFn (halfBall n ρ) φ →
          (∫ x, Q j x * partialD k.succ φ x) = - ∫ x, z x * φ x) ∧
        ∀ t : ℝ, 0 < t → t ≤ s → ∃ m : ℝ, (∫ x in halfBall n t, (z x-m)^2) ≤
          volume.real (ball (0 : X) t) * (B*(t/s)^β)^2 := by
  obtain ⟨a,s,M,ha,h4,hs,hsρ,hm,H⟩ := uniform_tangential_variance (d := n) hr hc hl hk hβ hβ1 R
  have ha1 : a < 1 := by linarith
  refine ⟨s,M / a^β,hs,hsρ,?_⟩
  intro Q k hq hb j
  obtain ⟨z,_,hd,he⟩ := H Q k hq hb j
  exact ⟨z,hd,half_ball_rate z hβ hs ha ha1 hm he⟩

#print axioms chart_normal_holder
#print axioms uniform_tangential_variance
#print axioms half_ball_rate
