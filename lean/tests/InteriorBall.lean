import EllipticPdes.Regularity.Boundary.BallComparison

open MeasureTheory Metric Filter EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d+1))

-- State the estimate with an explicit comparison constant on every ball.
example {g : EucL2 (d+1)} (x : E) (k : Fin (d+1)) {s a p M δ L : ℝ}
    (hs : 0 < s) (ha : 0 < a) (ha1 : a < 1) (hp : 0 ≤ p) (hm : 0 ≤ M) (hδ : 0 < δ)
    (hb : ∀ h : ℝ, |h| < δ → (∫ y in ball x s, (diffQuot k h g y)^2) ≤ L^2)
    (he : ∀ j : ℕ, ∀ᶠ h in 𝓝 (0:ℝ),
      let w := diffQuot k h g
      let V := ball x (s*a^j)
      (∫ y in V, (w y - average (volume.restrict V) (⇑w))^2) ≤ M*(a^p)^j) :
    ∃ z : EucL2 (d+1),
      (∀ φ, IsTestFn (ball x s) φ →
        (∫ y, g y * partialD k φ y) + (∫ y, z y * φ y) = 0) ∧
      ∀ r : ℝ, 0 < r → r ≤ s → ∃ c : ℝ,
        (∫ y in ball x r, (z y - c)^2) ≤ (M/a^p)*(r/s)^p := by
  obtain ⟨z,hd,hrate⟩ := interior_weak_hessian_rate hs ha ha1 hm hp hδ hb he
  refine ⟨z,?_,?_⟩
  · intro φ hφ
    rw [hd φ hφ, neg_add_cancel]
  · intro r hr hrs
    exact ⟨_, hrate r hr hrs⟩

#print axioms interior_poisson_quotient_decay
#print axioms uniform_interior_poisson_quotients
#print axioms uniform_interior_weak_hessian
#print axioms interior_weak_hessian_rate
#print axioms shear_frozen_ellipticity
