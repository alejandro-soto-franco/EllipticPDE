/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.ChartIteration
public import EllipticPdes.Embedding.InteriorHolder
public import EllipticPdes.Extension.ShearWeakGrad

/-! # A flattened Dirichlet potential across the entire chart ball -/

@[expose] public section
noncomputable section
open MeasureTheory Metric EllipticPdes.Sobolev EllipticPdes.Extension EllipticPdes.Embedding
open scoped ENNReal Topology
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- Extend before flattening. The zero trace in H¹₀ supplies the weak
derivative identity even for tests crossing the flat face. Only a
bounded neighbourhood of the image of the patch needs L¹ control. -/
private theorem bounded_patch {Ω : Set E} (ho : MeasurableSet Ω) (u : H01 Ω)
    {γ : E → ℝ} (hc : ContDiff ℝ 1 γ) (hi : IndepCoord 0 γ)
    {M : ℝ} (hb : ∀ i x, ‖partialD i γ x‖ ≤ M)
    {R : ℝ} (hpatch : ∀ x ∈ ball (0 : E) R, shear 0 γ x ∈ Ω ↔ x ∈ halfSpace 0) :
    let g := fun i : Fin (d + 1) => ⇑((u : H1amb Ω) i.succ)
    ∃ (p : L2D (ball (0 : E) R)) (G : Fin (d + 1) → L2D (ball (0 : E) R)),
      (∀ i, HasWeakDerivOn (ball 0 R) i p (G i)) ∧
      (∀ᵐ x ∂volume.restrict (ball 0 R), x ∉ halfSpace 0 → p x = 0 ∧ ∀ i, G i x = 0) ∧
      (∀ᵐ x ∂volume, x ∈ halfBall d R →
        p x = (u : H1amb Ω) 0 (shear 0 γ x) ∧ ∀ i, G i x = shearGrad 0 γ g i x) := by
  intro g
  let W := ball (0 : E) R
  let U := fun k => extendL2 ho ((u : H1amb Ω) k)
  let S := shear 0 γ
  have hs : MeasurePreserving S volume volume :=
    measurePreserving_shear (hc.differentiable (by norm_num)) hi
  obtain ⟨r, hr⟩ := ((isCompact_closedBall (0 : E) R).image
    (show Continuous S from continuous_shear hc.continuous)).isBounded.subset_ball 0
  let B := ball (0 : E) r
  have hsub : W ⊆ S ⁻¹' B := fun x hx => hr ⟨x, ball_subset_closedBall hx, rfl⟩
  have hu (k) : IntegrableOn (U k) B volume :=
    ((Lp.memLp (U k)).restrict B).integrable (by norm_num)
  have hw := (hasWeakGradOn_comp_shear isOpen_ball (hu 0) (fun i => hu i.succ)
    (hasWeakGradOn_extendL2 ho u B) hc hi hb).mono hsub
  let P := fun k => ⇑(U k) ∘ S
  let D := fun (i : Fin (d + 1)) x => P i.succ x + P (0 : Fin (d + 1)).succ x * partialD i γ x
  have hp (k) : MemLp (P k) 2 (volume.restrict W) :=
    ((Lp.memLp (U k)).comp_measurePreserving hs).restrict W
  have hd (i) : MemLp (D i) 2 (volume.restrict W) := by
    have hbound : MemLp (partialD i γ) ∞ (volume.restrict W) :=
      MemLp.of_bound (hc.continuous_partialD one_ne_zero i).aestronglyMeasurable M
        (Filter.Eventually.of_forall (hb i))
    exact (hp i.succ).add ((hp (0 : Fin (d + 1)).succ).fun_mul hbound)
  let p := (hp 0).toLp _
  let G := fun i => (hd i).toLp _
  have he : ⇑p =ᵐ[volume.restrict W] P 0 := (hp 0).coeFn_toLp
  have hg (i) : ⇑(G i) =ᵐ[volume.restrict W] D i := (hd i).coeFn_toLp
  have ht : HasWeakGradOn W p (fun i => ⇑(G i)) :=
    hw.congr_ae he.symm (fun i => (hg i).symm)
  have hx (k) : P k =ᵐ[volume] Ω.indicator ((u : H1amb Ω) k) ∘ S :=
    hs.quasiMeasurePreserving.ae_eq_comp (coeFn_extendL2 ho _)
  have hm : MeasurableSet W := measurableSet_ball
  refine ⟨p, G, fun i φ hφ hcs hts => ht φ hφ hcs hts i, ?_, ?_⟩
  · filter_upwards [he, ae_all_iff.mpr hg, ae_restrict_of_ae (ae_all_iff.mpr hx),
      ae_restrict_mem hm] with x ha hG hU h hn
    have hnot : S x ∉ Ω := mt (hpatch x h).mp hn
    simp [ha, hG, D, hU, Function.comp_apply, hnot]
  · filter_upwards [(ae_restrict_iff' hm).mp he,
      (ae_restrict_iff' hm).mp (ae_all_iff.mpr hg), ae_all_iff.mpr hx] with x ha hG hU h
    have hmem : S x ∈ Ω := (hpatch x h.1).mpr h.2
    simp [ha h.1, hG h.1, D, hU, Function.comp_apply, hmem, shearGrad, g]
    exact ⟨rfl, fun _ => rfl⟩

/-- A tangential cutoff removes the global derivative bound on the
graph without changing its values or first derivatives on the patch. -/
theorem dirichlet_patch {Ω : Set E} (ho : MeasurableSet Ω) (u : H01 Ω)
    {γ : E → ℝ} (hc : ContDiff ℝ 1 γ) (hi : IndepCoord 0 γ)
    {R : ℝ} (hr : 0 < R) (hpatch : ∀ x ∈ ball (0 : E) R, shear 0 γ x ∈ Ω ↔ x ∈ halfSpace 0) :
    let g := fun i : Fin (d + 1) => ⇑((u : H1amb Ω) i.succ)
    ∃ (p : L2D (ball (0 : E) R)) (G : Fin (d + 1) → L2D (ball (0 : E) R)),
      (∀ i, HasWeakDerivOn (ball 0 R) i p (G i)) ∧
      (∀ᵐ x ∂volume.restrict (ball 0 R), x ∉ halfSpace 0 → p x = 0 ∧ ∀ i, G i x = 0) ∧
      (∀ᵐ x ∂volume, x ∈ halfBall d R →
        p x = (u : H1amb Ω) 0 (shear 0 γ x) ∧ ∀ i, G i x = shearGrad 0 γ g i x) := by
  intro g
  let δ := truncatedGraph 0 γ 0 hr
  have he (x : E) (hx : x ∈ ball 0 R) : δ x = γ x := by
    simp [δ, truncatedGraph, cylinderBump_eq_one hr hx]
  have hs (x : E) (hx : x ∈ ball 0 R) : shear 0 δ x = shear 0 γ x := by
    simp only [shear, he x hx]
  obtain ⟨M,hM⟩ := exists_bound_partialD_truncatedGraph (z := 0) hr hc hi
  obtain ⟨p,G,hw,hz,hg⟩ := bounded_patch ho u (contDiff_truncatedGraph hr hc)
    (indepCoord_truncatedGraph hr hi) hM (R := R)
    (fun x hx => by rw [hs x hx]; exact hpatch x hx)
  refine ⟨p,G,hw,hz,?_⟩
  filter_upwards [hg] with x hy hx
  have heq : δ =ᶠ[𝓝 x] γ := Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx.1) he
  have hd (i) : partialD i δ x = partialD i γ x := by rw [partialD, partialD, heq.fderiv_eq]
  have h := hy hx
  change p x = (u : H1amb Ω) 0 (shear 0 δ x) ∧ ∀ i, G i x = shearGrad 0 δ g i x at h
  simpa only [shearGrad, hs x hx.1, hd] using h

open EllipticPdes.Campanato.Haar
open scoped NNReal

/-- The chart enters through its prescribed Lipschitz bound. -/
theorem common_dirichlet_iteration :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : CkChart (d + 1) 3) (_hc : c.dir = 0)
    (_hn : ∀ i j, shearMatrix 0 c.graph 0 i j = if i = j then 1 else 0)
    {K : Set E} (L : ℝ≥0), LipschitzOnWith L (shearMatrix 0 c.graph) K →
    ∀ {ρ : ℝ}, 0 < ρ → ∀ {Ω : Set E}, MeasurableSet Ω → ∀ u : H01 Ω,
    (∀ x ∈ ball (0 : E) ρ, shear 0 c.graph x ∈ Ω ↔ x ∈ halfSpace 0) →
    let g := fun i : Fin (d + 1) => ⇑((u : H1amb Ω) i.succ)
    ∃ Q : FluxL2 d, (∀ᵐ x ∂volume, x ∈ halfBall d (ρ/2) →
      ∀ i, Q i x = shearGrad 0 c.graph g i x) ∧
    ∀ {f : E → ℝ},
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
    (∀ n, let H := (d + 1 : ℝ)^2 * (D n + V n * B^2)
          let W := 2 * r n * ‖(hf n).toLp _‖ +
            Real.sqrt ((d + 1 : ℝ) * ((L : ℝ) * r n)^2 * H)
          8 * W^2 + 2 * (C * (8 * W^2 + 2 * D n) *
            (r (n+1) / R n) ^ (d + 1+2)) ≤ D (n+1)) →
    ∀ n i, gradientExcess Q i (r n) ≤ D n ∧
      |ballAverage (reflectedGradient Q i) 0 (r n)| ≤ B := by
  obtain ⟨C,hC,h⟩ := common_chart_iteration (d := d)
  refine ⟨C,hC,?_⟩
  intro c hc hn K L hLip ρ hr Ω ho u hpatch g
  have hind := c.graph_indep
  rw [hc] at hind
  obtain ⟨p,G,hw,hz,hg⟩ := dirichlet_patch ho u (c.graph_contDiff.of_le (by norm_num))
    hind hr hpatch
  obtain ⟨Q,he,ht⟩ := h c hc hn L hLip hr p G hw hz
  have hsub : ball (0 : E) (ρ/2) ⊆ ball 0 ρ := ball_subset_ball (by linarith)
  have hu : halfBall d (ρ/2) ⊆ halfBall d ρ :=
    fun _ hx => ⟨hsub hx.1, hx.2⟩
  refine ⟨Q,?_,?_⟩
  · filter_upwards [he,hg] with x hx hy hsmall
    exact fun i => (hx hsmall.1 i).trans ((hy (hu hsmall)).2 i)
  · intro f hweak
    exact ht (fun x hx => (hpatch x (hsub hx.1)).mpr hx.2)
      (fun i => hg.mono fun _ hy hx => (hy (hu hx)).2 i) hweak

/-- Start the boundary iteration from Dirichlet data in chart coordinates.
The weak equation uses the original gradient on the physical domain. -/
theorem dirichlet_iteration (c : CkChart (d + 1) 3) (hc : c.dir = 0)
    (hn : ∀ i j, shearMatrix 0 c.graph 0 i j = if i = j then 1 else 0)
    {K : Set E} (hk : IsCompact K) :
    ∃ (C : ℝ) (L : ℝ≥0), 0 ≤ C ∧
    ∀ {ρ : ℝ}, 0 < ρ → ∀ {Ω : Set E}, MeasurableSet Ω → ∀ u : H01 Ω,
    (∀ x ∈ ball (0 : E) ρ, shear 0 c.graph x ∈ Ω ↔ x ∈ halfSpace 0) →
    let g := fun i : Fin (d + 1) => ⇑((u : H1amb Ω) i.succ)
    ∃ Q : FluxL2 d, (∀ᵐ x ∂volume, x ∈ halfBall d (ρ/2) →
      ∀ i, Q i x = shearGrad 0 c.graph g i x) ∧
    ∀ {f : E → ℝ},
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
    (∀ n, let H := (d + 1 : ℝ)^2 * (D n + V n * B^2)
          let W := 2 * r n * ‖(hf n).toLp _‖ +
            Real.sqrt ((d + 1 : ℝ) * ((L : ℝ) * r n)^2 * H)
          8 * W^2 + 2 * (C * (8 * W^2 + 2 * D n) *
            (r (n+1) / R n) ^ (d + 1+2)) ≤ D (n+1)) →
    ∀ n i, gradientExcess Q i (r n) ≤ D n ∧
      |ballAverage (reflectedGradient Q i) 0 (r n)| ≤ B := by
  obtain ⟨L, hl, _⟩ := shearMatrix_lipschitz c hk
  rw [hc] at hl
  obtain ⟨C,hC,h⟩ := common_dirichlet_iteration (d := d)
  exact ⟨C,L,hC,h c hc hn L hl⟩

end EllipticPdes.Regularity
