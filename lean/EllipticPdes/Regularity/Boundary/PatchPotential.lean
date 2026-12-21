/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.GradientDecay
public import EllipticPdes.Regularity.Boundary.TangentialDiffQuotient
public import EllipticPdes.Regularity.ExtendCutoff

/-! # Localising a zero-extended weak potential across the plane -/

@[expose] public section
noncomputable section
open MeasureTheory Metric EllipticPdes.Sobolev EllipticPdes.Extension Filter
open scoped Topology ENNReal
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- A cutoff on the full ball preserves the trace across the flat face.
The input derivative identity is required across the plane. The output
gradient agrees with the given gradient throughout the smaller ball. -/
theorem patch_potential {R : ℝ} (hr : 0 < R)
    (p : L2D (ball (0 : E) R)) (G : Fin (d+1) → L2D (ball (0 : E) R))
    (hw : ∀ i, HasWeakDerivOn (ball 0 R) i p (G i))
    (hz : ∀ᵐ x ∂volume.restrict (ball 0 R), x ∉ halfSpace 0 → p x = 0 ∧ ∀ i, G i x = 0) :
    ∃ (u : EucL2 (d+1)) (Q : FluxL2 d),
      (∀ i, HasWeakDeriv i u (Q i)) ∧
      (∀ i, Integrable (Q i) volume) ∧
      (∀ᵐ x ∂volume, x ∉ halfSpace 0 → u x = 0 ∧ ∀ i, Q i x = 0) ∧
      (∀ᵐ x ∂volume, x ∈ ball 0 (R/2) → u x = p x ∧ ∀ i, Q i x = G i x) := by
  obtain ⟨χ, hχ, hone, _, _⟩ := exists_tangentialCutoff (d := d) hr
  let W := ball (0 : E) R
  have hm : MeasurableSet W := measurableSet_ball
  let P := extendL2 hm p
  let D := fun i => extendL2 hm (G i)
  have hc (q : ℝ≥0∞) : MemLp χ q volume :=
    hχ.1.continuous.memLp_of_hasCompactSupport hχ.2.1
  have hd (i) (q : ℝ≥0∞) : MemLp (partialD i χ) q volume :=
    (hχ.continuous_partialD i).memLp_of_hasCompactSupport (hχ.hasCompactSupport_partialD i)
  have hu : MemLp (fun x => χ x * P x) 2 volume := (hc ∞).fun_mul (Lp.memLp P)
  let u := hu.toLp _
  let F := fun i x => partialD i χ x * P x + χ x * D i x
  have hf (i) : MemLp (F i) 2 volume :=
    ((hd i ∞).fun_mul (Lp.memLp P)).add ((hc ∞).fun_mul (Lp.memLp (D i)))
  let Q : FluxL2 d := WithLp.toLp 2 fun i => (hf i).toLp _
  have hq (i) : ⇑(Q i) =ᵐ[volume] F i := (hf i).coeFn_toLp
  have he : ⇑u =ᵐ[volume] fun x => χ x * P x := hu.coeFn_toLp
  have hp : ⇑P =ᵐ[volume] W.indicator p := coeFn_extendL2 hm p
  have hg (i) : ⇑(D i) =ᵐ[volume] W.indicator (G i) := coeFn_extendL2 hm _
  refine ⟨u, Q, fun i => hasWeakDeriv_extend_mulTest hm hχ (hw i) he (hq i), ?_, ?_, ?_⟩
  · intro i
    have hi : Integrable (F i) volume :=
      ((hd i 2).integrable_mul (Lp.memLp P)).add ((hc 2).integrable_mul (Lp.memLp (D i)))
    exact hi.congr (hq i).symm
  · filter_upwards [he, hp, ae_all_iff.mpr hq, ae_all_iff.mpr hg,
      (ae_restrict_iff' hm).mp hz] with x hx hy hq' hg' hz' hn
    have hv : P x = 0 ∧ ∀ i, D i x = 0 := by
      by_cases h : x ∈ W
      · obtain ⟨h₁,h₂⟩ := hz' h hn
        simp [hy, hg', h, h₁, h₂]
      · simp [hy, hg', h]
    simp [hx, hq', F, hv.1, hv.2]
  · filter_upwards [he, hp, ae_all_iff.mpr hq, ae_all_iff.mpr hg] with x hx hy hq' hg' h
    have hm' : x ∈ W := ball_subset_ball (by linarith : R/2 ≤ R) h
    have hc' : χ =ᶠ[𝓝 x] fun _ => 1 :=
      hone.filter_mono (nhds_le_nhdsSet (ball_subset_closedBall h))
    have hzero (i) : partialD i χ x = 0 := by
      rw [partialD, hc'.fderiv_eq]
      simp
    simp [hx, hq', F, hzero, hc'.eq_of_nhds, hy, hg', hm']

end EllipticPdes.Regularity
