/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.UniformGradient
public import EllipticPdes.Regularity.Boundary.PhysicalEnergy

/-! # Gradient terms in tangential flux estimates -/

@[expose] public section
noncomputable section
open MeasureTheory Metric EllipticPdes.Sobolev EllipticPdes.Extension
open EllipticPdes.Campanato.Haar
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- One energy bound at the patch radius controls both initial quantities
for every chart in the family. The smaller volume pays for the first step. -/
theorem initial_gradient_bounds (Q : FluxL2 d) {s a R H : ℝ}
    (hs : 0 < s) (ha : 0 < a) (ha1 : a ≤ 1) (hsR : s ≤ R)
    (he : ∀ i, (∫ y in ball 0 R, (reflectedGradient Q i y)^2) ≤ H)
    {M : ℝ} (hm : Real.sqrt (H / volume.real (ball (0 : E) (s * a^1))) ≤ M) :
    (∀ i, |ballAverage (reflectedGradient Q i) 0 s| ≤ M) ∧
    (∀ i, gradientExcess Q i s ≤ volume.real (ball (0 : E) (s * a^1)) * M^2) := by
  let V := volume.real (ball (0 : E) (s * a^1))
  have hv : 0 < V := by
    unfold V
    rw [measureReal_ball_rpow _ (by positivity)]
    exact mul_pos (by positivity) unitBallVolume_pos
  have hv' : V ≤ volume.real (ball (0 : E) s) :=
    measureReal_mono (ball_subset_ball (mul_le_of_le_one_right hs.le (by simpa using ha1)))
      measure_ball_lt_top.ne
  have hb : H ≤ V * M^2 := by
    rw [mul_comm, ← div_le_iff₀ hv]
    exact (le_trans (le_max_left _ 0) Real.sq_sqrt'.symm.le).trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2)
  have h (i) : gradientExcess Q i s +
      volume.real (ball (0 : E) s) * (ballAverage (reflectedGradient Q i) 0 s)^2 ≤ V * M^2 := by
    have hi := reflectedGradient_mem Q i
    have ht := setIntegral_mono_set (hi.integrable_sq.integrableOn (s := ball 0 R))
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (ball_subset_ball hsR).eventuallyLE
    have hx := ball_variance hi 0 s 0
    simp only [sub_zero] at hx
    exact hx.ge.trans (ht.trans ((he i).trans hb))
  constructor
  · intro i
    have hn : 0 ≤ gradientExcess Q i s := integral_nonneg fun _ => sq_nonneg _
    have ht := (le_add_of_nonneg_left hn).trans (h i)
    have hl := (mul_le_mul_of_nonneg_right hv' (sq_nonneg _)).trans ht
    exact (sq_le_sq.mp (le_of_mul_le_mul_left hl hv)).trans_eq
      (abs_of_nonneg ((Real.sqrt_nonneg _).trans hm))
  · exact fun i => (le_add_of_nonneg_right
      (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))).trans (h i)

/-- Estimate the oscillation and mean terms in the frozen tangential
flux error at every radius. The quotient term retains its factor r². -/
theorem gradient_error_terms (Q : FluxL2 d) {s a M : ℝ} (hs : 0 < s) (ha : 0 < a)
    (ha1 : a < 1) (hm : 0 ≤ M)
    (he : ∀ n : ℕ, ∀ i, gradientExcess Q i (s * a^n) ≤
        volume.real (ball (0 : E) (s * a^(n+1))) * (M * (1/2 : ℝ)^n)^2 ∧
        |ballAverage (reflectedGradient Q i) 0 (s * a^n)| ≤ 3*M)
    {r : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    let α := Real.log (1/2) / Real.log a
    let b := fun i => ballAverage (reflectedGradient Q i) 0 r
    (∫ x in halfBall d r, (∑ i, |Q i x - b i|)^2) +
        r^2 * (∑ i, |b i|)^2 * volume.real (halfBall d r) ≤
      (d+1 : ℝ)^2 * (volume.real (ball (0 : E) r) * (2*M * (r/s)^α)^2) +
        r^2 * ((d+1 : ℝ) * (4*M))^2 * volume.real (halfBall d r) := by
  intro α b
  have h := (gradient_rate Q hs ha ha1 hm he).2 r hr hrs
  refine add_le_add (half_shift_energy Q b (fun i => (h i).1)) ?_
  have hb : ∑ i, |b i| ≤ (d+1 : ℝ) * (4*M) := by
    simpa [b, Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).2
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hb 2)
    (sq_nonneg r)) ENNReal.toReal_nonneg

/-- Reflection doubles the energy on the upper half-ball for either parity. -/
theorem reflected_ball_energy (Q : FluxL2 d) (i : Fin (d+1)) (r : ℝ) :
    (∫ x in ball 0 r, (reflectedGradient Q i x)^2) =
      2 * ∫ x in halfBall d r, (Q i x)^2 := by
  let B := ball (0 : E) r
  let f := B.indicator (fun x => (reflectedGradient Q i x)^2)
  have hi : Integrable f volume :=
    (reflectedGradient_mem Q i).integrable_sq.indicator measurableSet_ball
  have h := integral_split_interface (j := 0) hi.integrableOn hi.integrableOn
  rw [setIntegral_halfSpaceNeg] at h
  have he : (∫ x in halfSpace 0, B.indicator (fun y => (Q i y)^2) x) =
      ∫ x in halfBall d r, (Q i x)^2 := by
    rw [integral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball]
    rfl
  rw [← integral_indicator measurableSet_ball, h, two_mul, ← he]
  apply congrArg₂ (· + ·)
  · apply setIntegral_congr_fun (measurableSet_halfSpace _)
    intro x hx
    by_cases hy : x ∈ B <;> simp [f, hy, reflectedGradient, signedExt_of_nonneg (le_of_lt hx)]
  · apply setIntegral_congr_fun (measurableSet_halfSpace _)
    intro x hx
    have hb : reflectLI 0 x ∈ B ↔ x ∈ B := by simp [B, mem_ball, dist_zero_right]
    by_cases hy : x ∈ B
    · simp only [f, Set.indicator_of_mem (hb.mpr hy), Set.indicator_of_mem hy,
        reflectedGradient, signedExt_reflectLI hx, mul_pow, neg_sq]
      rw [sq (reflectSign _ _), reflectSign_mul_self, one_mul]
    · simp only [f, Set.indicator_of_notMem (mt hb.mp hy), Set.indicator_of_notMem hy]

open scoped NNReal

/-- Uniform decay across boundary centres from a common chart radius,
and coefficient bound. The data enter through the forcing and physical energy. -/
theorem boundary_gradient_family {ρ : ℝ} (hr : 0 < ρ) (L : ℝ≥0) (H F : ℝ) :
    ∃ s α M : ℝ, 0 < s ∧ s ≤ ρ / 2 ∧ 0 < α ∧ 0 ≤ M ∧
    ∀ (c : CkChart (d + 1) 3) (_hc : c.dir = 0)
    (_hn : ∀ i j, shearMatrix 0 c.graph 0 i j = if i = j then 1 else 0)
    (_hl : LipschitzOnWith L (shearMatrix 0 c.graph) (closedBall 0 ρ))
    {Ω : Set E} (_ho : MeasurableSet Ω) (u : H01 Ω)
    (_hp : ∀ x ∈ ball (0 : E) ρ, shear 0 c.graph x ∈ Ω ↔ x ∈ halfSpace 0)
    {f : E → ℝ} (_hf : AEStronglyMeasurable (f ∘ shear 0 c.graph) volume)
    (_hb : ∀ x ∈ halfBall d (ρ / 2), |f (shear 0 c.graph x)| ≤ F)
    (_he : ∀ i : Fin (d+1), (∫ x in Ω, ((u : H1amb Ω) i.succ x)^2) ≤ H)
    (_hw : ∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x in Ω, ∑ i : Fin (d + 1), (u : H1amb Ω) i.succ x * partialD i ψ x =
        ∫ x in Ω, f x * ψ x),
    ∃ Q : FluxL2 d, (∀ᵐ x ∂volume, x ∈ halfBall d (ρ / 2) →
      ∀ i, Q i x = shearGrad 0 c.graph (fun j => ⇑((u : H1amb Ω) j.succ)) i x) ∧
    ∀ r : ℝ, 0 < r → r ≤ s → ∀ i,
      gradientExcess Q i r ≤ volume.real (ball (0 : E) r) * (2*M * (r/s)^α)^2 ∧
      |ballAverage (reflectedGradient Q i) 0 r| ≤ 4*M := by
  obtain ⟨a,s,ha,ha4,hs,hsρ,h⟩ := common_gradient (d := d) hr L
  have ha1 : a < 1 := by linarith
  let J := 2 * (H + (1 + L * ρ) * H)
  let M := max |F| (Real.sqrt (2*J / volume.real (ball (0 : E) (s * a^1))))
  have hm : 0 ≤ M := (abs_nonneg F).trans (le_max_left _ _)
  refine ⟨s, Real.log (1/2) / Real.log a, M, hs, hsρ,
    div_pos_of_neg_of_neg (Real.log_neg (by norm_num) (by norm_num)) (Real.log_neg ha ha1), hm, ?_⟩
  intro c hc hn hl Ω ho u hp f hf hb he hw
  obtain ⟨Q,hQ,hd⟩ := h c hc hn hl ho u hp hf hb hw
  have hind := c.graph_indep
  rw [hc] at hind
  have hu : halfBall d (ρ / 2) ⊆ shear 0 c.graph ⁻¹' Ω :=
    fun x hx => (hp x (ball_subset_ball (half_le_self hr.le) hx.1)).mpr hx.2
  have hj := physical_energy (c.graph_contDiff.differentiable (by norm_num)) hind hl
    (by simpa using hn 0 0) hr hu (fun i => Lp.memLp ((u : H1amb Ω) i.succ)) he
  have hi (i) : (∫ x in ball 0 (ρ / 2), (reflectedGradient Q i x)^2) ≤ 2*J := by
    rw [reflected_ball_energy]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine le_trans (le_of_eq (setIntegral_congr_ae (measurableSet_halfBall d _) ?_)) (hj i)
    filter_upwards [hQ] with x hx hy
    rw [hx hy i]
  obtain ⟨hb₀,he₀⟩ := initial_gradient_bounds Q hs ha ha1.le hsρ hi (M := M) (le_max_right _ _)
  exact ⟨Q,hQ,(gradient_rate Q hs ha ha1 hm (hd M (le_max_left _ _) hb₀ he₀)).2⟩

end EllipticPdes.Regularity
