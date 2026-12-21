/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.DirichletPatch
public import EllipticPdes.Regularity.Boundary.ScaleCondition

/-! # Uniform decay at the centre of a normalised boundary chart -/

@[expose] public section
noncomputable section
open MeasureTheory Metric EllipticPdes.Sobolev EllipticPdes.Extension
open EllipticPdes.Campanato.Haar
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

open scoped NNReal

/-- The contraction and initial radius work for every normalised chart
with the given patch radius and shear bound. -/
theorem common_gradient {ρ : ℝ} (hr : 0 < ρ) (L : ℝ≥0) :
    ∃ a s : ℝ, 0 < a ∧ 4*a ≤ 1 ∧ 0 < s ∧ s ≤ ρ / 2 ∧
    ∀ (c : CkChart (d + 1) 3) (_hc : c.dir = 0)
    (_hn : ∀ i j, shearMatrix 0 c.graph 0 i j = if i = j then 1 else 0)
    (_hl : LipschitzOnWith L (shearMatrix 0 c.graph) (closedBall 0 ρ))
    {Ω : Set E} (_ho : MeasurableSet Ω) (u : H01 Ω)
    (_hp : ∀ x ∈ ball (0 : E) ρ, shear 0 c.graph x ∈ Ω ↔ x ∈ halfSpace 0)
    {f : E → ℝ} (_hf : AEStronglyMeasurable (f ∘ shear 0 c.graph) volume)
    {F : ℝ} (_hb : ∀ x ∈ halfBall d (ρ / 2), |f (shear 0 c.graph x)| ≤ F)
    (_hw : ∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x in Ω, ∑ i : Fin (d + 1), (u : H1amb Ω) i.succ x * partialD i ψ x =
        ∫ x in Ω, f x * ψ x),
    ∃ Q : FluxL2 d, (∀ᵐ x ∂volume, x ∈ halfBall d (ρ / 2) →
      ∀ i, Q i x = shearGrad 0 c.graph (fun j => ⇑((u : H1amb Ω) j.succ)) i x) ∧
    ∀ M : ℝ, |F| ≤ M →
      (∀ i, |ballAverage (reflectedGradient Q i) 0 s| ≤ M) →
      (∀ i, gradientExcess Q i s ≤ volume.real (ball (0 : E) (s * a^1)) * M^2) →
      ∀ n : ℕ, ∀ i, gradientExcess Q i (s * a^n) ≤
        volume.real (ball (0 : E) (s * a^(n+1))) * (M * (1/2 : ℝ)^n)^2 ∧
        |ballAverage (reflectedGradient Q i) 0 (s * a^n)| ≤ 3*M := by
  obtain ⟨C,hC,hit⟩ := common_dirichlet_iteration (d := d)
  obtain ⟨a,ha,ha4,s,hs,hsρ,hscale⟩ :=
    choose_scales d (C := C) (L := L) (show 0 < ρ / 2 by positivity)
  refine ⟨a,s,ha,ha4,hs,hsρ,?_⟩
  intro c hc hn hl Ω ho u hp f hf F hb hw
  obtain ⟨Q,he,hd⟩ := hit c hc hn L hl hr ho u hp
  let R := fun n : ℕ => s * a^n / 4
  have hR (n) : 0 < R n := by unfold R; positivity
  have hrec (n) : R (n+1) = a * R n := by unfold R; rw [pow_succ]; ring
  have hstep (n) : 4 * R (n+1) ≤ R n := by
    rw [hrec, ← mul_assoc]
    exact mul_le_of_le_one_left (hR n).le ha4
  have heq (n) : 4 * R n = s * a^n := by unfold R; ring
  have h0 : 4 * R 0 ≤ ρ / 2 := by simpa [heq] using hsρ
  have hsub (n) : halfBall d (4 * R n) ⊆ halfBall d (ρ / 2) := by
    have hl : 4 * R n ≤ ρ / 2 := by
      rw [heq]
      exact (mul_le_of_le_one_right hs.le (pow_le_one₀ ha.le (by linarith))).trans hsρ
    exact fun _ h => ⟨ball_subset_ball hl h.1, h.2⟩
  refine ⟨Q,he,?_⟩
  intro M hF hmean hinit
  have hm0 := (abs_nonneg F).trans hF
  have hbound (n) (x) (hx : x ∈ halfBall d (4 * R n)) :
      |(f ∘ shear 0 c.graph) x| ≤ M :=
    (hb x (hsub n hx)).trans ((le_abs_self _).trans hF)
  have hmem (n) : MemLp ((halfBall d (4 * R n)).indicator (f ∘ shear 0 c.graph)) 2 volume := by
    have hme := measurableSet_halfBall d (4 * R n)
    have ht : volume (halfBall d (4 * R n)) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
    apply (memLp_indicator_const 2 hme.nullMeasurableSet M (Or.inr ht)).mono (hf.indicator hme)
    filter_upwards with x
    by_cases hx : x ∈ halfBall d (4 * R n)
    · simpa [hx, Real.norm_eq_abs, abs_of_nonneg hm0] using hbound n x hx
    · simp [hx]
  have hall := hd hw R hR hstep h0
    ((ball_subset_ball (h0.trans (by linarith : ρ / 2 ≤ ρ))).trans ball_subset_closedBall)
    hmem (A := M) (q := 1/2) hm0 (by norm_num) (by norm_num)
  have hcnd := geometric_scale_condition d (L := L) (M := M) (B := M + M / (1 - 1/2))
    (q := 1/2) hC (sq_nonneg M) ha (by linarith) (by norm_num) R
    (fun n => ‖(hmem n).toLp _‖) hR hrec
    (fun n => forcing_energy_bound (hmem n)
      ((ae_restrict_mem (measurableSet_halfBall d _)).mono (hbound n)))
    (by simpa only [heq, pow_zero, mul_one] using hscale M)
  specialize hall (by simpa only [heq, pow_zero, mul_one] using hmean)
    (by simpa only [heq, pow_zero, mul_one] using hinit) hcnd
  simpa only [heq, show M + M / (1 - 1/2) = 3*M by ring] using hall

/-- For bounded forcing the initial gradient and chart determine all
constants. No decay hypothesis is imposed on the solution. -/
theorem uniform_gradient (c : CkChart (d + 1) 3) (hc : c.dir = 0)
    (hn : ∀ i j, shearMatrix 0 c.graph 0 i j = if i = j then 1 else 0)
    {ρ : ℝ} (hr : 0 < ρ) {Ω : Set E} (ho : MeasurableSet Ω) (u : H01 Ω)
    (hp : ∀ x ∈ ball (0 : E) ρ, shear 0 c.graph x ∈ Ω ↔ x ∈ halfSpace 0)
    {f : E → ℝ} (hf : AEStronglyMeasurable (f ∘ shear 0 c.graph) volume)
    {F : ℝ} (hb : ∀ x ∈ halfBall d (ρ / 2), |f (shear 0 c.graph x)| ≤ F)
    (hw : ∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x in Ω, ∑ i : Fin (d + 1), (u : H1amb Ω) i.succ x * partialD i ψ x =
        ∫ x in Ω, f x * ψ x) :
    ∃ Q : FluxL2 d, (∀ᵐ x ∂volume, x ∈ halfBall d (ρ / 2) →
      ∀ i, Q i x = shearGrad 0 c.graph (fun j => ⇑((u : H1amb Ω) j.succ)) i x) ∧
    ∃ a s M : ℝ, 0 < a ∧ 4*a ≤ 1 ∧ 0 < s ∧ s ≤ ρ / 2 ∧ 0 ≤ M ∧
      ∀ n : ℕ, ∀ i, gradientExcess Q i (s * a^n) ≤
        volume.real (ball (0 : E) (s * a^(n+1))) * (M * (1/2 : ℝ)^n)^2 ∧
        |ballAverage (reflectedGradient Q i) 0 (s * a^n)| ≤ 3*M := by
  obtain ⟨L, hl, _⟩ := shearMatrix_lipschitz c (isCompact_closedBall (0 : E) ρ)
  rw [hc] at hl
  obtain ⟨a,s,ha,ha4,hs,hsρ,h⟩ := common_gradient (d := d) hr L
  obtain ⟨Q,he,hd⟩ := h c hc hn hl ho u hp hf hb hw
  let V := volume.real (ball (0 : E) (s * a^1))
  have hv : 0 < V := by
    unfold V
    rw [measureReal_ball_rpow _ (by positivity)]
    exact mul_pos (by positivity) unitBallVolume_pos
  let b := fun i => max |ballAverage (reflectedGradient Q i) 0 s|
    (Real.sqrt (gradientExcess Q i s / V))
  obtain ⟨m, hm⟩ := (Set.finite_range b).bddAbove
  let M := max m |F|
  have hm0 : 0 ≤ M := (abs_nonneg _).trans (le_max_right _ _)
  have hu (i) : b i ≤ M := (hm (Set.mem_range_self i)).trans (le_max_left _ _)
  have hinit (i) : gradientExcess Q i s ≤ V * M^2 := by
    have hl := (le_max_right _ _).trans (hu i)
    rw [mul_comm, ← div_le_iff₀ hv]
    exact (le_trans (le_max_left _ 0) Real.sq_sqrt'.symm.le).trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hl 2)
  exact ⟨Q, he, a, s, M, ha, ha4, hs, hsρ, hm0,
    hd M (le_max_right _ _) (fun i => (le_max_left _ _).trans (hu i)) hinit⟩

/-- At every intermediate radius the mean stays bounded and the
root mean square oscillation decays with a positive exponent. -/
theorem gradient_rate (Q : FluxL2 d) {s a M : ℝ} (hs : 0 < s) (ha : 0 < a)
    (ha1 : a < 1) (hm : 0 ≤ M)
    (he : ∀ n : ℕ, ∀ i, gradientExcess Q i (s * a^n) ≤
        volume.real (ball (0 : E) (s * a^(n+1))) * (M * (1/2 : ℝ)^n)^2 ∧
        |ballAverage (reflectedGradient Q i) 0 (s * a^n)| ≤ 3*M) :
    let α := Real.log (1/2) / Real.log a
    0 < α ∧ ∀ r : ℝ, 0 < r → r ≤ s → ∀ i,
      gradientExcess Q i r ≤ volume.real (ball (0 : E) r) * (2*M * (r/s)^α)^2 ∧
      |ballAverage (reflectedGradient Q i) 0 r| ≤ 4*M := by
  intro α
  have hlog := Real.log_neg ha ha1
  have hα : 0 < α := div_pos_of_neg_of_neg (Real.log_neg (by norm_num) (by norm_num)) hlog
  have hpow : a^α = (1/2 : ℝ) := by
    rw [Real.rpow_def_of_pos ha]
    dsimp [α]
    rw [mul_div_cancel₀ _ hlog.ne, Real.exp_log (by norm_num)]
  refine ⟨hα, ?_⟩
  intro r hr hrs i
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near_of_lt_one (div_pos hr hs)
    ((div_le_one hs).mpr hrs) ha ha1
  have hlow : s * a^(n+1) ≤ r := by rw [mul_comm]; exact ((lt_div_iff₀ hs).mp hl).le
  have hhigh : r ≤ s * a^n := by rw [mul_comm]; exact (div_le_iff₀ hs).mp hu
  have hvol : volume.real (ball (0 : E) (s * a^(n+1))) ≤ volume.real (ball (0 : E) r) :=
    measureReal_mono (ball_subset_ball hlow) measure_ball_lt_top.ne
  have hb := (he n i).1.trans (mul_le_mul_of_nonneg_right hvol (sq_nonneg _))
  have hrate := Real.rpow_le_rpow (by positivity) hl.le hα.le
  rw [← Real.rpow_natCast_mul ha.le, mul_comm, Real.rpow_mul_natCast ha.le, hpow,
    pow_succ] at hrate
  let v := reflectedGradient Q i
  have hv := reflectedGradient_mem Q i
  constructor
  · let c := ballAverage v 0 (s * a^n)
    have hi : MemLp (fun y => v y - c) 2 (volume.restrict (ball 0 (s * a^n))) :=
      (hv.restrict _).sub (memLp_const _)
    have hsub := setIntegral_mono_set hi.integrable_sq
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (ball_subset_ball hhigh).eventuallyLE
    change (∫ y in ball 0 r, (v y - c)^2) ≤ gradientExcess Q i (s * a^n) at hsub
    rw [ball_variance hv] at hsub
    refine le_trans (le_trans (le_add_of_nonneg_right
      (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))) hsub) (hb.trans ?_)
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    exact pow_le_pow_left₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_left hrate hm]) 2
  · have hdiff := mean_change hv 0 hr hhigh (by positivity) hb
    have htri := abs_sub_abs_le_abs_sub (ballAverage v 0 r) (ballAverage v 0 (s * a^n))
    have hlim := mul_le_of_le_one_right hm (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num) (n := n))
    linarith [(he n i).2]

/-- Existence form of the common decay rate. -/
theorem gradient_all_radii (Q : FluxL2 d) {s a M : ℝ} (hs : 0 < s) (ha : 0 < a)
    (ha1 : a < 1) (hm : 0 ≤ M)
    (he : ∀ n : ℕ, ∀ i, gradientExcess Q i (s * a^n) ≤
        volume.real (ball (0 : E) (s * a^(n+1))) * (M * (1/2 : ℝ)^n)^2 ∧
        |ballAverage (reflectedGradient Q i) 0 (s * a^n)| ≤ 3*M) :
    ∃ α : ℝ, 0 < α ∧ ∀ r : ℝ, 0 < r → r ≤ s → ∀ i,
      gradientExcess Q i r ≤ volume.real (ball (0 : E) r) * (2*M * (r/s)^α)^2 ∧
      |ballAverage (reflectedGradient Q i) 0 r| ≤ 4*M := by
  exact ⟨Real.log (1/2) / Real.log a, gradient_rate Q hs ha ha1 hm he⟩

end EllipticPdes.Regularity
