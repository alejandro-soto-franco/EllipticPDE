/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.GradientTerms
public import EllipticPdes.Regularity.Boundary.FrozenTest

/-! # Uniform Hessian decay for shrinking tangential steps -/

@[expose] public section
noncomputable section
open MeasureTheory Metric EllipticPdes.Sobolev EllipticPdes.Extension
open EllipticPdes.Campanato.Haar
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))
open Filter
open scoped Topology

/-- The translated equation holds only for steps shorter than the
current radius. At each finite stage intersect the finitely many
eventual bounds before moving to the next radius. -/
theorem eventual_iteration {ι : Type} {l : Filter ι} (Q : ι → FluxL2 d)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hs : ∀ n, r (n+1) ≤ r n)
    {q M : ℝ} (hq : 0 < q) (hq2 : q ≤ 1/2) (hm : 0 ≤ M) :
    let V := fun n => volume.real (ball (0 : E) (r n))
    let D := fun n : ℕ => V (n+1) * (M * q^n)^2
    (∀ᶠ h in l, ∀ i, gradientExcess (Q h) i (r 0) ≤ D 0 ∧
      |ballAverage (reflectedGradient (Q h) i) 0 (r 0)| ≤ M) →
    (∀ n, ∀ᶠ h in l, (∫ y in halfBall d (r n), (∑ i, |Q h i y|)^2) ≤
      (d+1 : ℝ)^2 * (D n + V n * (3*M)^2) →
      ∀ i, gradientExcess (Q h) i (r n) ≤ D n → gradientExcess (Q h) i (r (n+1)) ≤ D (n+1)) →
    ∀ n, ∀ᶠ h in l, ∀ i, gradientExcess (Q h) i (r n) ≤ D n ∧
      |ballAverage (reflectedGradient (Q h) i) 0 (r n)| ≤ 3*M := by
  intro V D hbase hstep
  have aux (n : ℕ) : ∀ᶠ h in l, ∀ i, gradientExcess (Q h) i (r n) ≤ D n ∧
      |ballAverage (reflectedGradient (Q h) i) 0 (r n)| ≤ 3*M - 2*M*q^n := by
    induction n with
    | zero => simpa only [pow_zero, mul_one, show 3*M - 2*M = M by ring] using hbase
    | succ n ih =>
      filter_upwards [ih,hstep n] with h hh ht
      have hen (i) : (∫ y in ball 0 (r n), (reflectedGradient (Q h) i y)^2) ≤
          D n + V n * (3*M)^2 := by
        have hv := ball_variance (reflectedGradient_mem (Q h) i) 0 (r n) 0
        simp only [sub_zero] at hv
        rw [hv]
        refine add_le_add (hh i).1 (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
        exact sq_le_sq.mpr ((hh i).2.trans ((sub_le_self _ (by positivity)).trans (le_abs_self _)))
      intro i
      refine ⟨ht (half_energy (Q h) hen) i (hh i).1,?_⟩
      have he := mean_change (reflectedGradient_mem (Q h) i) 0 (hr (n+1)) (hs n)
        (M := M * q^n) (by positivity) (hh i).1
      have hb := abs_sub_abs_le_abs_sub (ballAverage (reflectedGradient (Q h) i) 0 (r (n+1)))
        (ballAverage (reflectedGradient (Q h) i) 0 (r n))
      rw [pow_succ]
      linarith [(hh i).2, mul_le_mul_of_nonneg_left hq2 (show 0 ≤ 2*M*q^n by positivity)]
  intro n
  filter_upwards [aux n] with h hh i
  exact ⟨(hh i).1,(hh i).2.trans (sub_le_self _ (by positivity))⟩

/-- The term with L multiplies the unknown quotient energy. K controls
the source and the variation of the original gradient. -/
def HessianComparison {ι : Type} (l : Filter ι) (H : ι → FluxL2 d)
    (ρ C L K β : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ ρ → ∀ᶠ h in l,
    let V := volume.real (ball (0 : E) t)
    let Y := ∫ x in halfBall d t, (∑ i, |H h i x|)^2
    let W := K * t^β * Real.sqrt V + Real.sqrt ((d+1 : ℝ) * (L*t)^2 * Y)
    ∀ r : ℝ, 0 < r → r ≤ t/4 → ∀ i,
      gradientExcess (H h) i r ≤ 8 * W^2 +
        2 * (C * (8 * W^2 + 2 * gradientExcess (H h) i t) * (r/(t/4))^(d+1+2))

/-- Fix all constants before choosing a centre or a quotient family.
A separate small-step threshold is allowed at every scale. -/
theorem uniform_hessian_scales {ι : Type} (l : Filter ι)
    {ρ C L K β : ℝ} (hρ : 0 < ρ) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (hk : 0 ≤ K) (hβ : 0 < β) (hβ1 : β < 1) (E₀ : ℝ) :
    ∃ a s M : ℝ, 0 < a ∧ 4*a ≤ 1 ∧ 0 < s ∧ s ≤ ρ ∧ 0 ≤ M ∧
    ∀ H : ι → FluxL2 d, HessianComparison l H ρ C L K β →
      (∀ᶠ h in l, ∀ i, (∫ y in ball 0 ρ, (reflectedGradient (H h) i y)^2) ≤ E₀) →
      ∀ n : ℕ, ∀ᶠ h in l, ∀ i, gradientExcess (H h) i (s*a^n) ≤
        volume.real (ball (0 : E) (s*a^(n+1))) * (M*(a^β)^n)^2 ∧
        |ballAverage (reflectedGradient (H h) i) 0 (s*a^n)| ≤ 3*M := by
  have hsmall : ∀ᶠ a in 𝓝[>] (0 : ℝ), a^β < (1/2 : ℝ) := by
    have hc' : Continuous (fun a : ℝ => a^β) := continuous_id.rpow_const fun _ => Or.inr hβ.le
    exact hc'.continuousWithinAt.eventually
      (gt_mem_nhds (by simp [Real.zero_rpow hβ.ne']))
  have hrate : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      4 * C * 4 ^ (d + 1 + 2) * a^2 < (a^β)^2 := by
    let D := 4 * C * 4 ^ (d + 1 + 2)
    have he : 0 < 1 - β := by linarith
    have hcont : Continuous (fun a : ℝ => D * (a^(1-β))^2) :=
      continuous_const.mul ((continuous_id.rpow_const fun _ => Or.inr he.le).pow 2)
    have hlim : ∀ᶠ a in 𝓝[>] (0 : ℝ), D * (a^(1-β))^2 < 1 :=
      hcont.continuousWithinAt.eventually (gt_mem_nhds (by simp [Real.zero_rpow he.ne']))
    filter_upwards [hlim, self_mem_nhdsWithin] with a h ha
    change 0 < a at ha
    have hmul := mul_lt_mul_of_pos_right h (show 0 < (a^β)^2 by positivity)
    rw [one_mul, mul_assoc, ← mul_pow, ← Real.rpow_add ha, sub_add_cancel, Real.rpow_one] at hmul
    exact hmul
  obtain ⟨a,ha,h4,hpow,s,hs,hsρ,hscale⟩ :=
    choose_scales_rate d (C := C) (L := L) hρ hsmall (fun a => a^β) hrate
  have ha1 : a ≤ 1 := by linarith
  let t := fun n : ℕ => s*a^n
  let V := fun n => volume.real (ball (0 : E) (t n))
  let M := max (Real.sqrt (E₀ / V 1)) (K*s^β/s)
  have hm : 0 ≤ M := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have hm' : K*s^β ≤ M*s := (div_le_iff₀ hs).mp (le_max_right _ _)
  have ht (n) : 0 < t n := by unfold t; positivity
  have he (n) : t (n+1) = a*t n := by unfold t; rw [pow_succ]; ring
  have hdec (n) : t (n+1) ≤ t n / 4 := by
    rw [he]
    linarith [mul_le_mul_of_nonneg_right h4 (ht n).le]
  have hsub (n) : t n ≤ ρ :=
    (mul_le_of_le_one_right hs.le (pow_le_one₀ ha.le ha1)).trans hsρ
  let q := a^β
  have hq : 0 < q := by unfold q; positivity
  have haq : a ≤ q := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ha ha1 hβ1.le
  have hvol (n) : V (n+1) = a^(d+1) * V n := by
    unfold V
    rw [measureReal_ball _ (ht _),measureReal_ball _ (ht _),he,mul_pow,
      finrank_euclideanSpace_fin]
    ring
  refine ⟨a,s,M,ha,h4,hs,hsρ,hm,?_⟩
  intro H hcomp hinit
  apply eventual_iteration H t ht (fun n => (hdec n).trans (by linarith [ht n])) hq hpow.le hm
  · filter_upwards [hinit] with h hh i
    obtain ⟨h₁,h₂⟩ := initial_gradient_bounds (H h) hs ha ha1 hsρ hh
      (M := M) (le_max_left _ _)
    simpa [t] using And.intro (h₂ i) (h₁ i)
  intro n
  filter_upwards [hcomp (t n) (ht n) (hsub n)] with h hh hen i hi
  let τ := a^(d+1)
  let D := V (n+1) * (M*q^n)^2
  let Y := (d+1 : ℝ)^2 * (D + V n * (3*M)^2)
  let z := M * Real.sqrt (V n)
  let u := s*q^n
  have hv : 0 ≤ V n := ENNReal.toReal_nonneg
  have hz : z^2 ≤ V n * M^2 := by unfold z; rw [mul_pow,Real.sq_sqrt hv,mul_comm]
  have hu : 0 < u := by unfold u; positivity
  have hu' : t n ≤ u :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le haq n) hs.le
  have hforce : K * (t n)^β * Real.sqrt (V n) ≤ 2 * u * z := by
    have h₁ : K * (t n)^β ≤ M*u := by
      unfold t u
      rw [Real.mul_rpow hs.le (by positivity), ← Real.rpow_natCast_mul ha.le, mul_comm (n : ℝ),
        Real.rpow_mul_natCast ha.le, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul hm' le_rfl (by positivity) (by positivity)
    unfold z
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h₁.trans (by nlinarith [mul_nonneg hm hu.le])) (by positivity)
  have hY : 0 ≤ Y := by unfold Y D V; positivity
  have hb := scale_condition (τ := τ) (κ := (4*a)^(d+1+2)) (N := (d+1 : ℝ))
    (L := L) (B := 3*M) (M := M) (q := q) (r₀ := s)
    (by unfold τ; positivity) (by positivity) hc (by positivity) (sq_nonneg M) hq.le
    (by unfold q; linarith) n hu.le le_rfl hv hz
    (by simpa only [q,τ,show M + M / (1-1/2) = 3*M by ring] using hscale M)
  let W := 2 * u * z + Real.sqrt ((d+1 : ℝ) * (L*u)^2 * Y)
  have htarget : 8*W^2 + 2*(C*(8*W^2+2*D)*(4*a)^(d+1+2)) ≤ V (n+2)*(M*q^(n+1))^2 := by
    unfold W Y D
    rw [hvol (n+1),hvol n]
    exact hb
  have hw : K * (t n)^β * Real.sqrt (V n) +
      Real.sqrt ((d+1 : ℝ)*(L*t n)^2*(∫ x in halfBall d (t n), (∑ j, |H h j x|)^2)) ≤ W := by
    refine add_le_add hforce (Real.sqrt_le_sqrt ?_)
    exact mul_le_mul (by gcongr) hen (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  refine (hh _ (ht (n+1)) (hdec n) i).trans (le_trans ?_ htarget)
  rw [show t (n+1) / (t n / 4) = 4*a by rw [he]; field_simp [(ht n).ne']]
  change gradientExcess (H h) i (t n) ≤ D at hi
  gcongr

private theorem comparison_error {N L Y V X t O P F : ℝ}
    (hn : 0 ≤ N) (hl : 0 ≤ L) (hy : 0 ≤ Y) (hv : 0 ≤ V) (hx : 0 ≤ X)
    (ho : O + P ≤ V * X^2) (hf : F ≤ X * Real.sqrt V) :
    F + Real.sqrt (N * (3 * L^2 * (4*t^2*Y + O + P))) ≤
      (1 + Real.sqrt (3*N)*L)*X*Real.sqrt V + Real.sqrt (N * (4*L*t)^2 * Y) := by
  let a := Real.sqrt (3*N)*L*X*Real.sqrt V
  let b := Real.sqrt (N * (4*L*t)^2 * Y)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have he : Real.sqrt (N * (3 * L^2 * (4*t^2*Y + O + P))) ≤ a+b := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,le_trans ?_ (show a^2 + b^2 ≤ (a+b)^2 by
      nlinarith [mul_nonneg ha hb])⟩
    unfold a b
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hv,
      Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ho (show 0 ≤ N * (3 * L^2) by positivity),
      show 0 ≤ N * L^2 * t^2 * Y by positivity]
  exact (add_le_add hf he).trans_eq (by unfold a b; ring)

/-- Convert the weak chart equation to the iteration inequality.
The two data bounds are evaluated at the physical radius t before
the tangential step is chosen. -/
theorem chart_hessian_comparison (c : CkChart (d+1) 3) (hc : c.dir = 0)
    (hn : ∀ i j, shearMatrix 0 c.graph 0 i j = if i = j then 1 else 0)
    {ρ : ℝ} :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
    ∀ {Ω : Set E}, halfBall d (2*ρ) ⊆ shear 0 c.graph ⁻¹' Ω →
    ∀ {g : Fin (d+1) → E → ℝ} {f : E → ℝ},
    (∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x in Ω, ∑ i, g i x * partialD i ψ x = ∫ x in Ω, f x * ψ x) →
    AEStronglyMeasurable (f ∘ shear 0 c.graph) volume →
    ∀ (Q : FluxL2 d) {u : EucL2 (d+1)},
    (∀ i, ∀ᵐ x ∂volume, x ∈ halfBall d (2*ρ) → Q i x = shearGrad 0 c.graph g i x) →
    (∀ i, HasWeakDeriv i u (Q i)) → (∀ i, Integrable (Q i) volume) →
    (∀ i, ∀ᵐ x ∂volume, x 0 ≤ 0 → Q i x = 0) →
    ∀ {D β : ℝ}, 0 ≤ D →
    (∀ t : ℝ, 0 < t → t ≤ ρ →
      ∃ (a B : ℝ) (b : Fin (d+1) → ℝ), 0 ≤ B ∧
        (∀ x ∈ halfBall d (2*t), |f (shear 0 c.graph x) - a| ≤ B) ∧
        B * Real.sqrt (volume.real (halfBall d (2*t))) ≤
          D * t^β * Real.sqrt (volume.real (ball (0 : E) t)) ∧
        (∫ x in halfBall d t, (∑ i, |Q i x - b i|)^2) +
          t^2 * (∑ i, |b i|)^2 * volume.real (halfBall d t) ≤
          volume.real (ball (0 : E) t) * (D*t^β)^2) →
    ∀ k : Fin d, HessianComparison (𝓝 (0 : ℝ)) (quotientGradient Q k)
      ρ C (4*L) ((1 + Real.sqrt (3*(d+1 : ℝ))*L)*D) β := by
  obtain ⟨L,C,hC,he⟩ := chart_quotient_estimate c hc hn (isCompact_closedBall (0 : E) (2*ρ))
  refine ⟨C,L,hC,L.coe_nonneg,?_⟩
  intro Ω hp g f hw hf Q u hg hq hi hz D β hD hdata k t ht htρ
  obtain ⟨a,B,b,hb,ho,hF,hO⟩ := hdata t ht htρ
  have hs : halfBall d (2*t) ⊆ halfBall d (2*ρ) :=
    fun _ hx => ⟨ball_subset_ball (by linarith : 2*t ≤ 2*ρ) hx.1,hx.2⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) ht] with h hh
  rw [mem_ball_zero_iff,Real.norm_eq_abs] at hh
  have hstep := he (R := t/4) (by positivity)
  rw [show 4*(t/4) = t by ring] at hstep
  have hest := (hstep ((ball_subset_ball (by linarith : 2*t ≤ 2*ρ)).trans ball_subset_closedBall)
    k hh (hs.trans hp) hw hf hb a ho Q (fun i => (hg i).mono fun _ hx hy => hx (hs hy))
    hq hi hz b).2
  intro V Y W r hr hr' i
  have hy : 0 ≤ Y := integral_nonneg fun _ => sq_nonneg _
  have hv : 0 ≤ V := ENNReal.toReal_nonneg
  have herr := comparison_error (N := (d+1 : ℝ)) (L := L) (Y := Y) (t := t)
    (by positivity) L.coe_nonneg hy hv (by positivity : 0 ≤ D*t^β) hO hF
  rw [← mul_assoc (1 + _) D] at herr
  refine (hest r hr hr' i).trans ?_
  have hn' : 0 ≤ B * Real.sqrt (volume.real (halfBall d (2*t))) := by positivity
  gcongr

end EllipticPdes.Regularity
