/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.Boundary.ComparisonHarmonic
public import EllipticPdes.Regularity.Boundary.MeanIteration
public import EllipticPdes.Regularity.Boundary.TangentialDual
public import EllipticPdes.Regularity.Boundary.WeakVariance

/-! # Comparison on interior and boundary balls -/

@[expose] public section
noncomputable section
open MeasureTheory Metric Filter EllipticPdes.Sobolev EllipticPdes.Campanato.Haar
open scoped RealInnerProductSpace ENNReal Topology
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- Transfer an oscillation estimate through a square-integrable perturbation. -/
theorem ball_oscillation_le {v w : E → ℝ} (hv : MemLp v 2 volume) (hw : MemLp w 2 volume)
    (x : E) (r : ℝ) :
    (∫ y in ball x r, (v y - ballAverage v x r)^2) ≤
      2 * (∫ y in ball x r, (v y - w y)^2) +
      2 * (∫ y in ball x r, (w y - ballAverage w x r)^2) := by
  let μ := volume.restrict (ball x r)
  let c := ballAverage w x r
  have hdiff : MemLp (fun y => v y - w y) 2 μ := (hv.sub hw).restrict _
  have hv' : MemLp (fun y => v y - c) 2 μ := (hv.restrict _).sub (memLp_const c)
  have hw' : MemLp (fun y => w y - c) 2 μ := (hw.restrict _).sub (memLp_const c)
  have he : (∫ y, (v y - c)^2 ∂μ) ≤
      ∫ y, 2 * (v y - w y)^2 + 2 * (w y - c)^2 ∂μ := by
    apply integral_mono hv'.integrable_sq
      ((hdiff.integrable_sq.const_mul 2).add (hw'.integrable_sq.const_mul 2))
    intro y
    change (v y - c)^2 ≤ 2 * (v y - w y)^2 + 2 * (w y - c)^2
    nlinarith [sq_nonneg (v y - w y - (w y - c))]
  rw [integral_add (hdiff.integrable_sq.const_mul 2) (hw'.integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul] at he
  change (∫ y in ball x r, (v y - c)^2) ≤ _ at he
  rw [ball_variance hv] at he
  exact (le_add_of_nonneg_right (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))).trans he

/-- An interior weak gradient admits harmonic replacement whenever its
pairing with test gradients is bounded by their energy norm. -/
theorem interior_gradient_comparison (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : EucL2 (n+1)} (Q : FluxL2 n) (x : EuclideanSpace ℝ (Fin (n + 1))) {R r B : ℝ},
        0 < r → r ≤ R → 0 ≤ B →
        (∀ i, HasWeakDeriv i u (Q i)) →
        (∀ φ, ∀ t : IsTestFn (ball x (4*R)) φ,
          |⟪Q, testGradient t⟫| ≤ B * ‖testGradient t‖) →
        ∀ i, (∫ y in ball x r, (Q i y - ballAverage (Q i) x r)^2) ≤
          2*B^2 + 2*C*(2*B^2 +
            2*(∫ y in ball x (4*R), (Q i y - ballAverage (Q i) x (4*R))^2)) *
            (r/R)^(n+1+2) := by
  obtain ⟨C,hC,harm⟩ := harmonic_local_decay n
  refine ⟨C,hC,?_⟩
  intro u Q x R r B hr hR hB hq hw i
  obtain ⟨P,hcl,hn,hdiv⟩ := flux_comparison _ Q hB hw
  have err (s : ℝ) :
      (∫ y in ball x s, (Q i y - P i y)^2) ≤ B^2 := by
    have hi : Integrable (fun y => (Q i y - P i y)^2) volume :=
      ((Lp.memLp (Q i)).sub (Lp.memLp (P i))).integrable_sq
    refine (setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)).trans ?_
    have he : (∫ y, (Q i y - P i y)^2) = ‖(Q-P) i‖^2 := by
      rw [L2.norm_sq_eq_integral_sq]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (Q i) (P i)] with y hy
      simp only [PiLp.sub_apply, hy, Pi.sub_apply]
    rw [he]
    exact pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le (Q-P) i).trans hn) 2
  have hi := harm hr hR ((Lp.memLp (P i)).restrict _)
    (fun _ t => comparison_harmonic hq hcl hdiv i t)
  have ho := ball_oscillation_le (Lp.memLp (P i)) (Lp.memLp (Q i)) x (4*R)
  have he : (∫ y in ball x (4*R), (P i y - Q i y)^2) ≤ B^2 := by
    simp_rw [show ∀ y, (P i y - Q i y)^2 = (Q i y - P i y)^2 by intro y; ring]
    exact err (4*R)
  refine (ball_oscillation_le (Lp.memLp (Q i)) (Lp.memLp (P i)) x r).trans ?_
  have houter := ho.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 2 by norm_num)) _)
  have hinner := hi.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left houter hC)
      (pow_nonneg (div_nonneg hr.le (hr.le.trans hR)) (n+1+2)))
  calc
    _ ≤ 2*B^2 + 2*(C*(2*B^2 +
          2*(∫ y in ball x (4*R), (Q i y - ballAverage (Q i) x (4*R))^2)) *
          (r/R)^(n+1+2)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (err r) (by norm_num))
          (mul_le_mul_of_nonneg_left hinner (by norm_num))
    _ = _ := by ring

/-- At distance at most one radius from the plane, the upper portion
of an interior-centred ball fits in the doubled boundary-centred ball. -/
theorem near_boundary_oscillation {v : E → ℝ} (hv : MemLp v 2 volume)
    {x z : E} {r c K : ℝ} (hxz : dist x z ≤ r)
    (h : (∫ y in ball z (2*r) ∩ {y : E | 0 < y 0}, (v y - c)^2) ≤ K) :
    (∫ y in ball x r ∩ {y : E | 0 < y 0}, (v y - c)^2) ≤ K := by
  let U := ball z (2*r) ∩ {y : E | 0 < y 0}
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top⟩
  have hc : MemLp (fun y => v y - c) 2 (volume.restrict U) :=
    (hv.restrict _).sub (memLp_const c)
  have hs : ball x r ∩ {y : E | 0 < y 0} ⊆ U := by
    intro y hy
    exact ⟨mem_ball.mpr ((dist_triangle y x z).trans_lt
      (by linarith [mem_ball.mp hy.1])), hy.2⟩
  exact (setIntegral_mono_set hc.integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _) hs.eventuallyLE).trans h

/-- On an interior patch, the quotient of the weak Poisson equation
has a test bound in terms of the forcing after subtracting a constant. -/
theorem interior_poisson_quotient_test {U V : Set E} (Q : FluxL2 d) (k : Fin (d+1))
    (h c : ℝ) (hsub : U ⊆ V) (hshifted : ∀ y ∈ U, y + hshift k h ∈ V)
    {f : E → ℝ} (hf : MemLp (V.indicator (fun y => f y - c)) 2 volume)
    (hw : ∀ φ, IsTestFn V φ →
      (∫ y, ∑ i, Q i y * partialD i φ y) = ∫ y, f y * φ y)
    {φ : E → ℝ} (t : IsTestFn U φ) :
    let H : FluxL2 d := WithLp.toLp 2 fun i => diffQuot k h (Q i)
    |⟪H, testGradient t⟫| ≤ ‖hf.toLp _‖ * ‖testGradient t‖ := by
  intro H
  let G : FluxL2 d := WithLp.toLp 2 fun i => transL2 (hshift k h) (Q i)
  have hg (i) : ∀ᵐ y ∂volume, y ∈ U → G i y = Q i (y + hshift k h) :=
    (coeFn_transLp volume (hshift k h) (Q i)).mono fun _ he _ => he
  have he : H = h⁻¹ • (G - Q) := by
    apply PiLp.ext
    intro i
    exact diffQuot_apply k h (Q i)
  rw [he, real_inner_smul_left, inner_sub_left, flux_pairing G _ hg t,
    flux_pairing Q _ (fun _ => Eventually.of_forall fun _ _ => rfl) t, ← div_eq_inv_mul]
  exact (flux_dual_on k h c hsub hshifted hw hf t).trans
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (testGradient t) k) (norm_nonneg _))

/-- The interior quotient estimate follows directly from the weak
Poisson equation on a patch containing the translated outer ball. -/
theorem interior_poisson_quotient_decay (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : EucL2 (n+1)} (Q : FluxL2 n)
      (x : EuclideanSpace ℝ (Fin (n+1))) (k : Fin (n+1)) (h c : ℝ) {R r : ℝ}
      {V : Set (EuclideanSpace ℝ (Fin (n+1)))} {f : EuclideanSpace ℝ (Fin (n+1)) → ℝ}
      (hf : MemLp (V.indicator (fun y => f y - c)) 2 volume),
      0 < r → r ≤ R → ball x (4*R) ⊆ V →
      (∀ y ∈ ball x (4*R), y + hshift k h ∈ V) →
      (∀ i, HasWeakDeriv i u (Q i)) →
      (∀ φ, IsTestFn V φ →
        (∫ y, ∑ i, Q i y * partialD i φ y) = ∫ y, f y * φ y) →
      ∀ i,
        let z := diffQuot k h (Q i)
        let B := ‖hf.toLp _‖
        (∫ y in ball x r, (z y - ballAverage z x r)^2) ≤
          2*B^2 + 2*C*(2*B^2 +
            2*(∫ y in ball x (4*R), (z y - ballAverage z x (4*R))^2)) *
            (r/R)^(n+1+2) := by
  obtain ⟨C,hC,he⟩ := interior_gradient_comparison n
  refine ⟨C,hC,?_⟩
  intro u Q x k h c R r V f hf hr hR hsub hshifted hq hw i
  let H : FluxL2 n := WithLp.toLp 2 fun j => diffQuot k h (Q j)
  exact he (u := diffQuot k h u) H x hr hR (norm_nonneg _)
    (fun j => weakDeriv_diffQuot (hq j) k h)
    (fun _ t => interior_poisson_quotient_test Q k h c hsub hshifted hf hw t) i

/-- An eventual comparison at each scale suffices for geometric decay.
The comparison may require a different threshold at every step. -/
theorem eventual_ball_decay {ι : Type} {l : Filter ι} (X : ι → ℕ → ℝ)
    {q θ K M : ℝ} (hq : 0 < q) (hθ : 0 ≤ θ) (hM : θ*M + K ≤ q*M)
    (hbase : ∀ᶠ h in l, X h 0 ≤ M)
    (hstep : ∀ n, ∀ᶠ h in l, X h (n+1) ≤ θ * X h n + K * q^n) :
    ∀ n, ∀ᶠ h in l, X h n ≤ M*q^n := by
  intro n
  induction n with
  | zero => simpa using hbase
  | succ n ih =>
    filter_upwards [ih,hstep n] with h hh ht
    calc
      X h (n+1) ≤ θ * (M*q^n) + K*q^n :=
        ht.trans (add_le_add_left (mul_le_mul_of_nonneg_left hh hθ) _)
      _ = (θ*M + K)*q^n := by ring
      _ ≤ (q*M)*q^n := mul_le_mul_of_nonneg_right hM (pow_nonneg hq.le _)
      _ = M*q^(n+1) := by rw [pow_succ]; ring

/-- Absorb the harmonic term at a single radius ratio for the entire
family. The exponent of the forcing is strictly below harmonic decay. -/
theorem choose_interior_ratio {C p m : ℝ} (hp : p < m) :
    ∃ a : ℝ, 0 < a ∧ 4*a ≤ 1 ∧ 4*C*(4*a)^m ≤ a^p/2 := by
  let g := fun a : ℝ => 4*C*4^m*a^(m-p)
  have hc : Continuous g :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hp.le)))
  have h0 : g 0 < 1/2 := by simp [g,Real.zero_rpow (sub_pos.mpr hp).ne']
  have hleft : ∀ᶠ a in 𝓝[>] (0:ℝ), g a < 1/2 :=
    hc.continuousWithinAt.eventually (gt_mem_nhds h0)
  have hpos : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,ha',hg⟩ := (hpos.and
    (((eventually_lt_nhds (show (0:ℝ) < 1/4 by norm_num)).filter_mono nhdsWithin_le_nhds).and
    hleft)).exists
  change 0 < a at ha
  have ht := mul_le_mul_of_nonneg_right hg.le (Real.rpow_nonneg ha.le p)
  unfold g at ht
  rw [mul_assoc (4*C*4^m), ← Real.rpow_add ha, sub_add_cancel] at ht
  refine ⟨a,ha,by linarith,?_⟩
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) ha.le, ← mul_assoc, div_eq_inv_mul]
  convert ht using 1
  ring

/-- Iterate the interior comparison at a fixed ratio. All choices
precede the fields and centres to which the estimate is applied. -/
theorem uniform_interior_decay {ι : Type} (l : Filter ι) {C p m F s E₀ : ℝ}
    (hC : 0 ≤ C) (hp : p < m) (hs : 0 < s) (hE : 0 ≤ E₀) :
    ∃ a M : ℝ, 0 < a ∧ 4*a ≤ 1 ∧ 0 ≤ M ∧
      ∀ X : ι → ℝ → ℝ,
      (∀ᶠ h in l, X h s ≤ E₀) →
      (∀ t : ℝ, 0 < t → t ≤ s → ∀ᶠ h in l,
        X h (a*t) ≤ 2*F*t^p + 4*C*(F*t^p + X h t)*(4*a)^m) →
      ∀ n : ℕ, ∀ᶠ h in l, X h (s*a^n) ≤ M*(a^p)^n := by
  obtain ⟨a,ha,h4,ha'⟩ := choose_interior_ratio (C := C) hp
  let q := a^p
  let θ := 4*C*(4*a)^m
  let K := (2 + θ)*F*s^p
  let M := max E₀ (K/(q/2))
  have hq : 0 < q := Real.rpow_pos_of_pos ha _
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hM : 0 ≤ M := hE.trans (le_max_left _ _)
  have hKM : K ≤ q/2*M := by
    have h := (div_le_iff₀ (half_pos hq)).mp (le_max_right E₀ (K/(q/2)))
    rw [mul_comm (q/2) M]
    exact h
  have hstable : θ*M + K ≤ q*M := by
    have h := mul_le_mul_of_nonneg_right ha' hM
    change θ*M ≤ q/2*M at h
    linarith
  refine ⟨a,M,ha,h4,hM,?_⟩
  intro X hbase hstep
  apply eventual_ball_decay (fun h n => X h (s*a^n)) hq hθ hstable
  · simpa only [pow_zero, mul_one] using
      hbase.mono (fun _ hh => hh.trans (show E₀ ≤ M from le_max_left _ _))
  intro n
  let t := s*a^n
  have ht : 0 < t := by unfold t; positivity
  have hts : t ≤ s := mul_le_of_le_one_right hs.le (pow_le_one₀ ha.le (by linarith))
  filter_upwards [hstep t ht hts] with h hh
  have ht' : s*a^(n+1) = a*t := by unfold t; rw [pow_succ]; ring
  have hpower : t^p = s^p*q^n := by
    unfold t q
    rw [Real.mul_rpow hs.le (by positivity), ← Real.rpow_natCast_mul ha.le,
      mul_comm (n : ℝ), Real.rpow_mul_natCast ha.le]
  rw [ht']
  refine hh.trans_eq ?_
  change _ = θ * X h t + K*q^n
  rw [hpower]
  unfold θ K
  ring

/-- Uniform geometric decay for interior Hessian quotients of a weak
Poisson solution. The forcing hypothesis measures its centred L² norm
on a patch containing the original and translated outer balls. -/
theorem uniform_interior_poisson_quotients (n : ℕ) {β s F E₀ : ℝ}
    (hβ : β < 1) (hs : 0 < s) (hE : 0 ≤ E₀) :
    ∃ a M : ℝ, 0 < a ∧ 4*a ≤ 1 ∧ 0 ≤ M ∧
    ∀ {u : EucL2 (n+1)} (Q : FluxL2 n)
      (x : EuclideanSpace ℝ (Fin (n+1))) (i k : Fin (n+1))
      {f : EuclideanSpace ℝ (Fin (n+1)) → ℝ},
      let p := (n+1 : ℝ) + 2*β
      let X := fun h t => ∫ y in ball x t,
        (diffQuot k h (Q i) y - ballAverage (diffQuot k h (Q i)) x t)^2
      (∀ j, HasWeakDeriv j u (Q j)) →
      (∀ᶠ h in 𝓝 (0:ℝ), X h s ≤ E₀) →
      (∀ t : ℝ, 0 < t → t ≤ s → ∀ᶠ h in 𝓝 (0:ℝ),
        ∃ V c, ∃ hf : MemLp (V.indicator (fun y => f y - c)) 2 volume,
          ball x t ⊆ V ∧ (∀ y ∈ ball x t, y + hshift k h ∈ V) ∧
          (∀ φ, IsTestFn V φ →
             (∫ y, ∑ j, Q j y * partialD j φ y) = ∫ y, f y * φ y) ∧
          ‖hf.toLp _‖^2 ≤ F*t^p) →
      ∀ j : ℕ, ∀ᶠ h in 𝓝 (0:ℝ), X h (s*a^j) ≤ M*(a^p)^j := by
  obtain ⟨C,hC,he⟩ := interior_poisson_quotient_decay n
  let p := (n+1 : ℝ) + 2*β
  let m := (n+1+2 : ℕ)
  have hp : p < (m : ℝ) := by unfold p m; push_cast; linarith
  obtain ⟨a,M,ha,h4,hM,hdec⟩ :=
    uniform_interior_decay (𝓝 (0:ℝ)) (F := F) hC hp hs hE
  refine ⟨a,M,ha,h4,hM,?_⟩
  intro u Q x i k f q X hq hb hlocal
  apply hdec X hb
  intro t ht hts
  filter_upwards [hlocal t ht hts] with h hh
  obtain ⟨V,c,hf,hsub,hshifted,hw,hf'⟩ := hh
  have hR : 4*(t/4) = t := by ring
  have hi := he Q x k h c (R := t/4) (r := a*t) hf (mul_pos ha ht)
    (by nlinarith only [mul_le_mul_of_nonneg_right h4 ht.le])
    (by simpa only [hR] using hsub) (by simpa only [hR] using hshifted) hq hw i
  dsimp only at hi
  rw [hR, show a*t/(t/4) = 4*a by field_simp [ht.ne']] at hi
  change X h (a*t) ≤ 2*‖hf.toLp _‖^2 +
    2*C*(2*‖hf.toLp _‖^2+2*X h t)*(4*a)^m at hi
  rw [Real.rpow_natCast]
  refine hi.trans ?_
  have hh' : ‖hf.toLp _‖^2 ≤ F*t^p := hf'
  calc
    _ ≤ 2*(F*t^p) + 2*C*(2*(F*t^p)+2*X h t)*(4*a)^m := by gcongr
    _ = _ := by ring

/-- Pass the geometric interior estimate to the actual weak derivative
and restrict from the next larger geometric ball at intermediate radii. -/
theorem interior_weak_hessian_rate {x : E} {g : EucL2 (d+1)} {k : Fin (d+1)}
    {s a M p δ L : ℝ} (hs : 0 < s) (ha : 0 < a) (ha1 : a < 1)
    (hM : 0 ≤ M) (hp : 0 ≤ p) (hδ : 0 < δ)
    (hb : ∀ h : ℝ, |h| < δ → (∫ y in ball x s, (diffQuot k h g y)^2) ≤ L^2)
    (he : ∀ j : ℕ, ∀ᶠ h in 𝓝 (0:ℝ),
      let w := diffQuot k h g
      (∫ y in ball x (s*a^j), (w y - ballAverage w x (s*a^j))^2) ≤ M*(a^p)^j) :
    ∃ z : EucL2 (d+1),
      (∀ φ, IsTestFn (ball x s) φ → (∫ y, g y * partialD k φ y) = -∫ y, z y * φ y) ∧
      ∀ r : ℝ, 0 < r → r ≤ s →
        (∫ y in ball x r, (z y - ballAverage z x r)^2) ≤ (M/a^p)*(r/s)^p := by
  obtain ⟨z,_,⟨η,ht,hw⟩,hd⟩ := local_quotient_limit_with_tests measurableSet_ball hδ hb
  refine ⟨z,hd,?_⟩
  intro r hr hrs
  obtain ⟨j,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one (div_pos hr hs)
    ((div_le_one hs).mpr hrs) ha ha1
  have hsub : r ≤ s*a^j := (by simpa only [mul_comm] using (div_le_iff₀ hs).mp hhi)
  let V := ball x (s*a^j)
  have hV : V ⊆ ball x s :=
    ball_subset_ball (mul_le_of_le_one_right hs.le (pow_le_one₀ ha.le ha1.le))
  have hbound : (∫ y in V, (z y - ballAverage z x (s*a^j))^2) ≤ M*(a^p)^j := by
    apply weak_variance_bound ((Lp.memLp z).restrict V)
      (fun m => (Lp.memLp (diffQuot k (η m) g)).restrict V) (hw V hV measurableSet_ball)
    filter_upwards [ht.eventually (he j)] with m hm
    exact ⟨ballAverage (diffQuot k (η m) g) x (s*a^j),hm⟩
  let c := ballAverage z x (s*a^j)
  have hc : MemLp (fun y => z y - c) 2 (volume.restrict V) :=
    ((Lp.memLp z).restrict _).sub (memLp_const c)
  have hmono := setIntegral_mono_set hc.integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _) (ball_subset_ball hsub).eventuallyLE
  change (∫ y in ball x r, (z y - c)^2) ≤ ∫ y in V, (z y - c)^2 at hmono
  rw [ball_variance (Lp.memLp z) x r c] at hmono
  refine ((le_add_of_nonneg_right (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))).trans
    hmono).trans (hbound.trans ?_)
  have hlo' := Real.rpow_le_rpow (pow_nonneg ha.le _) hlo.le hp
  rw [← Real.rpow_natCast_mul ha.le, mul_comm (↑(j+1) : ℝ),
    Real.rpow_mul_natCast ha.le, pow_succ] at hlo'
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos ha p), mul_assoc]
  exact mul_le_mul_of_nonneg_left hlo' hM

/-- A common slope energy gives the same ellipticity constant at each
freezing point, regardless of the tangent plane at the chart origin. -/
theorem shear_frozen_ellipticity (j : Fin (d+1)) {γ : E → ℝ}
    (hγ : Differentiable ℝ γ) (hind : EllipticPdes.Extension.IndepCoord j γ)
    {S : ℝ} {z : E} (hb : (∑ k, (partialD k γ z)^2) ≤ S)
    (ξ : Fin (d+1) → ℝ) :
    (∑ k, (ξ k)^2) ≤ 2*(1+S) *
      (∑ i, ∑ l, shearMatrix j γ z i l * ξ i * ξ l) := by
  rw [shearMatrix_form, show 2*(1+S) = 2+2*S by ring]
  simpa only [pow_two] using
    unshear_coercive j (fun k => partialD k γ z) ξ
      (EllipticPdes.Extension.partialD_eq_zero_of_indepCoord hγ hind z) hb

/-- The orthogonal projection of a near-boundary centre supplies the
comparison constant for the upper portion of its ball. -/
theorem near_boundary_from_plane {v : E → ℝ} (hv : MemLp v 2 volume)
    {x : E} {r K : ℝ} (hx : |x 0| ≤ r)
    (hb : ∀ z : E, z 0 = 0 → dist x z ≤ r →
      ∃ c : ℝ, (∫ y in ball z (2*r) ∩ {y : E | 0 < y 0}, (v y - c)^2) ≤ K) :
    ∃ c : ℝ, (∫ y in ball x r ∩ {y : E | 0 < y 0}, (v y - c)^2) ≤ K := by
  let z := x - hshift (0 : Fin (d+1)) (x 0)
  have hz : z 0 = 0 := by simp [z,hshift,PiLp.sub_apply,PiLp.smul_apply]
  have hd : dist x z ≤ r := by
    rw [dist_eq_norm, show x - z = hshift (0 : Fin (d+1)) (x 0) by unfold z; abel]
    simpa [hshift,norm_smul] using hx
  obtain ⟨c,hc⟩ := hb z hz hd
  exact ⟨c,near_boundary_oscillation hv hd hc⟩

/-- For the weak Poisson equation, an outer quotient energy bound
supplies the initial oscillation and the weak compactness estimate. -/
theorem uniform_interior_weak_hessian (n : ℕ) {β s F L : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (hs : 0 < s) :
    ∃ B : ℝ, ∀ {u : EucL2 (n+1)} (Q : FluxL2 n)
      (x : EuclideanSpace ℝ (Fin (n+1))) (i k : Fin (n+1))
      {f : EuclideanSpace ℝ (Fin (n+1)) → ℝ} {δ : ℝ},
      let p := (n+1 : ℝ) + 2*β
      0 < δ → (∀ j, HasWeakDeriv j u (Q j)) →
      (∀ h : ℝ, |h| < δ → (∫ y in ball x s, (diffQuot k h (Q i) y)^2) ≤ L^2) →
      (∀ t : ℝ, 0 < t → t ≤ s → ∀ᶠ h in 𝓝 (0:ℝ),
        ∃ V c, ∃ hf : MemLp (V.indicator (fun y => f y - c)) 2 volume,
          ball x t ⊆ V ∧ (∀ y ∈ ball x t, y + hshift k h ∈ V) ∧
          (∀ φ, IsTestFn V φ →
             (∫ y, ∑ j, Q j y * partialD j φ y) = ∫ y, f y * φ y) ∧
          ‖hf.toLp _‖^2 ≤ F*t^p) →
      ∃ z : EucL2 (n+1),
        (∀ φ, IsTestFn (ball x s) φ →
          (∫ y, Q i y * partialD k φ y) = -∫ y, z y * φ y) ∧
        ∀ r : ℝ, 0 < r → r ≤ s →
          (∫ y in ball x r, (z y - ballAverage z x r)^2) ≤ B*(r/s)^p := by
  obtain ⟨a,M,ha,h4,hM,H⟩ :=
    uniform_interior_poisson_quotients n (F := F) hβ1 hs (sq_nonneg L)
  refine ⟨M / a^((n+1 : ℝ)+2*β),?_⟩
  intro u Q x i k f δ p hδ hq hb hf
  have he := H Q x i k (f := f) hq ?_ hf
  · exact interior_weak_hessian_rate hs ha (by linarith) hM (by positivity) hδ hb he
  · filter_upwards [ball_mem_nhds (0:ℝ) hδ] with h hh
    have hz := ball_variance (Lp.memLp (diffQuot k h (Q i))) x s 0
    simp only [sub_zero] at hz
    have hL := hb h (by simpa [Real.dist_eq] using hh)
    rw [hz] at hL
    exact (le_add_of_nonneg_right (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))).trans hL

/-- A linear change of coordinates with positive normal scaling
preserves the upper side. The two operator norms control the radii. -/
theorem half_ball_linear_change (T : E ≃L[ℝ] E) {κ : ℝ} (hκ : 0 < κ)
    (hface : ∀ x : E, T x 0 = κ*x 0) {r R : ℝ}
    (hR : 0 < R)
    (hout : ‖T.toContinuousLinearMap‖*r ≤ R)
    (hin : ‖T.symm.toContinuousLinearMap‖*r ≤ R) :
    Set.MapsTo T (halfBall d r) (halfBall d R) ∧
    Set.MapsTo T.symm (halfBall d r) (halfBall d R) := by
  have ballMaps (A : E →L[ℝ] E) (hA : ‖A‖*r ≤ R) :
      Set.MapsTo A (ball 0 r) (ball 0 R) := by
    intro x hx
    have hxr := mem_ball_zero_iff.mp hx
    by_cases h : ‖A‖ = 0
    · have hn : ‖A x‖ ≤ 0 := by simpa [h] using A.le_opNorm x
      exact mem_ball_zero_iff.mpr (hn.trans_lt hR)
    · exact mem_ball_zero_iff.mpr (lt_of_le_of_lt (A.le_opNorm x)
        ((mul_lt_mul_of_pos_left hxr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))).trans_le hA))
  constructor
  · intro x hx
    refine ⟨ballMaps _ hout hx.1,?_⟩
    change 0 < T x 0
    rw [hface]
    exact mul_pos hκ hx.2
  · intro y hy
    refine ⟨ballMaps _ hin hy.1,?_⟩
    have h : y 0 = κ*(T.symm y) 0 := by simpa using hface (T.symm y)
    have hpos : 0 < κ*(T.symm y) 0 := h ▸ hy.2
    change 0 < (T.symm y) 0
    by_contra! hnon
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hκ.le hnon)) hpos

end EllipticPdes.Regularity
