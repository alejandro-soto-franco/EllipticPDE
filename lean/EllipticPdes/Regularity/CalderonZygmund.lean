/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.DifferentiatedEquation
public import EllipticPdes.Sobolev.WeakDerivMulti
public import EllipticPdes.Regularity.Boundary.TangentialDiffQuotientMem
public import EllipticPdes.Regularity.DiffQuotientBound
public import EllipticPdes.Regularity.RestrictedDiffQuotient

/-! # The sharp quadratic Hessian estimate

Two integrations by parts transfer the derivatives between the diagonal
entries. Compact support eliminates the boundary term.
-/

@[expose] public section

open MeasureTheory EllipticPdes.Sobolev
open scoped RealInnerProductSpace

namespace EllipticPdes.Regularity

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {u : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The mixed derivative square integrates to the product of the pure derivatives. -/
theorem mixed_energy (hu : IsTestFn Ω u) (i j : Fin d) :
    ∫ x in Ω, (partialD i (partialD j u) x) ^ 2 =
      ∫ x in Ω, partialD i (partialD i u) x * partialD j (partialD j u) x := by
  have h₁ := setIntegral_mul_partialD ((hu.partialD j).partialD i).1 (hu.partialD j) i
  have h₂ := setIntegral_mul_partialD ((hu.partialD i).partialD i).1 (hu.partialD j) j
  rw [partialD_partialD_swap hu.1 j i,
    partialD_partialD_swap (hu.partialD i).1 j i] at h₁
  simp only [sq]
  rw [partialD_partialD_swap hu.1 j i]
  exact h₁.trans h₂.symm

/-- The global L² Calderón–Zygmund identity on compactly supported smooth functions. -/
theorem hessian_energy_eq_laplacian (hu : IsTestFn Ω u) :
    (∑ i, ∑ j, ∫ x in Ω, (partialD i (partialD j u) x) ^ 2) =
      ∫ x in Ω, (∑ i, partialD i (partialD i u) x) ^ 2 := by
  have hint (i j : Fin d) : IntegrableOn
      (fun x => partialD i (partialD i u) x * partialD j (partialD j u) x) Ω volume :=
    ((hu.partialD i).memLp_partialD i).integrable_mul ((hu.partialD j).memLp_partialD j)
  simp_rw [mixed_energy hu, sq, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ (fun j _ => hint i j)).symm

private theorem quotient_test {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : MemLp φ 2 volume) (k : Fin d) (h : ℝ)
    (hψ : MemLp (fun x => (φ (x + hshift k h) - φ x) / h) 2 volume) :
    diffQuot k h (hφ.toLp _) = hψ.toLp _ := by
  apply Lp.ext
  filter_upwards [coeFn_diffQuot k h (hφ.toLp _), hφ.coeFn_toLp,
    ae_eq_comp_add_right (hshift k h) hφ.coeFn_toLp, hψ.coeFn_toLp] with x hx h1 h2 h3
  rw [hx, h1, h2, h3]

/-- Translation invariance allows a difference quotient in any direction
to commute with a distributional derivative on the whole space. -/
theorem weakDeriv_diffQuot {u g : EucL2 d} {i : Fin d} (hu : HasWeakDeriv i u g)
    (k : Fin d) (h : ℝ) : HasWeakDeriv i (diffQuot k h u) (diffQuot k h g) := by
  intro φ hφ hs
  let ψ := fun x => (φ (x + hshift k (-h)) - φ x) / (-h)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by unfold ψ; fun_prop
  have hsψ : HasCompactSupport ψ := by
    have ht : HasCompactSupport (fun x => φ (x + hshift k (-h))) :=
      hs.comp_homeomorph (Homeomorph.addRight _)
    simp only [ψ, div_eq_mul_inv]
    exact (ht.sub hs).mul_right (f' := fun _ => (-h)⁻¹)
  have hdψ : partialD i ψ = _ :=
    partialD_shiftDiffQuotFn (hφ.differentiable (by simp)) i (hshift k (-h)) (-h)
  have hm := hφ.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hs
  have hdi := (contDiff_partialD hφ i).continuous.memLp_of_hasCompactSupport
    (μ := volume) (p := 2) (IsTestFn.hasCompactSupport_partialD
      (Ω := Set.univ) ⟨hφ, hs, Set.subset_univ _⟩ i)
  have hmψ := hψ.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hsψ
  have hdiψ := (contDiff_partialD hψ i).continuous.memLp_of_hasCompactSupport
    (μ := volume) (p := 2) (IsTestFn.hasCompactSupport_partialD
      (Ω := Set.univ) ⟨hψ, hsψ, Set.subset_univ _⟩ i)
  have hcomm : diffQuot k (-h) (hdi.toLp _) = hdiψ.toLp _ := by
    apply Lp.ext
    filter_upwards [coeFn_diffQuot k (-h) (hdi.toLp _), hdi.coeFn_toLp,
      ae_eq_comp_add_right (hshift k (-h)) hdi.coeFn_toLp, hdiψ.coeFn_toLp] with x hx h1 h2 h3
    rw [hx, h1, h2, h3, hdψ]
  rw [← inner_eq_integral_toLp _ hdi, ← inner_eq_integral_toLp _ hm,
    diffQuot_inner_adjoint, diffQuot_inner_adjoint, hcomm, quotient_test hm k (-h) hmψ,
    inner_eq_integral_toLp, inner_eq_integral_toLp, hu ψ hψ hsψ]

/-- A direction along which the test space is stable gives a full row
of the weak Hessian, including the mixed normal derivative. -/
private theorem directional_estimate {u f : EucL2 d} {g : Fin d → EucL2 d}
    (hg : ∀ i, HasWeakDeriv i u (g i)) (k i : Fin d)
    (P : EucL2 d → Prop) (hu : P u)
    (hs : ∀ v h, P v → P (diffQuot k h v))
    (hw : ∀ (v : EucL2 d) (w : Fin d → EucL2 d), P v → (∀ i, HasWeakDeriv i v (w i)) →
      ∑ i, ⟪g i, w i⟫ = ⟪f, v⟫) :
    ∃ z : EucL2 d, HasWeakDeriv k (g i) z ∧ ‖z‖ ≤ ‖f‖ := by
  apply weakDeriv_of_diffQuot_bounded
  intro h _
  let D := diffQuot k h
  let D' := diffQuot k (-h)
  have he := hw (D' (D u)) (fun j => D' (D (g j))) (hs _ _ (hs _ _ hu)) fun j =>
    weakDeriv_diffQuot (weakDeriv_diffQuot (hg j) k h) k (-h)
  have henergy : ∑ j, ‖D (g j)‖ ^ 2 = -⟪f, D' (D u)⟫ := by
    rw [← he, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← real_inner_self_eq_norm_sq]
    exact diffQuot_inner_adjoint k h _ _
  have hle (j : Fin d) : ‖D (g j)‖ ^ 2 ≤ ‖f‖ * ‖D (g k)‖ := by
    calc
      _ ≤ ∑ l, ‖D (g l)‖ ^ 2 :=
        Finset.single_le_sum (f := fun l => ‖D (g l)‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ j)
      _ = -⟪f, D' (D u)⟫ := henergy
      _ ≤ ‖f‖ * ‖D' (D u)‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (norm_diffQuot_le_of_hasWeakDeriv k _ _ (weakDeriv_diffQuot (hg k) k h) (-h))
        (norm_nonneg f)
  have hk : ‖D (g k)‖ ≤ ‖f‖ := by nlinarith [hle k, norm_nonneg f]
  have hi := (hle i).trans (mul_le_mul_of_nonneg_left hk (norm_nonneg f))
  change ‖D (g i)‖ ≤ ‖f‖
  nlinarith [norm_nonneg f]

/-- Whole space L² estimate for each distributional second derivative.
Testing twice in the same direction controls all entries in that row. -/
theorem poisson_hessian_l2 {u f : EucL2 d} {g : Fin d → EucL2 d}
    (hg : ∀ i, HasWeakDeriv i u (g i))
    (hw : ∀ (v : EucL2 d) (w : Fin d → EucL2 d), (∀ i, HasWeakDeriv i v (w i)) →
      ∑ i, ⟪g i, w i⟫ = ⟪f, v⟫) (k i : Fin d) :
    ∃ z : EucL2 d, HasWeakDeriv k (g i) z ∧ ‖z‖ ≤ ‖f‖ := by
  exact directional_estimate hg k i (fun _ => True) trivial
    (fun _ _ _ => trivial) (fun v w _ => hw v w)

/-- Zero extensions of Dirichlet solutions on the upper half space admit
every tangential second derivative with the whole space constant. -/
theorem halfSpace_tangential_l2 {u f : EucL2 (d + 1)} {g : Fin (d + 1) → EucL2 (d + 1)}
    (hg : ∀ i, HasWeakDeriv i u (g i))
    (hu : ∀ᵐ x ∂volume, x 0 ≤ 0 → u x = 0)
    (hw : ∀ (v : EucL2 (d + 1)) (w : Fin (d + 1) → EucL2 (d + 1)),
      (∀ᵐ x ∂volume, x 0 ≤ 0 → v x = 0) → (∀ i, HasWeakDeriv i v (w i)) →
      ∑ i, ⟪g i, w i⟫ = ⟪f, v⟫) (k : Fin d) (i : Fin (d + 1)) :
    ∃ z : EucL2 (d + 1), HasWeakDeriv k.succ (g i) z ∧ ‖z‖ ≤ ‖f‖ := by
  refine directional_estimate hg k.succ i (fun v => ∀ᵐ x ∂volume, x 0 ≤ 0 → v x = 0)
    hu ?_ hw
  intro v h hv
  have ht := (measurePreserving_add_right volume (hshift k.succ h)).quasiMeasurePreserving.ae hv
  filter_upwards [coeFn_diffQuot k.succ h v, ht, hv] with x hx hshifted hzero
  intro hle
  rw [hx, hzero hle, hshifted (by rwa [add_hshift_succ_apply_zero]), sub_zero, zero_div]

private theorem test_pair (g : EucL2 d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsTestFn Ω φ) (hm : MemLp φ 2 volume) :
    ∫ x in Ω, (restrictL2 (Ω := Ω) g x : ℝ) * φ x = ⟪g, hm.toLp _⟫ := by
  rw [inner_eq_integral_toLp]
  refine (integral_congr_ae (f := fun x => (restrictL2 (Ω := Ω) g x : ℝ) * φ x)
    (g := fun x => g x * φ x) ?_).trans ?_
  · filter_upwards [coeFn_restrictL2 g] with x hx
    rw [hx]
  · apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [show φ x = 0 from image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h)), mul_zero]

/-- The missing normal derivative is recovered from the equation inside
the half space. Its zero extension may have a boundary distribution. -/
theorem halfSpace_normal_l2 {u f : EucL2 (d + 1)} {g : Fin (d + 1) → EucL2 (d + 1)}
    (hg : ∀ i, HasWeakDeriv i u (g i))
    (hu : ∀ᵐ x ∂volume, x 0 ≤ 0 → u x = 0)
    (hw : ∀ (v : EucL2 (d + 1)) (w : Fin (d + 1) → EucL2 (d + 1)),
      (∀ᵐ x ∂volume, x 0 ≤ 0 → v x = 0) → (∀ i, HasWeakDeriv i v (w i)) →
      ∑ i, ⟪g i, w i⟫ = ⟪f, v⟫) :
    let H := {x : EuclideanSpace ℝ (Fin (d + 1)) | 0 < x 0}
    ∃ z : L2D H, HasWeakDerivOn H 0 (restrictL2 (g 0)) z ∧ ‖z‖ ≤ (d + 1 : ℝ) * ‖f‖ := by
  intro H
  choose z hz hnorm using fun j : Fin d => halfSpace_tangential_l2 hg hu hw j j.succ
  refine ⟨restrictL2 (-f - ∑ j, z j), ?_, ?_⟩
  · intro φ hφ hs hsub
    have ht : IsTestFn H φ := ⟨hφ, hs, hsub⟩
    have hm := hφ.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hs
    have hm' (i : Fin (d + 1)) := (contDiff_partialD hφ i).continuous.memLp_of_hasCompactSupport
      (μ := volume) (p := 2) (ht.hasCompactSupport_partialD i)
    have htest (i : Fin (d + 1)) : HasWeakDeriv i (hm.toLp _) ((hm' i).toLp _) := by
      intro ψ hψ hψs
      have hψt : IsTestFn Set.univ ψ := ⟨hψ, hψs, Set.subset_univ _⟩
      have h := setIntegral_mul_partialD hφ hψt i
      rw [Measure.restrict_univ] at h
      refine (integral_congr_ae ?_).trans (h.trans (congrArg Neg.neg (integral_congr_ae ?_)))
      · filter_upwards [hm.coeFn_toLp] with x hx; rw [hx]
      · filter_upwards [(hm' i).coeFn_toLp] with x hx; rw [hx]
    have he := hw (hm.toLp _) (fun i => (hm' i).toLp _) (by
      filter_upwards [hm.coeFn_toLp] with x hx
      intro h
      rw [hx]
      exact image_eq_zero_of_notMem_tsupport fun hmem => h.not_gt (hsub hmem)) htest
    have hdiag (j : Fin d) : ⟪g j.succ, (hm' j.succ).toLp _⟫ = -⟪z j, hm.toLp _⟫ := by
      rw [inner_eq_integral_toLp, inner_eq_integral_toLp]
      exact hz j φ hφ hs
    rw [Fin.sum_univ_succ] at he
    simp only [hdiag, Finset.sum_neg_distrib] at he
    rw [test_pair _ (ht.partialD 0) (hm' 0), test_pair _ ht hm, inner_sub_left,
      inner_neg_left, sum_inner]
    linarith
  · refine (norm_restrictL2_le _).trans ((norm_sub_le _ _).trans ?_)
    rw [norm_neg, add_mul, one_mul, add_comm]
    exact add_le_add_left ((norm_sum_le _ _).trans (by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hnorm j))) _

/-- Distributional mixed derivatives commute when the three derivatives
in the hypotheses are represented by square integrable functions. -/
theorem weak_second_swap {u g h z : EucL2 d} {i j : Fin d}
    (hi : HasWeakDeriv i u g) (hj : HasWeakDeriv j u h) (hz : HasWeakDeriv j g z) :
    HasWeakDeriv i h z := by
  intro φ hφ hs
  have ht : IsTestFn Set.univ φ := ⟨hφ, hs, Set.subset_univ _⟩
  have h₁ := hi _ (ht.partialD j).1 (ht.partialD j).2.1
  have h₂ := hj _ (ht.partialD i).1 (ht.partialD i).2.1
  rw [partialD_partialD_swap hφ j i] at h₁
  rw [← hz φ hφ hs]
  exact neg_injective (h₂.symm.trans h₁)

/-- All second weak derivatives on the upper half space, with a common
dimension dependent bound. Only the function and its first derivatives
are supplied as data on the whole space. -/
theorem halfSpace_hessian_l2 {u f : EucL2 (d + 1)} {g : Fin (d + 1) → EucL2 (d + 1)}
    (hg : ∀ i, HasWeakDeriv i u (g i))
    (hu : ∀ᵐ x ∂volume, x 0 ≤ 0 → u x = 0)
    (hw : ∀ (v : EucL2 (d + 1)) (w : Fin (d + 1) → EucL2 (d + 1)),
      (∀ᵐ x ∂volume, x 0 ≤ 0 → v x = 0) → (∀ i, HasWeakDeriv i v (w i)) →
      ∑ i, ⟪g i, w i⟫ = ⟪f, v⟫) (k i : Fin (d + 1)) :
    let H := {x : EuclideanSpace ℝ (Fin (d + 1)) | 0 < x 0}
    ∃ z : L2D H, HasWeakDerivOn H k (restrictL2 (g i)) z ∧ ‖z‖ ≤ (d + 1 : ℝ) * ‖f‖ := by
  intro H
  have liftRow (a b : Fin (d + 1)) (z : EucL2 (d + 1)) (hz : HasWeakDeriv a (g b) z)
      (hn : ‖z‖ ≤ ‖f‖) :
      ∃ w : L2D H, HasWeakDerivOn H a (restrictL2 (g b)) w ∧ ‖w‖ ≤ (d + 1 : ℝ) * ‖f‖ := by
    refine ⟨restrictL2 z, hasWeakDerivOn_of_hasWeakDeriv a hz,
      (norm_restrictL2_le _).trans (hn.trans ?_)⟩
    exact le_mul_of_one_le_left (norm_nonneg _) (by simp)
  cases k using Fin.cases with
  | zero =>
    cases i using Fin.cases with
    | zero => exact halfSpace_normal_l2 hg hu hw
    | succ j =>
      obtain ⟨z, hz, hn⟩ := halfSpace_tangential_l2 hg hu hw j 0
      exact liftRow _ _ z (weak_second_swap (hg 0) (hg j.succ) hz) hn
  | succ j =>
    obtain ⟨z, hz, hn⟩ := halfSpace_tangential_l2 hg hu hw j i
    exact liftRow _ _ z hz hn

end EllipticPdes.Regularity
