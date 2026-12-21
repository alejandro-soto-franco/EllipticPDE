/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.CalderonZygmund
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Whole-space second derivatives by transposition -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticPdes.Sobolev
open scoped RealInnerProductSpace ENNReal
namespace EllipticPdes.Regularity.WholeSpace

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Smooth compactly supported data for the graph of the Laplacian. -/
def tests (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {u | IsTestFn Set.univ u}
  zero_mem' := IsTestFn.zero
  add_mem' := fun hu hv => IsTestFn.add hu hv
  smul_mem' := fun a _ hu => IsTestFn.const_smul hu a

theorem test (u : tests d) : IsTestFn Set.univ u.val := u.property

/-- Differentiation preserves the test space. -/
def deriv (i : Fin d) : Module.End ℝ (tests d) where
  toFun u := ⟨partialD i u.val, (test u).partialD i⟩
  map_add' u v := Subtype.ext (partialD_add ((test u).1.differentiable (by simp))
    ((test v).1.differentiable (by simp)) i)
  map_smul' a u := Subtype.ext (partialD_const_smul ((test u).1.differentiable (by simp)) a i)

/-- The test Laplacian with positive second derivative signs. -/
def lap (d : ℕ) : Module.End ℝ (tests d) := ∑ i, (deriv i).comp (deriv i)

theorem lap_apply (u : tests d) (x : E) :
    (lap d u).val x = ∑ i, partialD i (partialD i u.val) x := by
  simp [lap, LinearMap.sum_apply, Finset.sum_apply, deriv]

/-- Realise a test in any Lebesgue space. -/
def cls (p : ℝ≥0∞) : tests d →ₗ[ℝ] Lp ℝ p (volume : Measure E) where
  toFun u := ((test u).1.continuous.memLp_of_hasCompactSupport
    (μ := volume) (p := p) (test u).2.1).toLp _
  map_add' _ _ := by simp only [← MemLp.toLp_add]; rfl
  map_smul' _ _ := by simp only [RingHom.id_apply, ← MemLp.toLp_const_smul]; rfl

theorem cls_ae (p : ℝ≥0∞) (u : tests d) : ⇑(cls p u) =ᵐ[volume] u.val :=
  ((test u).1.continuous.memLp_of_hasCompactSupport (μ := volume) (p := p) (test u).2.1).coeFn_toLp

theorem entry_bound (i j : Fin d) (u : tests d) :
    ‖cls 2 (deriv i (deriv j u))‖ ≤ ‖cls 2 (lap d u)‖ := by
  have hn (v : tests d) : ‖cls 2 v‖ ^ 2 = ∫ x, v.val x ^ 2 := by
    rw [norm_sq_eq_integral_sq]
    exact integral_congr_ae ((cls_ae 2 v).mono fun _ h => congrArg (fun a : ℝ => a ^ 2) h)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [hn, hn]
  have he := hessian_energy_eq_laplacian (test u)
  simp only [Measure.restrict_univ] at he
  simp_rw [lap_apply]
  rw [← he]
  exact le_trans (Finset.single_le_sum (f := fun k =>
    ∫ x, (partialD i (partialD k u.val) x)^2)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j))
    (Finset.single_le_sum (f := fun l => ∑ k, ∫ x, (partialD l (partialD k u.val) x)^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i))

/-- A bound on tests defines the operator on the closed range, with no
density assumption on the Laplacians in the ambient Lebesgue space. -/
theorem closed_range_solver {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A B : X →ₗ[ℝ] Y) (C : ℝ) (hb : ∀ x, ‖B x‖ ≤ C * ‖A x‖) :
    ∃ T : (LinearMap.range A).topologicalClosure →L[ℝ] Y,
      (∀ x, T ⟨A x, (LinearMap.range A).le_topologicalClosure
        (LinearMap.mem_range_self A x)⟩ = B x) ∧ ∀ y, ‖T y‖ ≤ C * ‖y‖ := by
  let K := LinearMap.range A
  let e := A.codRestrict K.topologicalClosure fun x =>
    K.le_topologicalClosure (LinearMap.mem_range_self A x)
  have hd : DenseRange e := by
    have hi : DenseRange (Set.inclusion (show (K : Set Y) ⊆ K.topologicalClosure
        from K.le_topologicalClosure)) :=
      (denseRange_inclusion_iff _).2 (by rw [Submodule.topologicalClosure_coe])
    intro y
    apply closure_mono _ (hi y)
    rintro _ ⟨⟨_, x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩
  have h : ∀ x, ‖B x‖ ≤ C * ‖e x‖ := hb
  exact ⟨B.extendOfNorm e, LinearMap.extendOfNorm_eq hd ⟨C, h⟩,
    LinearMap.norm_extendOfNorm_apply_le hd C h⟩

/-- The Hessian entry operator for Δu = f, in distributional form.
Orthogonal projection selects the extension vanishing on the orthogonal
complement of test Laplacians before taking the adjoint. -/
theorem poisson_l2 (i j : Fin d) :
    ∃ S : EucL2 d →L[ℝ] EucL2 d, ‖S‖ ≤ 1 ∧
      ∀ (f : EucL2 d) (u : tests d),
        ⟪S f, cls 2 (lap d u)⟫ = ⟪f, cls 2 (deriv i (deriv j u))⟫ := by
  let A := (cls 2).comp (lap d)
  let B := (cls 2).comp ((deriv i).comp (deriv j))
  let K := (LinearMap.range A).topologicalClosure
  let : CompleteSpace K := (LinearMap.range A).isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨T, ht, hn⟩ := closed_range_solver A B 1 (fun x => by
    rw [one_mul]; exact entry_bound i j x)
  let L := T.comp K.orthogonalProjectionOnto
  refine ⟨ContinuousLinearMap.adjoint L, ?_, ?_⟩
  · rw [ContinuousLinearMap.adjoint.norm_map]
    exact L.opNorm_le_bound zero_le_one fun x =>
      (hn _).trans (mul_le_mul_of_nonneg_left (K.norm_orthogonalProjectionOnto_apply_le x)
        zero_le_one)
  · intro f u
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hv : A u ∈ K := (LinearMap.range A).le_topologicalClosure (LinearMap.mem_range_self A u)
    have he : L (A u) = B u := by
      change T (K.orthogonalProjectionOnto (⟨A u, hv⟩ : K).val) = B u
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      exact ht u
    exact congrArg (fun y => ⟪f, y⟫) he

/-- The test estimate and density suffice to realise the general
Lebesgue-space solver. Both analytic inputs are explicit. -/
theorem poisson_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (i j : Fin d) {C : ℝ}
    (hd : DenseRange ((cls p).comp (lap d)))
    (hb : ∀ u : tests d, ‖cls p (deriv i (deriv j u))‖ ≤ C * ‖cls p (lap d u)‖) :
    ∃ S : Lp ℝ p (volume : Measure E) →L[ℝ] Lp ℝ p (volume : Measure E),
      (∀ u : tests d, S (cls p (lap d u)) = cls p (deriv i (deriv j u))) ∧
      ∀ f, ‖S f‖ ≤ C * ‖f‖ := by
  let B := (cls p).comp ((deriv i).comp (deriv j))
  have h : ∀ u, ‖B u‖ ≤ C * ‖((cls p).comp (lap d)) u‖ := hb
  exact ⟨B.extendOfNorm ((cls p).comp (lap d)), LinearMap.extendOfNorm_eq hd ⟨C, h⟩,
    LinearMap.norm_extendOfNorm_apply_le hd C h⟩

/-- Integral specification with the sign convention −Δu = f. The
operator solves the differentiated equation for one Hessian entry. -/
theorem negative_poisson_l2 (i j : Fin d) :
    ∃ S : EucL2 d →L[ℝ] EucL2 d, ‖S‖ ≤ 1 ∧
      ∀ (f : EucL2 d) (φ : E → ℝ), IsTestFn Set.univ φ →
        -(∫ x, S f x * (∑ k, partialD k (partialD k φ) x)) =
          ∫ x, f x * partialD i (partialD j φ) x := by
  obtain ⟨T, ht, he⟩ := poisson_l2 i j
  refine ⟨-T, by simpa using ht, fun f φ hφ => ?_⟩
  let u : tests d := ⟨φ, hφ⟩
  have h := he f u
  rw [L2.inner_def, L2.inner_def] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [cls_ae 2 (lap d u), Lp.coeFn_neg (T f)] with x hx hy
    simp only [neg_apply, hy, Pi.neg_apply, RCLike.inner_apply,
      conj_trivial, hx, lap_apply, mul_neg, neg_neg, u, mul_comm]
  · refine integral_congr_ae ?_
    filter_upwards [cls_ae 2 (deriv i (deriv j u))] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
    rfl

end EllipticPdes.Regularity.WholeSpace
