/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.NormedDivForm.Theorems
public import EllipticPdes.NormedDivForm.Graph
public import EllipticPdes.Embedding.H01SobolevHaar
public import EllipticPdes.Existence.DivFormMaximum

/-!
# Weak maximum principle on a normed space

The weak maximum principle of `DivFormMaximum.lean` for a divergence-form operator on a
finite-dimensional real normed space `E` with an additive Haar measure `μ`, proved by transfer
along `toEuclidean`. `weak_maximum_principle` takes a subsolution in the normed `W^{1,2}(Ω)` and a
boundary bound `k`. The theorem `weak_maximum_principle_H01` takes a subsolution in `W₀^{1,2}(Ω)`,
the space on which `Op.formOn` is defined. `transferEquiv_posPart` states that the transfer commutes
with the truncation `(u - k)⁺`. The proofs use that `toEuclidean.symm` is measure-preserving.

## Main declarations

* `EllipticPdes.NormedDivForm.transferEquiv_posPart`
* `EllipticPdes.NormedDivForm.exists_mem_W1p0_posPart_sub_const`
* `EllipticPdes.NormedDivForm.FullEllipticOp.weak_maximum_principle`
* `EllipticPdes.NormedDivForm.FullEllipticOp.weak_maximum_principle_transport`: the form with a
  bounded transport term, in dimension at least two, from the Sobolev inequality for a Haar
  measure.
* `EllipticPdes.NormedDivForm.FullEllipticOp.weak_maximum_principle_H01`
* `EllipticPdes.NormedDivForm.FullEllipticOp.eq_zero_of_weakSolution_H01`
-/

@[expose] public section

open MeasureTheory Module
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace EllipticPdes

namespace NormedDivForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

local notation "𝔽" => EuclideanSpace ℝ (Fin (finrank ℝ E))
local notation "𝓛" => (toEuclidean (E := E))
local notation "𝓛'" => ContinuousLinearEquiv.symm (toEuclidean (E := E))

section Lattice

variable (Ω : Set E)

/-- The function part of `transferEquiv u` is `u ∘ L.symm` almost everywhere. -/
lemma fnL_transferEquiv_symm_ae (u : W1p0 2 μ Ω) :
    ⇑(H1Graph.fnL (transferEquiv μ Ω u : H1Graph (μ.map 𝓛) (𝓛 '' Ω))) =ᵐ[
      (μ.map 𝓛).restrict (𝓛 '' Ω)] ⇑(W1p0.fnL u) ∘ 𝓛' :=
  W1p0.fnL_mapEquiv 𝓛 u

/-- A pointwise relation between the function parts of two elements is true almost everywhere on
`Ω` exactly when their transfers satisfy it almost everywhere on `L '' Ω`. -/
lemma ae_iff_transfer (u v : W1p0 2 μ Ω) (P : ℝ → ℝ → Prop) :
    (∀ᵐ x ∂μ.restrict Ω, P (W1p0.fnL u x) (W1p0.fnL v x)) ↔
      ∀ᵐ y ∂(μ.map 𝓛).restrict (𝓛 '' Ω),
        P (H1Graph.fnL (transferEquiv μ Ω u : H1Graph (μ.map 𝓛) (𝓛 '' Ω)) y)
          (H1Graph.fnL (transferEquiv μ Ω v : H1Graph (μ.map 𝓛) (𝓛 '' Ω)) y) := by
  constructor
  · intro h
    filter_upwards [fnL_transferEquiv_symm_ae Ω u, fnL_transferEquiv_symm_ae Ω v,
      (measurePreserving_symm_restrict_image 𝓛 μ Ω).quasiMeasurePreserving.ae h]
      with y h1 h2 h3
    exact Eq.mp (congrArg₂ P h1.symm h2.symm) h3
  · intro h
    filter_upwards [fnL_transferEquiv_ae Ω u, fnL_transferEquiv_ae Ω v,
      (measurePreserving_restrict_image 𝓛 μ Ω).quasiMeasurePreserving.ae h]
      with x h1 h2 h3
    have e1 : H1Graph.fnL (transferEquiv μ Ω u : H1Graph (μ.map 𝓛) (𝓛 '' Ω)) (𝓛 x) =
      W1p0.fnL u x := h1
    have e2 : H1Graph.fnL (transferEquiv μ Ω v : H1Graph (μ.map 𝓛) (𝓛 '' Ω)) (𝓛 x) =
      W1p0.fnL v x := h2
    exact Eq.mp (congrArg₂ P e1 e2) h3

/-- **Transfer commutes with the truncation.** `v = (u - k)⁺` almost everywhere on `Ω` exactly
when the transfers satisfy the same relation on `L '' Ω`. -/
theorem transferEquiv_posPart (u v : W1p0 2 μ Ω) (k : ℝ) :
    (⇑(W1p0.fnL v) =ᵐ[μ.restrict Ω] fun x => max (W1p0.fnL u x - k) 0) ↔
      ⇑(H1Graph.fnL (transferEquiv μ Ω v : H1Graph (μ.map 𝓛) (𝓛 '' Ω))) =ᵐ[(μ.map 𝓛).restrict
        (𝓛 '' Ω)] fun y => max (H1Graph.fnL
          (transferEquiv μ Ω u : H1Graph (μ.map 𝓛) (𝓛 '' Ω)) y - k) 0 :=
  ae_iff_transfer Ω u v (fun a b => b = max (a - k) 0)

/-- Nonnegativity of the function part transfers. -/
lemma ae_nonneg_iff_transfer (u : W1p0 2 μ Ω) :
    (∀ᵐ x ∂μ.restrict Ω, 0 ≤ W1p0.fnL u x) ↔
      ∀ᵐ y ∂(μ.map 𝓛).restrict (𝓛 '' Ω),
        0 ≤ H1Graph.fnL (transferEquiv μ Ω u : H1Graph (μ.map 𝓛) (𝓛 '' Ω)) y :=
  ae_iff_transfer Ω u u (fun a _ => 0 ≤ a)

omit [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The covector map `ξ ↦ Riesz (ξ ∘ L.symm)` is injective. -/
lemma Internal.riesz_comp_injective {ξ η : StrongDual ℝ E}
    (h : (InnerProductSpace.toDual ℝ 𝔽).symm (ξ.comp (𝓛' : 𝔽 →L[ℝ] E)) =
      (InnerProductSpace.toDual ℝ 𝔽).symm (η.comp (𝓛' : 𝔽 →L[ℝ] E))) : ξ = η :=
  ContinuousLinearMap.ext fun z => by
    simpa using DFunLike.congr_fun ((InnerProductSpace.toDual ℝ 𝔽).symm.injective h) (𝓛 z)

/-- The transfer of `(transferEquiv).symm W` is `W`. -/
lemma Internal.coe_transferEquiv_symm (W : H1Graph.H01 (μ.map 𝓛) (𝓛 '' Ω)) :
    (transferEquiv μ Ω ((transferEquiv μ Ω).symm W) : H1Graph (μ.map 𝓛) (𝓛 '' Ω)) = W := by
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- The gradient of a truncation pulls back from the image. -/
lemma Internal.gradL_posPart_pullback (v w : W1p0 2 μ Ω) {k : ℝ}
    (W : H1Graph (μ.map 𝓛) (𝓛 '' Ω))
    (hWw : (transferEquiv μ Ω w : H1Graph (μ.map 𝓛) (𝓛 '' Ω)) = W)
    (hg : ⇑(H1Graph.gradL W) =ᵐ[(μ.map 𝓛).restrict (𝓛 '' Ω)] fun y =>
      if k < H1Graph.fnL (transferEquiv μ Ω v : H1Graph (μ.map 𝓛) (𝓛 '' Ω)) y then
        H1Graph.gradL (transferEquiv μ Ω v : H1Graph (μ.map 𝓛) (𝓛 '' Ω)) y else 0) :
    ⇑(W1p0.gradL w) =ᵐ[μ.restrict Ω]
      fun x => if k < W1p0.fnL v x then W1p0.gradL v x else 0 := by
  subst hWw
  filter_upwards [gradL_transferEquiv_ae Ω w, gradL_transferEquiv_ae Ω v, fnL_transferEquiv_ae Ω v,
    (measurePreserving_restrict_image 𝓛 μ Ω).quasiMeasurePreserving.ae hg] with x h1 h2 h3 h4
  refine Internal.riesz_comp_injective (h1.symm.trans (h4.trans ?_))
  simp only [Function.comp_apply] at h3
  rw [h3, h2]
  split_ifs <;> simp

/-- **Truncation in `W₀^{1,2}` on a normed space.** For `v ∈ W₀^{1,2}(Ω)` and `k ≥ 0`, the
truncation `(v - k)⁺` equals the function part of an element of `W₀^{1,2}(Ω)` whose gradient is `∇v`
on `{v > k}` and `0` elsewhere. -/
theorem exists_mem_W1p0_posPart_sub_const (hΩ : IsOpen Ω) (v : W1p0 2 μ Ω) {k : ℝ}
    (hk : 0 ≤ k) :
    ∃ w : W1p0 2 μ Ω, ⇑(W1p0.fnL w) =ᵐ[μ.restrict Ω] (fun x => max (W1p0.fnL v x - k) 0) ∧
      ⇑(W1p0.gradL w) =ᵐ[μ.restrict Ω]
        fun x => if k < W1p0.fnL v x then W1p0.gradL v x else 0 := by
  obtain ⟨W, hW, hf, hg⟩ := H1Graph.exists_mem_H01_posPart_sub_const
    (show IsOpen (𝓛 '' Ω) from (toEuclidean (E := E)).toHomeomorph.isOpenMap _ hΩ)
    (transferEquiv μ Ω v).2 hk
  refine ⟨(transferEquiv μ Ω).symm ⟨W, hW⟩, (transferEquiv_posPart Ω v _ k).2 (by
    rw [Internal.coe_transferEquiv_symm Ω ⟨W, hW⟩]; exact hf), ?_⟩
  exact Internal.gradL_posPart_pullback Ω v _ W (Internal.coe_transferEquiv_symm Ω ⟨W, hW⟩) hg

end Lattice

section SubsolutionTransfer

variable (Op : FullEllipticOp μ) (Ω : Set E)

/-- The subsolution inequality transfers. -/
lemma Internal.form_nonpos_of_sub (U : W1p0 2 μ Ω)
    (hsub : ∀ V : W1p0 2 μ Ω, (∀ᵐ x ∂μ.restrict Ω, 0 ≤ W1p0.fnL V x) → Op.formOn Ω U V ≤ 0)
    (V : H1Graph.H01 (μ.map 𝓛) (𝓛 '' Ω))
    (hV : ∀ᵐ y ∂(μ.map 𝓛).restrict (𝓛 '' Ω), 0 ≤ H1Graph.fnL (V : H1Graph (μ.map 𝓛) (𝓛 '' Ω)) y) :
    Op.transfer.form (𝓛 '' Ω) (transferEquiv μ Ω U : H1Graph (μ.map 𝓛) (𝓛 '' Ω))
      (V : H1Graph (μ.map 𝓛) (𝓛 '' Ω)) ≤ 0 := by
  have hnn : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ W1p0.fnL ((transferEquiv μ Ω).symm V) x := by
    have key : ∀ (W : W1p0 2 μ Ω) (V' : H1Graph.H01 (μ.map 𝓛) (𝓛 '' Ω)),
        transferEquiv μ Ω W = V' → (∀ᵐ y ∂(μ.map 𝓛).restrict (𝓛 '' Ω),
          0 ≤ H1Graph.fnL (V' : H1Graph (μ.map 𝓛) (𝓛 '' Ω)) y) →
        ∀ᵐ x ∂μ.restrict Ω, 0 ≤ W1p0.fnL W x := by
      intro W V' hW hV'
      subst hW
      exact (ae_nonneg_iff_transfer Ω W).2 hV'
    exact key _ V (ContinuousLinearEquiv.apply_symm_apply _ _) hV
  have h1 := hsub _ hnn
  have h : transferEquiv μ Ω ((transferEquiv μ Ω).symm V) = V :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  have e : Op.formOn Ω U ((transferEquiv μ Ω).symm V) =
      Op.transfer.formOn (𝓛 '' Ω) (H1Graph.H01 (μ.map 𝓛) (𝓛 '' Ω)) (transferEquiv μ Ω U) V :=
    (FullEllipticOp.formOn_transfer Op Ω U _).trans
      (congrArg (Op.transfer.formOn (𝓛 '' Ω) (H1Graph.H01 (μ.map 𝓛) (𝓛 '' Ω))
        (transferEquiv μ Ω U)) h)
  have e2 : Op.transfer.formOn (𝓛 '' Ω) (H1Graph.H01 (μ.map 𝓛) (𝓛 '' Ω)) (transferEquiv μ Ω U) V =
      Op.transfer.form (𝓛 '' Ω) (transferEquiv μ Ω U : H1Graph (μ.map 𝓛) (𝓛 '' Ω))
        (V : H1Graph (μ.map 𝓛) (𝓛 '' Ω)) := rfl
  exact (e2.symm.trans e.symm).trans_le h1

/-- A transferred element of `H₀¹(L '' Ω)` with nonnegative function part pulls back to an
element of `W₀^{1,2}(Ω)` with nonnegative function part. -/
lemma Internal.ae_nonneg_transferEquiv_symm (V : H1Graph.H01 (μ.map 𝓛) (𝓛 '' Ω))
    (hV : ∀ᵐ y ∂(μ.map 𝓛).restrict (𝓛 '' Ω), 0 ≤ H1Graph.fnL (V : H1Graph (μ.map 𝓛) (𝓛 '' Ω)) y) :
    ∀ᵐ x ∂μ.restrict Ω, 0 ≤ W1p0.fnL ((transferEquiv μ Ω).symm V) x :=
  (ae_nonneg_iff_transfer Ω _).2 (by rwa [ContinuousLinearEquiv.apply_symm_apply])

/-- The subsolution inequality on the graph space transfers. -/
lemma Internal.form_nonpos_of_sub_graph (U : W1pGraph 2 μ Ω)
    (hsub : ∀ V : W1p0 2 μ Ω, (∀ᵐ x ∂μ.restrict Ω, 0 ≤ W1p0.fnL V x) → Op.form Ω U V ≤ 0)
    (V : H1Graph.H01 (μ.map 𝓛) (𝓛 '' Ω))
    (hV : ∀ᵐ y ∂(μ.map 𝓛).restrict (𝓛 '' Ω), 0 ≤ H1Graph.fnL (V : H1Graph (μ.map 𝓛) (𝓛 '' Ω)) y) :
    Op.transfer.form (𝓛 '' Ω) (graphTransfer μ Ω U) (V : H1Graph (μ.map 𝓛) (𝓛 '' Ω)) ≤ 0 :=
  calc Op.transfer.form (𝓛 '' Ω) (graphTransfer μ Ω U) (V : H1Graph (μ.map 𝓛) (𝓛 '' Ω))
      = Op.transfer.form (𝓛 '' Ω) (graphTransfer μ Ω U)
          (transferEquiv μ Ω ((transferEquiv μ Ω).symm V) : H1Graph (μ.map 𝓛) (𝓛 '' Ω)) :=
        congrArg (fun W : H1Graph.H01 (μ.map 𝓛) (𝓛 '' Ω) => Op.transfer.form (𝓛 '' Ω)
          (graphTransfer μ Ω U) (W : H1Graph (μ.map 𝓛) (𝓛 '' Ω)))
          ((transferEquiv μ Ω).apply_symm_apply V).symm
    _ = Op.form Ω U ((transferEquiv μ Ω).symm V) :=
        (FullEllipticOp.form_coe Ω Op U _).symm
    _ ≤ 0 := hsub _ (Internal.ae_nonneg_transferEquiv_symm Ω V hV)

omit [μ.IsAddHaarMeasure] in
/-- A transport-free operator transfers to a transport-free operator. -/
lemma Internal.transfer_b_eq_zero (hb : ∀ x, Op.b x = 0) (y : 𝔽) : Op.transfer.b y = 0 := by
  simp [FullEllipticOp.transfer, hb]

omit [μ.IsAddHaarMeasure] in
/-- A nonnegative zeroth-order coefficient transfers to a nonnegative one. -/
lemma Internal.transfer_c_nonneg (hc : ∀ᵐ x ∂μ, 0 ≤ Op.c x) :
    ∀ᵐ y ∂(μ.map 𝓛), 0 ≤ Op.transfer.c y :=
  measurePreserving_symm_map.quasiMeasurePreserving.ae hc

end SubsolutionTransfer

namespace FullEllipticOp

variable (Op : FullEllipticOp μ) {Ω : Set E}

/-- **Weak maximum principle** (Gilbarg and Trudinger Theorem 8.1, in the transport-free case),
on a finite-dimensional real normed space. Let `Ω` be a bounded open set in a nontrivial space,
`L` a divergence-form operator with no transport term and nonnegative zeroth-order coefficient. Let
`U ∈ W^{1,2}(Ω)` be a weak subsolution. Here weak subsolution means that the bilinear pairing of `U`
against every nonnegative `V ∈ W₀^{1,2}(Ω)` is nonpositive. If `k ≥ 0` and `(u - k)⁺` equals the
function part of some element of `W₀^{1,2}(Ω)`, then `u ≤ k` almost everywhere on `Ω`. -/
theorem weak_maximum_principle [Nontrivial E] (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hb : ∀ x, Op.b x = 0) (hc : ∀ᵐ x ∂μ, 0 ≤ Op.c x) {U : W1pGraph 2 μ Ω}
    (hU : U ∈ W1pGraph.W12 μ Ω)
    (hsub : ∀ V : W1p0 2 μ Ω, (∀ᵐ x ∂μ.restrict Ω, 0 ≤ W1p0.fnL V x) → Op.form Ω U V ≤ 0)
    {k : ℝ} (hk : 0 ≤ k)
    (hbd : ∃ V : W1p0 2 μ Ω, ⇑(W1p0.fnL V) =ᵐ[μ.restrict Ω]
      fun x => max (W1pGraph.fnL U x - k) 0) :
    ∀ᵐ x ∂μ.restrict Ω, W1pGraph.fnL U x ≤ k := by
  obtain ⟨V, hV⟩ := hbd
  have : Nontrivial 𝔽 := (toEuclidean (E := E)).symm.surjective.nontrivial
  exact (ae_iff_graphTransfer Ω U U (fun a _ => a ≤ k)).2
    (Op.transfer.weak_maximum_principle ((toEuclidean (E := E)).toHomeomorph.isOpenMap _ hΩ)
      (isBounded_toEuclidean_image hΩb) (Internal.transfer_b_eq_zero Op hb)
      (Internal.transfer_c_nonneg Op hc) (graphTransfer_mem_W12 Ω hU)
      (Internal.form_nonpos_of_sub_graph Op Ω U hsub) hk
      ⟨transferEquiv μ Ω V, (ae_iff_graphTransfer Ω U V (fun a b => b = max (a - k) 0)).1 hV⟩)

/-- **Weak maximum principle with a transport term** (Gilbarg and Trudinger Theorem 8.1, in
dimension at least two), on a finite-dimensional real normed space. Let `Ω` be a bounded open set,
`L` a divergence-form operator with bounded transport term and nonnegative zeroth-order coefficient.
Let `U ∈ W^{1,2}(Ω)` be a weak subsolution. Here weak subsolution means that the bilinear pairing of
`U` against every nonnegative `V ∈ W₀^{1,2}(Ω)` is nonpositive. If `k ≥ 0` and `(u - k)⁺` equals the
function part of some element of `W₀^{1,2}(Ω)`, then `u ≤ k` almost everywhere on `Ω`. -/
theorem weak_maximum_principle_transport (hn : 2 ≤ finrank ℝ E) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hc : ∀ᵐ x ∂μ, 0 ≤ Op.c x) {U : W1pGraph 2 μ Ω}
    (hU : U ∈ W1pGraph.W12 μ Ω)
    (hsub : ∀ V : W1p0 2 μ Ω, (∀ᵐ x ∂μ.restrict Ω, 0 ≤ W1p0.fnL V x) → Op.form Ω U V ≤ 0)
    {k : ℝ} (hk : 0 ≤ k)
    (hbd : ∃ V : W1p0 2 μ Ω, ⇑(W1p0.fnL V) =ᵐ[μ.restrict Ω]
      fun x => max (W1pGraph.fnL U x - k) 0) :
    ∀ᵐ x ∂μ.restrict Ω, W1pGraph.fnL U x ≤ k := by
  obtain ⟨V, hV⟩ := hbd
  obtain ⟨q, hq, C, hC, hsob⟩ := H1Graph.exists_eLpNorm_le_of_mem_H01_haar (μ.map 𝓛)
    (by simpa using hn) (measurableSet_toEuclidean_image hΩ.measurableSet)
    (isBounded_toEuclidean_image hΩb)
  exact (ae_iff_graphTransfer Ω U U (fun a _ => a ≤ k)).2
    (Op.transfer.weak_maximum_principle_transport_of_sobolev
      ((toEuclidean (E := E)).toHomeomorph.isOpenMap _ hΩ) (isBounded_toEuclidean_image hΩb)
      (Internal.transfer_c_nonneg Op hc) hq hC hsob (graphTransfer_mem_W12 Ω hU)
      (Internal.form_nonpos_of_sub_graph Op Ω U hsub) hk
      ⟨transferEquiv μ Ω V, (ae_iff_graphTransfer Ω U V (fun a b => b = max (a - k) 0)).1 hV⟩)

/-- **Weak maximum principle for a subsolution in `W₀^{1,2}`.** A subsolution of a
transport-free operator with nonnegative zeroth-order coefficient on a bounded open set is
nonpositive almost everywhere. -/
theorem weak_maximum_principle_H01 [Nontrivial E] (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hb : ∀ x, Op.b x = 0) (hc : ∀ᵐ x ∂μ, 0 ≤ Op.c x)
    (U : W1p0 2 μ Ω)
    (hsub : ∀ V : W1p0 2 μ Ω, (∀ᵐ x ∂μ.restrict Ω, 0 ≤ W1p0.fnL V x) →
      Op.formOn Ω U V ≤ 0) :
    ∀ᵐ x ∂μ.restrict Ω, W1p0.fnL U x ≤ 0 := by
  have : Nontrivial 𝔽 := (toEuclidean (E := E)).symm.surjective.nontrivial
  have hΩ' : IsOpen (𝓛 '' Ω) := (toEuclidean (E := E)).toHomeomorph.isOpenMap _ hΩ
  have hb' : ∀ y, Op.transfer.b y = 0 := fun y => by simp [transfer, hb]
  have hc' : ∀ᵐ y ∂(μ.map 𝓛), 0 ≤ Op.transfer.c y := by
    filter_upwards [measurePreserving_symm_map.quasiMeasurePreserving.ae hc] with y hy
    simpa [transfer] using hy
  have key := Op.transfer.weak_maximum_principle_H01 hΩ' (isBounded_toEuclidean_image hΩb) hb' hc'
    (transferEquiv μ Ω U) (Internal.form_nonpos_of_sub Op Ω U hsub)
  exact (ae_iff_transfer Ω U U (fun a _ => a ≤ 0)).2 key

/-- **Uniqueness of the generalised Dirichlet problem** (Gilbarg and Trudinger Corollary 8.2,
transport-free case). A weak solution in `W₀^{1,2}(Ω)` of the homogeneous equation for a
transport-free operator with nonnegative zeroth-order coefficient on a bounded open set is
zero. -/
theorem eq_zero_of_weakSolution_H01 [Nontrivial E] (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hb : ∀ x, Op.b x = 0) (hc : ∀ᵐ x ∂μ, 0 ≤ Op.c x)
    (U : W1p0 2 μ Ω) (hsol : ∀ V : W1p0 2 μ Ω, Op.formOn Ω U V = 0) : U = 0 := by
  have : Nontrivial 𝔽 := (toEuclidean (E := E)).symm.surjective.nontrivial
  have hΩ' : IsOpen (𝓛 '' Ω) := (toEuclidean (E := E)).toHomeomorph.isOpenMap _ hΩ
  have hb' : ∀ y, Op.transfer.b y = 0 := fun y => by simp [transfer, hb]
  have hc' : ∀ᵐ y ∂(μ.map 𝓛), 0 ≤ Op.transfer.c y := by
    filter_upwards [measurePreserving_symm_map.quasiMeasurePreserving.ae hc] with y hy
    simpa [transfer] using hy
  have key := Op.transfer.eq_zero_of_weakSolution_H01 hΩ' (isBounded_toEuclidean_image hΩb) hb' hc'
    (transferEquiv μ Ω U) (fun V => by
      have h : transferEquiv μ Ω ((transferEquiv μ Ω).symm V) = V :=
        ContinuousLinearEquiv.apply_symm_apply _ _
      have e : Op.formOn Ω U ((transferEquiv μ Ω).symm V) =
          Op.transfer.formOn (𝓛 '' Ω) (H1Graph.H01 (μ.map 𝓛) (𝓛 '' Ω)) (transferEquiv μ Ω U) V :=
        (formOn_transfer Op Ω U _).trans
          (congrArg (Op.transfer.formOn (𝓛 '' Ω) (H1Graph.H01 (μ.map 𝓛) (𝓛 '' Ω))
            (transferEquiv μ Ω U)) h)
      exact e.symm.trans (hsol _))
  exact (transferEquiv μ Ω).map_eq_zero_iff.1 key

end FullEllipticOp

end NormedDivForm

end EllipticPdes
