/-
Axiom audit of the headline results.

Each declaration the README claims is checked here against the three axioms of
classical Lean: `propext`, `Classical.choice` and `Quot.sound`. `assert_classical_axioms`
fails the build when a listed declaration does not exist or depends on any other axiom,
so a `sorryAx` reaching one of these, or a new axiom entering through a dependency, fails
`lake build` rather than passing unnoticed.

This module is a build target in its own right. It is not imported by
`EllipticPdes`, and nothing imports it.
-/

module

public import EllipticPdes
public meta import Lean.Util.CollectAxioms

open Lean Elab Command

/-- `assert_classical_axioms n₁ n₂ …` fails unless every `nᵢ` is a declaration whose axioms
lie among `propext`, `Classical.choice` and `Quot.sound`. -/
syntax (name := assertClassicalAxioms) "assert_classical_axioms" (ppSpace ident)+ : command

/-- Elaborator for `assert_classical_axioms`. -/
@[command_elab assertClassicalAxioms]
public meta def elabAssertClassicalAxioms : CommandElab := fun stx => do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for id in stx[1].getArgs do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let axs ← liftCoreM <| collectAxioms n
    let bad := axs.filter (fun a => !allowed.contains a)
    unless bad.isEmpty do
      throwErrorAt id m!"{n} depends on axioms outside the classical three: {bad.toList}"


/-! ### Lax-Milgram -/

assert_classical_axioms
  EllipticPdes.lax_milgram

/-! ### Existence and uniqueness -/

assert_classical_axioms
  EllipticPdes.poisson_weak_solution
  EllipticPdes.Sobolev.FullEllipticOp.existence_three_of_bounded
  EllipticPdes.Sobolev.FullEllipticOp.weak_solution_L2_of_nonneg_zeroth_of_bounded

/-! ### Dual space `H⁻¹` -/

assert_classical_axioms
  EllipticPdes.hneg_characterization

/-! ### Gårding inequality -/

assert_classical_axioms
  EllipticPdes.Sobolev.FullEllipticOp.garding
  EllipticPdes.Sobolev.FullEllipticOp.weak_solution

/-! ### Fredholm alternative -/

assert_classical_axioms
  EllipticPdes.Sobolev.FullEllipticOp.fredholm_alternative
  EllipticPdes.Sobolev.FullEllipticOp.finiteDimensional_solSpace
  EllipticPdes.Sobolev.FullEllipticOp.finrank_solSpaceStar_eq_finrank_solSpace
  EllipticPdes.Sobolev.FullEllipticOp.solvable_iff_orthogonal_solSpaceStar
  EllipticPdes.Sobolev.fredholm_alternative_compact
  EllipticPdes.Sobolev.fredholm_dichotomy_compact
  EllipticPdes.Sobolev.FullEllipticOp.fredholm_alternative_of_bounded

/-! ### Resolvent bound and spectrum -/

assert_classical_axioms
  EllipticPdes.Sobolev.FullEllipticOp.resolvent_bound
  EllipticPdes.Sobolev.FullEllipticOp.resolvent_bound_of_bounded
  EllipticPdes.Sobolev.spectrum_compact_operator
  EllipticPdes.Sobolev.solOp_spectral
  EllipticPdes.Sobolev.dirichlet_spectral
  EllipticPdes.Sobolev.dirichlet_spectral_of_bounded
  EllipticPdes.Sobolev.embL2_isCompact
  EllipticPdes.Sobolev.symmetric_fullElliptic_spectral

/-! ### Interior regularity -/

assert_classical_axioms
  EllipticPdes.Regularity.interior_H2_estimate
  EllipticPdes.Regularity.interior_cutoffGrad_mem_H01
  EllipticPdes.Regularity.caccioppoli

/-! ### Higher interior regularity -/

assert_classical_axioms
  EllipticPdes.Regularity.HasWeakDeriv.unique
  EllipticPdes.Regularity.setIntegral_mul_partialD_cut_eq
  EllipticPdes.Regularity.outer_secondWeakDeriv
  EllipticPdes.Regularity.localWeakForm_of_fullBilin
  EllipticPdes.Regularity.differentiated_weakForm_of_weakSolution
  EllipticPdes.Regularity.higher_interior_regularity
  EllipticPdes.Regularity.exists_gradClosed_of_hasIteratedWeakDerivOn

/-! ### Campanato's characterisation of Hölder continuity -/

assert_classical_axioms
  EllipticPdes.Campanato.campanato_holderOnWith
  EllipticPdes.Campanato.campanatoOn_of_holderOnWith

/-! ### Boundary regularity -/

assert_classical_axioms
  EllipticPdes.Regularity.cutoffMulOn_tangDiffQuotG_mem_H01
  EllipticPdes.Regularity.HasWeakDerivOn.of_mul_contDiff_left
  EllipticPdes.Regularity.exists_hasWeakDerivOn_of_mul_diag

/-! ### Classical regularity -/

assert_classical_axioms
  EllipticPdes.Embedding.interior_holder_estimate
  EllipticPdes.Embedding.interior_holder_estimate_two
  EllipticPdes.Embedding.exists_eLpNorm_sobolevConj_le
  EllipticPdes.Embedding.exists_eLpNorm_sobolevConj_le_of_le
  EllipticPdes.Embedding.exists_eLpNorm_six_le
  EllipticPdes.Embedding.exists_eLpNorm_four_le
  EllipticPdes.Embedding.interior_holder_estimate_one
  EllipticPdes.Embedding.memLp_two_mul_of_gradClosed
  EllipticPdes.Embedding.hasFDerivAt_of_continuousOn_hasWeakGradOn
  EllipticPdes.Embedding.contDiffOn_of_gradClosed
  EllipticPdes.Regularity.interior_smooth

/-! ### One smooth representative on all of the interior -/

assert_classical_axioms
  EllipticPdes.Regularity.interior_smooth_global

/-! ### Localising coefficients smooth on an open set -/

assert_classical_axioms
  EllipticPdes.Regularity.exists_localOp
  EllipticPdes.Regularity.datum_hyp
  EllipticPdes.Regularity.localise

/-! ### Weak solutions with no boundary condition -/

assert_classical_axioms
  EllipticPdes.Regularity.cutoffMul_mem_H01_of_mem_W12
  EllipticPdes.Regularity.IsLocalWeakSolution.weakForm
  EllipticPdes.Regularity.isLocalWeakSolution_iff_localWeakSol
  EllipticPdes.Regularity.reduction_weakForm
  EllipticPdes.Regularity.caccioppoli_W12
  EllipticPdes.Regularity.interior_H2_estimate_W12
  EllipticPdes.Regularity.exists_reductionDatum
  EllipticPdes.Regularity.exists_collarFamily_of_weakDerivOn
  EllipticPdes.Regularity.higher_interior_regularity_W12
  EllipticPdes.Regularity.interior_smooth_W12
  EllipticPdes.Regularity.interior_smooth_global_W12
  EllipticPdes.Regularity.isLocalWeakSolution_of_localWeakSol
  EllipticPdes.Regularity.exists_contDiffOn_of_localWeakSol
  EllipticPdes.Regularity.exists_contDiffOn_of_weakSolution_evans
  EllipticPdes.Regularity.interior_H2_regularity_evans
  EllipticPdes.Regularity.higher_interior_regularity_evans
  EllipticPdes.Embedding.memLp_of_gradClosed_fullStep
  EllipticPdes.Embedding.memLp_two_mul_of_gradClosed_fullStep
  EllipticPdes.Embedding.contDiffOn_holder_of_gradClosed
  EllipticPdes.Regularity.exists_gradClosed_of_hasIteratedWeakDerivOn_le
  EllipticPdes.Regularity.exists_contDiffOn_holder_ball_of_hasIteratedWeakDerivOn
  EllipticPdes.Regularity.exists_contDiffOn_holder_ball

/-! ### Base of the Poincaré chain -/

assert_classical_axioms
  EllipticPdes.Poincare.intervalIntegral_mul_sq_le
  EllipticPdes.Poincare.poincare_oneDim
  EllipticPdes.Poincare.poincare_domain
  EllipticPdes.Poincare.poincare_H01
  EllipticPdes.Poincare.poincare_H01_euclBox
  EllipticPdes.Poincare.poincare_H01_of_bounded
  EllipticPdes.Embedding.eLpNorm_le_of_mem_H01
  EllipticPdes.Embedding.eLpNorm_le_of_mem_H01_of_isBounded
  EllipticPdes.Regularity.interior_holder_of_weakSolution
  EllipticPdes.Embedding.eLpNorm_weakSolution_le
  EllipticPdes.Analysis.eLpNorm_le_rpow_mul_rpow
  EllipticPdes.Embedding.rellichEmbL_isCompact
  EllipticPdes.Embedding.rellichEmbL_isCompact_of_le
  EllipticPdes.Embedding.rellichEmbL_isCompact_of_lt
  EllipticPdes.Embedding.exists_holderOnWith_of_gradClosed_even
  EllipticPdes.Embedding.exists_const_eLpNorm_le_of_gradClosed_fullStep
  EllipticPdes.Embedding.exists_const_holderOnWith_of_gradClosed_of_bound
  EllipticPdes.Embedding.not_isCompactOperator_critEmb
  EllipticPdes.Analysis.exists_weakLimit
  EllipticPdes.Embedding.exists_minimiser_of_lt
  EllipticPdes.Sobolev.exists_principal_eigenpair
  EllipticPdes.Sobolev.principalEigenvalue_le_of_weak_eigen
  EllipticPdes.Sobolev.dirichlet_principal_eigenpair
  EllipticPdes.Sobolev.dirichlet_poincare_sharp
  EllipticPdes.Analysis.hasDerivAt_integral_abs_rpow
  EllipticPdes.Analysis.euler_lagrange_of_norm_min
  EllipticPdes.Embedding.exists_weakSolution_semilinear_of_lt
  EllipticPdes.Sobolev.exists_higher_eigenpair
  EllipticPdes.Analysis.exists_bilin_minimiser
  EllipticPdes.Analysis.euler_lagrange_of_bilin_min
  EllipticPdes.Embedding.exists_weakSolution_dirichlet_of_lt
  EllipticPdes.Embedding.exists_weakSolution_dirichlet_of_lt'
  EllipticPdes.Sobolev.dirichlet_principal_eigenpair_of_bounded
  EllipticPdes.Sobolev.exists_eigen_family
  EllipticPdes.Sobolev.dirichlet_eigen_family_of_bounded
  EllipticPdes.Sobolev.dirichlet_principal_eigenpair_ball
  EllipticPdes.Sobolev.dirichlet_eigen_family_ball
  EllipticPdes.Sobolev.weak_eigenvalue_pos
  EllipticPdes.Sobolev.solOp_finiteDimensional_eigenspace
  EllipticPdes.Sobolev.dirichlet_eigenvalue_pos_ball
  EllipticPdes.Embedding.exists_eLpNorm_sobolevConj_le_compactSupport
  EllipticPdes.Embedding.memLp_of_gradClosed_compactSupport
  EllipticPdes.Embedding.memLp_of_gradClosed_compactSupport_ideal
  EllipticPdes.Embedding.memLp_of_gradClosed_general
  EllipticPdes.Embedding.memLp_of_gradClosed_general_ideal
  EllipticPdes.Extension.hasWeakGradOn_comp_reflect
  EllipticPdes.Extension.partialD_comp_reflect
  EllipticPdes.Extension.hasWeakGradOn_comp_translate
  EllipticPdes.Extension.partialD_comp_shear
  EllipticPdes.Extension.hasWeakGradOn_comp_shear
  EllipticPdes.Extension.hasWeakGradOn_chartExt
  EllipticPdes.Extension.eLpNorm_chartExt_le
  EllipticPdes.Extension.eLpNorm_chartExtGrad_le
  EllipticPdes.Extension.hasWeakGradOn_comp_linearIsometry
  EllipticPdes.Extension.hasWeakGradOn_mul_cutoff_inter
  EllipticPdes.Extension.exists_finite_chart_cover
  EllipticPdes.Extension.nonempty_boundaryPartition
  EllipticPdes.Extension.exists_localExtension
  EllipticPdes.Extension.exists_extension
  EllipticPdes.Extension.exists_extension_subset
  EllipticPdes.Analysis.tendsto_eLpNorm_translate_sub
  EllipticPdes.Extension.tendsto_eLpNorm_translate_convolution_sub
  EllipticPdes.Embedding.exists_holderOnWith_of_gradClosed_general
  EllipticPdes.Embedding.morreyExponent_eq_ladder

/-! ### Norm bound of the extension operator -/

assert_classical_axioms
  EllipticPdes.Extension.exists_localExtension_bound
  EllipticPdes.Extension.exists_extension_bound
  EllipticPdes.Extension.exists_extension_subset_bound

/-! ### Extension operator as a linear map -/

assert_classical_axioms
  EllipticPdes.Extension.localExtension_bound
  EllipticPdes.Extension.extension_bound
  EllipticPdes.Extension.extension_subset_bound
  EllipticPdes.Extension.exists_extLinear

/-! ### Solvability and interior smoothness composed -/

assert_classical_axioms
  EllipticPdes.Regularity.exists_weakSolution_interior_smooth

/-! ### Sobolev embedding on a bounded `C¹` domain -/

assert_classical_axioms
  EllipticPdes.Embedding.exists_eLpNorm_sobolevConj_le_domain
  EllipticPdes.Embedding.exists_const_memLp_of_gradClosed_domain
  EllipticPdes.Embedding.exists_const_holderOnWith_of_gradClosed_domain
  EllipticPdes.Embedding.exists_const_memLp_of_gradClosed_domain_ideal
  EllipticPdes.Embedding.exists_const_holderOnWith_domain_ideal
  EllipticPdes.Embedding.exists_const_holderOnWith_domain_free

/-! ### Classical derivatives up to the boundary -/

assert_classical_axioms
  EllipticPdes.Embedding.exists_const_contDiffOn_holderOnWith_of_gradClosed_domain
  EllipticPdes.Embedding.exists_const_contDiffOn_holderOnWith_domain_ideal
  EllipticPdes.Embedding.exists_const_contDiffOn_holderOnWith_domain_free

/-! ### Global approximation and Rellich-Kondrachov on the graph space -/

assert_classical_axioms
  EllipticPdes.Extension.exists_smooth_tendsto_of_hasWeakGradOn
  EllipticPdes.Extension.exists_smooth_tendsto_of_mem_W12
  EllipticPdes.Sobolev.transL2_toLp_sub_le_of_hasWeakGradOn_univ
  EllipticPdes.Regularity.norm_diffQuot_le_of_hasWeakDeriv
  EllipticPdes.Regularity.weakDeriv_of_diffQuot_bounded
  EllipticPdes.Embedding.morrey_ball_contDiff
  EllipticPdes.Embedding.morrey_ball
  EllipticPdes.Sobolev.embW12_isCompact

/-! ### Poincaré inequality with the mean subtracted -/

assert_classical_axioms
  EllipticPdes.Embedding.ae_const_of_hasWeakGradOn_zero
  EllipticPdes.Sobolev.poincare_wirtinger

/-! ### Pointwise equation of a smooth representative -/

assert_classical_axioms
  EllipticPdes.Regularity.hasWeakGradOn_of_contDiffOn
  EllipticPdes.Regularity.weakSolution_ae_eq_of_contDiffOn
  EllipticPdes.Regularity.exists_weakSolution_interior_classical

/-! ### Unit ball as an instance of a bounded domain with `C¹` boundary -/

assert_classical_axioms
  EllipticPdes.Extension.hasC1Boundary_ball
  EllipticPdes.Sobolev.embW12_isCompact_ball
  EllipticPdes.Sobolev.poincare_wirtinger_ball

/-! ### Extension operator between the graph spaces -/

assert_classical_axioms
  EllipticPdes.Extension.mem_W12_of_hasWeakGradOn
  EllipticPdes.Extension.exists_extW12

/-! ### Poincaré's inequality on a ball -/

assert_classical_axioms
  EllipticPdes.Sobolev.hasWeakGradOn_comp_affineBall
  EllipticPdes.Sobolev.poincare_ball

/-! ### Chain rule and the weak maximum principle -/

assert_classical_axioms
  EllipticPdes.HasWeakFDerivOn.comp_contDiff
  EllipticPdes.Embedding.hasWeakGradOn_comp

/-! ### Fundamental lemma of the calculus of variations -/

assert_classical_axioms
  EllipticPdes.ae_eq_of_forall_integral_smul_eq

/-! ### Elementary properties of weak derivatives -/

assert_classical_axioms
  EllipticPdes.Embedding.hasWeakGradOn_unique_ae_of_locallyIntegrableOn
  EllipticPdes.Embedding.HasWeakGradOn.add_of_locallyIntegrableOn
  EllipticPdes.Embedding.HasWeakGradOn.neg
  EllipticPdes.Embedding.HasWeakGradOn.const_mul
  EllipticPdes.Embedding.HasWeakGradOn.mono
  EllipticPdes.Sobolev.instCompleteSpaceW12
  EllipticPdes.Sobolev.instCompleteSpaceH01
  EllipticPdes.Embedding.partialD_convolution_eq_of_hasWeakGradOn
  EllipticPdes.Embedding.tendsto_eLpNorm_convolution_sub
  EllipticPdes.Embedding.hasWeakGradOn_posPart
  EllipticPdes.Embedding.ae_eq_zero_of_eq_const_of_hasWeakGradOn
  EllipticPdes.Sobolev.weak_maximum_principle

/-! ### Truncation in `H₀¹` -/

assert_classical_axioms
  EllipticPdes.Sobolev.mem_H01_of_hasCompactSupport
  EllipticPdes.Sobolev.exists_mem_H01_posPart_sub_const
  EllipticPdes.Sobolev.weak_maximum_principle_H01
  EllipticPdes.Sobolev.eq_zero_of_weakSolution_H01

/-! ### Weak maximum principle with a transport term -/

assert_classical_axioms
  EllipticPdes.Sobolev.exists_truncation_mem_H01
  EllipticPdes.Sobolev.weak_maximum_principle_transport
  EllipticPdes.Embedding.hasWeakGradOn_negPart
  EllipticPdes.Embedding.hasWeakGradOn_abs

/-! ### Classical weak maximum principle -/

assert_classical_axioms
  EllipticPdes.Classical.sum_mul_nonpos_of_posSemidef
  EllipticPdes.Classical.sndFDeriv_nonpos_of_isLocalMax
  EllipticPdes.Classical.weak_maximum_principle
  EllipticPdes.Classical.weak_minimum_principle
  EllipticPdes.Classical.weak_maximum_principle_of_nonneg
  EllipticPdes.Classical.weak_minimum_principle_of_nonneg

/-! ### Hopf's lemma and the strong maximum principle -/

assert_classical_axioms
  EllipticPdes.Classical.hopf_lemma_ball
  EllipticPdes.Classical.hopf_lemma
  EllipticPdes.Classical.strong_maximum_principle
  EllipticPdes.Classical.strong_maximum_principle_of_nonneg

/-! ### Corollaries of the strong maximum principle -/

assert_classical_axioms
  EllipticPdes.Classical.dirichlet_unique
  EllipticPdes.Classical.hopf_lemma_of_zero
  EllipticPdes.Classical.strong_maximum_principle_of_zero
  EllipticPdes.Classical.avoidance_principle
  EllipticPdes.Classical.eq_of_eq_of_fderiv_eq
  EllipticPdes.Classical.neumann_unique
  EllipticPdes.Classical.neumann_unique_of_exists_pos

/-! ### A priori bound from the maximum principle -/

assert_classical_axioms
  EllipticPdes.Classical.apriori_bound_sub
  EllipticPdes.Classical.apriori_bound_abs

/-! ### Subharmonic and harmonic functions -/

assert_classical_axioms
  EllipticPdes.Classical.weak_maximum_principle_subharmonic
  EllipticPdes.Classical.strong_maximum_principle_subharmonic
  EllipticPdes.Classical.strong_minimum_principle_superharmonic
  EllipticPdes.Classical.harmonic_const_of_max
  EllipticPdes.Classical.harmonic_const_of_min
  EllipticPdes.Classical.dirichlet_unique_harmonic
  EllipticPdes.Classical.not_isLocalMax_of_nondivOp_neg
  EllipticPdes.Classical.comparison_principle
  EllipticPdes.Classical.abs_le_of_nondivOp_eq_zero
  EllipticPdes.Embedding.eLpNorm_le_of_mem_H01_two

/-! ### General theory over a finite-dimensional inner product space -/

assert_classical_axioms
  IsCoercive.existsUnique_apply_eq
  EllipticPdes.HasWeakFDerivOn.hasFDerivAt
  EllipticPdes.Poincare.integral_sq_le_of_tsupport_subset_slab
  EllipticPdes.H1Graph.poincare_H01_of_bounded
  EllipticPdes.H1Graph.embL2_isCompact
  EllipticPdes.DivForm.FullEllipticOp.garding
  EllipticPdes.DivForm.FullEllipticOp.weak_solution
  EllipticPdes.DivForm.FullEllipticOp.weak_solution_of_nonneg_zeroth_of_bounded
  EllipticPdes.DivForm.FullEllipticOp.fredholm_alternative_of_bounded
  EllipticPdes.DivForm.FullEllipticOp.fredholm_unique_imp_exists_of_bounded
  EllipticPdes.DivForm.FullEllipticOp.solvable_iff_orthogonal_transpose_of_bounded
  EllipticPdes.DivForm.FullEllipticOp.notMem_sigmaSet_iff_solvable_of_bounded
  EllipticPdes.DivForm.FullEllipticOp.existence_three_of_bounded
  EllipticPdes.DivForm.FullEllipticOp.resolvent_bound_of_bounded
  EllipticPdes.DivForm.FullEllipticOp.symmetric_spectral_of_bounded
  EllipticPdes.DivForm.FullEllipticOp.interior_smooth
  EllipticPdes.DivForm.FullEllipticOp.exists_weakSolution_interior_smooth
  EllipticPdes.H1Graph.embL2_isCompact_haar
  EllipticPdes.DivForm.FullEllipticOp.fredholm_alternative_of_bounded_haar
  EllipticPdes.DivForm.FullEllipticOp.fredholm_unique_imp_exists_of_bounded_haar
  EllipticPdes.DivForm.FullEllipticOp.solvable_iff_orthogonal_transpose_of_bounded_haar
  EllipticPdes.DivForm.FullEllipticOp.notMem_sigmaSet_iff_solvable_of_bounded_haar
  EllipticPdes.DivForm.FullEllipticOp.existence_three_of_bounded_haar
  EllipticPdes.DivForm.FullEllipticOp.resolvent_bound_of_bounded_haar
  EllipticPdes.DivForm.FullEllipticOp.symmetric_spectral_of_bounded_haar
  EllipticPdes.H1Graph.mem_H01_of_hasCompactSupport
  EllipticPdes.H1Graph.exists_mem_H01_posPart_sub_const
  EllipticPdes.H1Graph.exists_truncation_mem_H01
  EllipticPdes.H1Graph.exists_eLpNorm_le_of_mem_H01
  EllipticPdes.DivForm.FullEllipticOp.weak_maximum_principle
  EllipticPdes.DivForm.FullEllipticOp.weak_maximum_principle_H01
  EllipticPdes.DivForm.FullEllipticOp.eq_zero_of_weakSolution_H01
  EllipticPdes.DivForm.FullEllipticOp.weak_maximum_principle_transport
  EllipticPdes.Classical.hopf_lemma
  EllipticPdes.Classical.nondivOperator.weak_maximum_principle
  EllipticPdes.Classical.nondivOperator.comparison_principle
  EllipticPdes.Campanato.Haar.campanato_holderOnWith
  EllipticPdes.H1Graph.hneg_characterization

/-! ### Multi-index weak derivatives -/

assert_classical_axioms
  EllipticPdes.Sobolev.HasWeakDeriv.ae_eq
  EllipticPdes.Sobolev.HasWeakDeriv.add
  EllipticPdes.Sobolev.HasWeakDeriv.smul
  EllipticPdes.Sobolev.HasWeakDeriv.sub
  EllipticPdes.Sobolev.hasWeakDeriv_of_contDiff
  EllipticPdes.Sobolev.hasWeakDeriv_single_iff
  EllipticPdes.Sobolev.hasWeakGradOn_iff_forall_hasWeakDeriv
  EllipticPdes.Regularity.HasIteratedWeakDerivOn.hasWeakDerivList

/-! ### Sobolev space `W^{k,p}(U)` -/

assert_classical_axioms
  EllipticPdes.Sobolev.Wkp.completeSpace
  EllipticPdes.Sobolev.mem_Wkp_iff
  EllipticPdes.Sobolev.norm_Wkp_eq
  EllipticPdes.Sobolev.norm_Wkp_top_le
  EllipticPdes.Sobolev.sum_le_card_mul_norm_Wkp_top
  EllipticPdes.Sobolev.Wkp_zero_eq_top

/-! ### Sobolev spaces `H^k(U)` and `W_0^{k,p}(U)` -/

assert_classical_axioms
  EllipticPdes.Sobolev.inner_Hk_eq
  EllipticPdes.Sobolev.testGraph_mem_W0kp
  EllipticPdes.Sobolev.W0kp_le_Wkp

/-! ### Graph-space bridges for `W^{1,2}(U)` and `W_0^{1,2}(U)` -/

assert_classical_axioms
  EllipticPdes.Sobolev.norm_toH1amb
  EllipticPdes.Sobolev.mem_Wkp_one_two_iff
  EllipticPdes.Sobolev.mem_W0kp_one_two_iff
  EllipticPdes.Sobolev.mem_Wkp_one_two_iff_W12
  EllipticPdes.Sobolev.norm_h1Equiv_symm_toH1amb
  EllipticPdes.Sobolev.hasWeakFDerivOn_iff_forall_hasWeakDeriv
  EllipticPdes.Sobolev.hasWeakDeriv_single_iff_hasWeakDerivOn

/-! ### Bounded operators and duals -/

assert_classical_axioms
  EllipticPdes.Analysis.isBoundedLinear_iff_continuous
  EllipticPdes.Analysis.IsBoundedLinear.sSup_eq_opNorm
  EllipticPdes.Analysis.exists_dual_iff
  EllipticPdes.Analysis.riesz_representation
  EllipticPdes.Analysis.isReflexive_iff
  EllipticPdes.Analysis.isReflexive_of_hilbert

/-! ### Weak convergence and compact embedding -/

assert_classical_axioms
  EllipticPdes.Analysis.weakConverges_of_tendsto
  EllipticPdes.Analysis.WeakConverges.bddAbove_norm
  EllipticPdes.Analysis.weakConverges_iff_inner
  EllipticPdes.Analysis.compactlyEmbedded_iff
  EllipticPdes.Sobolev.embL2_injective
  EllipticPdes.Sobolev.compactlyEmbedded_embL2

/-! ### Function spaces and Hölder's inequality -/

assert_classical_axioms
  EllipticPdes.Analysis.CkBar.exists_extension
  EllipticPdes.Analysis.memLpLoc_one_iff
  EllipticPdes.Analysis.integral_abs_mul_le

/-! ### Hölder spaces -/

assert_classical_axioms
  EllipticPdes.Analysis.holderOnWith_iff_holderSeminorm_le
  EllipticPdes.Analysis.holderNorm_zero
  EllipticPdes.Analysis.mem_holderSpace_zero_iff

/-! ### Arzelà–Ascoli -/

assert_classical_axioms
  EllipticPdes.Analysis.arzela_ascoli

/-! ### Classification of partial differential equations -/

assert_classical_axioms
  EllipticPdes.Analysis.isSolution_iff_of_isLinear
  EllipticPdes.Analysis.IsLinear.isSemilinear
  EllipticPdes.Analysis.IsSemilinear.isQuasilinear
  EllipticPdes.Analysis.isFullyNonlinear_sq

/-! ### C^k boundary and the Sobolev conjugate -/

assert_classical_axioms
  EllipticPdes.Extension.hasCkBoundary_one_iff
  EllipticPdes.Extension.HasCkBoundary.mono
  EllipticPdes.Extension.hasCkBoundary_aboveGraph
  EllipticPdes.Embedding.inv_sobolevConj
  EllipticPdes.Embedding.lt_sobolevConj

/-! ### Dual of L^p -/

assert_classical_axioms
  EllipticPdes.Analysis.lpDualMap_apply
  EllipticPdes.Analysis.lpDualMap_injective
  EllipticPdes.Analysis.norm_le_norm_lpDualMap
  EllipticPdes.Analysis.lpDualMap_surjective_of_finite
  EllipticPdes.Analysis.lpDualMap_surjective
  EllipticPdes.Analysis.exists_lpDual_eq

/-! ### Weak compactness in reflexive spaces -/

assert_classical_axioms
  EllipticPdes.isClosed_toWeakSpace_of_convex
  EllipticPdes.isCompact_toWeakSpace_closedBall
  EllipticPdes.isCompact_toWeakSpace_of_bounded_convex_closed
  EllipticPdes.exists_isMinOn_of_convex_of_bounded
  EllipticPdes.exists_isMinOn_of_convex

/-! ### Potential operators -/

assert_classical_axioms
  EllipticPdes.isMonotoneOp_of_convex_gateaux
  EllipticPdes.variationalInequality_of_isMinOn
  EllipticPdes.exists_eq_of_potential
  EllipticPdes.existsUnique_eq_of_potential
  EllipticPdes.laxMilgram_symm_of_potential

/-! ### The KKM lemma -/

assert_classical_axioms
  EllipticPdes.Brouwer.brouwer_fixed_point
  EllipticPdes.kkm_stdSimplex
  EllipticPdes.kkm

/-! ### The Debrunner–Flor inequality on a polytope -/

assert_classical_axioms
  EllipticPdes.IsMonotoneOp.exists_le_pairing_sum_smul
  EllipticPdes.exists_minty_convexHull_finset

/-! ### The weak variational inequality (Ferreira–Gomes–Üçer, Theorem 2.16) -/

assert_classical_axioms
  EllipticPdes.IsCoerciveOp.of_isBounded
  EllipticPdes.exists_weakVI_closure
  EllipticPdes.exists_weakVI
  EllipticPdes.exists_weakVI_of_isBounded
  EllipticPdes.weakVI_Ioc_counterexample

/-! ### Minty's lemma and the Lions–Stampacchia theorem -/

assert_classical_axioms
  EllipticPdes.IsHemicontinuousOp.strongVI_of_weakVI
  EllipticPdes.IsMonotoneOp.weakVI_of_strongVI
  EllipticPdes.exists_strongVI
  EllipticPdes.existsUnique_strongVI

/-! ### The Browder–Minty theorem and Lax–Milgram without symmetry -/

assert_classical_axioms
  EllipticPdes.surjective_of_monotone
  EllipticPdes.bijective_of_strictlyMonotone
  EllipticPdes.laxMilgram_of_reflexive

/-! ### Reflexivity of `L^p` and of closed subspaces -/

assert_classical_axioms
  EllipticPdes.Analysis.isReflexive_Lp
  EllipticPdes.Analysis.IsReflexive.submodule
  EllipticPdes.Analysis.IsReflexive.continuousLinearEquiv
  EllipticPdes.Analysis.IsReflexive.prod
  EllipticPdes.Analysis.isReflexive_Lp_finiteDimensional

/-! ### The `W^{1,p}` graph space -/

assert_classical_axioms
  EllipticPdes.isClosed_W1p0
  EllipticPdes.isReflexive_W1p0

/-! ### The screened `p`-Laplacian -/

assert_classical_axioms
  EllipticPdes.pEnergy_convex
  EllipticPdes.pEnergy_continuous
  EllipticPdes.pEnergy_gateaux
  EllipticPdes.exists_weakSolution_pLaplacian
  EllipticPdes.existsUnique_weakSolution_pLaplacian

/-! ### The `p`-Laplacian with a skew principal part -/

assert_classical_axioms
  EllipticPdes.continuous_apply_add_smul_of_convex_gateaux
  EllipticPdes.existsUnique_weakSolution_skewPLaplacian

/-! ### The weak theory on a normed space -/

assert_classical_axioms
  EllipticPdes.W1p0.mapEquiv
  EllipticPdes.W1p0.toH01
  EllipticPdes.NormedDivForm.FullEllipticOp.formOn_eq_integral
  EllipticPdes.NormedDivForm.FullEllipticOp.formOn_transfer
  EllipticPdes.NormedDivForm.FullEllipticOp.transfer_adjoint
  EllipticPdes.NormedDivForm.FullEllipticOp.weak_solution_of_nonneg_zeroth_of_bounded
  EllipticPdes.NormedDivForm.FullEllipticOp.garding
  EllipticPdes.NormedDivForm.FullEllipticOp.fredholm_alternative_of_bounded_haar
  EllipticPdes.NormedDivForm.FullEllipticOp.fredholm_unique_imp_exists_of_bounded_haar
  EllipticPdes.NormedDivForm.FullEllipticOp.solvable_iff_orthogonal_transpose_of_bounded_haar
  EllipticPdes.NormedDivForm.FullEllipticOp.notMem_sigmaSet_iff_solvable_of_bounded_haar
  EllipticPdes.NormedDivForm.FullEllipticOp.existence_three_of_bounded_haar
  EllipticPdes.NormedDivForm.FullEllipticOp.resolvent_bound_of_bounded_haar
  EllipticPdes.NormedDivForm.FullEllipticOp.symmetric_spectral_of_bounded_haar

/-! ### The weak maximum principle on a normed space -/

assert_classical_axioms
  EllipticPdes.NormedDivForm.exists_mem_W1p0_posPart_sub_const
  EllipticPdes.NormedDivForm.FullEllipticOp.weak_maximum_principle
  EllipticPdes.NormedDivForm.FullEllipticOp.weak_maximum_principle_transport
  EllipticPdes.NormedDivForm.FullEllipticOp.weak_maximum_principle_H01
  EllipticPdes.NormedDivForm.FullEllipticOp.eq_zero_of_weakSolution_H01

/-! ### `W^{1,2}(Ω)` and the form on the graph space of a normed space -/

assert_classical_axioms
  EllipticPdes.W1pGraph.mem_W12_iff
  EllipticPdes.W1pGraph.isClosed_W12
  EllipticPdes.W1pGraph.W1p0_le_W12
  EllipticPdes.W1pGraph.mapEquiv
  EllipticPdes.W1pGraph.mapL_mem_W12
  EllipticPdes.W1pGraph.toH1Graph_mem_W12_iff
  EllipticPdes.NormedDivForm.graphTransfer_mem_W12
  EllipticPdes.NormedDivForm.FullEllipticOp.form_eq_integral

/-! ### Classical maximum principles on a normed space -/

assert_classical_axioms
  EllipticPdes.NormedClassical.traceHessian_transfer
  EllipticPdes.NormedClassical.nondivOperator_transfer
  EllipticPdes.NormedClassical.isUniformlyElliptic_canonicalCoeff
  EllipticPdes.NormedClassical.nondivOperator.weak_maximum_principle
  EllipticPdes.NormedClassical.nondivOperator.weak_minimum_principle
  EllipticPdes.NormedClassical.nondivOperator.weak_maximum_principle_of_nonneg
  EllipticPdes.NormedClassical.nondivOperator.weak_minimum_principle_of_nonneg
  EllipticPdes.NormedClassical.nondivOperator.comparison_principle
  EllipticPdes.NormedClassical.nondivOperator.dirichlet_unique
  EllipticPdes.NormedClassical.nondivOperator.abs_le_of_eq_zero
  EllipticPdes.NormedClassical.nondivOperator.not_isLocalMax_of_neg
  EllipticPdes.NormedClassical.nondivOperator.strong_maximum_principle
  EllipticPdes.NormedClassical.nondivOperator.strong_maximum_principle_of_nonneg

/-! ### Interior smoothness for a Haar measure and on a normed space -/

assert_classical_axioms
  EllipticPdes.Regularity.IsSmoothBdd.comp_clm
  EllipticPdes.DivForm.FullEllipticOp.form_ofSmul
  EllipticPdes.DivForm.FullEllipticOp.weak_ofSmul
  EllipticPdes.DivForm.FullEllipticOp.interior_smooth_haar
  EllipticPdes.NormedDivForm.FullEllipticOp.interior_smooth
  EllipticPdes.NormedDivForm.FullEllipticOp.exists_weakSolution_interior_smooth

/-! ### Embedding theorems on a normed space -/

assert_classical_axioms
  EllipticPdes.NormedDivForm.isCompactOperator_fnL
  EllipticPdes.NormedDivForm.poincare_W1p0_of_bounded
  EllipticPdes.H1Graph.exists_eLpNorm_le_of_mem_H01_haar
  EllipticPdes.NormedDivForm.exists_eLpNorm_le_of_mem_W1p0

/-! ### Invariance of a `C¹` boundary under linear equivalences -/

assert_classical_axioms
  EllipticPdes.Extension.exists_aboveGraph_of_fderiv_pos
  EllipticPdes.Extension.C1Chart.graph_motion_eq_of_mem_frontier
  EllipticPdes.Extension.HasC1Boundary.image_linearEquiv
  EllipticPdes.Extension.hasC1BoundaryNormed_iff
  EllipticPdes.Extension.HasC1BoundaryNormed.image_linearEquiv
  EllipticPdes.Extension.hasC1BoundaryNormed_halfSpace

/-! ### Rellich on `W^{1,2}(Ω)` for a Haar measure and on a normed space -/

assert_classical_axioms
  EllipticPdes.H1Graph.smulMeasureL_mem_W12_iff
  EllipticPdes.H1Graph.embW12G_isCompact
  EllipticPdes.H1Graph.embW12G_isCompact_haar
  EllipticPdes.NormedDivForm.isCompactOperator_fnL_W12

/-! ### Extension operator for a Haar measure and on a normed space -/

assert_classical_axioms
  EllipticPdes.W1pGraph.mapOfMP_mem_W12
  EllipticPdes.W1pGraph.mapEquiv_symm_mem_W12
  EllipticPdes.NormedDivForm.graphTransfer_symm_mem_W12
  EllipticPdes.H1Graph.opNorm_embL2_le_one
  EllipticPdes.H1Graph.exists_extW12G
  EllipticPdes.H1Graph.exists_extW12G_haar
  EllipticPdes.NormedDivForm.exists_extW12

/-! ### Poincaré's inequality with the mean subtracted for a Haar measure and on a normed space -/

assert_classical_axioms
  EllipticPdes.norm_sub_proj_le
  EllipticPdes.L2Mean.mean_eq
  EllipticPdes.L2Mean.norm_sub_mean_le
  EllipticPdes.H1Graph.poincare_wirtinger_haar
  EllipticPdes.NormedDivForm.norm_gradL_graphTransfer_le
  EllipticPdes.NormedDivForm.poincare_wirtinger

/-! ### Density of `H₀¹(Ω)` in `L²(Ω)` and separability of the graph space -/

assert_classical_axioms
  EllipticPdes.H1Graph.denseRange_embL2
  EllipticPdes.H1Graph.secondCountableTopology
  EllipticPdes.H1Graph.secondCountableTopology_H01

/-! ### Subcritical semilinear existence -/

assert_classical_axioms
  EllipticPdes.Embedding.rellichEmbL_isCompact_of_lt
  EllipticPdes.Embedding.exists_dirichlet_minimiser_of_lt_on
  EllipticPdes.Embedding.exists_weakSolution_dirichlet_of_lt_on
  EllipticPdes.Embedding.normalize_dirichlet_multiplier
  EllipticPdes.Sobolev.exists_mem_H01_abs
  EllipticPdes.Embedding.exists_nonneg_dirichlet_minimiser_of_lt_on
  EllipticPdes.Embedding.exists_nonneg_power_solution
  EllipticPdes.Embedding.power_solution_pos
  EllipticPdes.Embedding.exists_unit_of_open

assert_classical_axioms
  EllipticPdes.Regularity.holder_power
  EllipticPdes.Regularity.power_bootstrap_finite
  EllipticPdes.Regularity.power_bootstrap_threshold
  EllipticPdes.Regularity.memLp_power
  EllipticPdes.Regularity.poisson_pointwise_of_weak
  EllipticPdes.Regularity.power_classical_of_representative
  EllipticPdes.Regularity.power_classical_of_rellich
  EllipticPdes.Regularity.holder_zero_trace_of_grad
  EllipticPdes.Regularity.frontier_approached_from_outside
  EllipticPdes.Regularity.power_boundary_data_of_grad
  EllipticPdes.Regularity.boundary_zero_of_H01

/-! ### Poisson Hessian estimates and normal boundary regularity -/

assert_classical_axioms
  EllipticPdes.Regularity.mixed_energy
  EllipticPdes.Regularity.hessian_energy_eq_laplacian
  EllipticPdes.Regularity.weakDeriv_diffQuot
  EllipticPdes.Regularity.poisson_hessian_l2
  EllipticPdes.Regularity.halfSpace_tangential_l2
  EllipticPdes.Regularity.halfSpace_normal_l2
  EllipticPdes.Regularity.normal_schauder_of_tangential
  EllipticPdes.Regularity.weak_second_swap
  EllipticPdes.Regularity.halfSpace_hessian_l2

assert_classical_axioms
  EllipticPdes.Regularity.unflatten_volume
  EllipticPdes.Regularity.unflatten_patch
  EllipticPdes.Regularity.chart_lp
  EllipticPdes.Regularity.global_power_integral
  EllipticPdes.Regularity.global_holder
  EllipticPdes.Regularity.unshear_coercive
  EllipticPdes.Regularity.poisson_shear
  EllipticPdes.Regularity.global_lp
  EllipticPdes.Regularity.chart_holder
  EllipticPdes.Regularity.holder_of_oscillation_decay
  EllipticPdes.Regularity.shearMatrix_form
  EllipticPdes.Regularity.shearMatrix_smooth
  EllipticPdes.Regularity.shearMatrix_lipschitz
  EllipticPdes.Regularity.shearMatrix_freeze

assert_classical_axioms
  EllipticPdes.Regularity.tangential_test_translate
  EllipticPdes.Regularity.tangential_flux_translate
  EllipticPdes.Regularity.chart_flux_weak
  EllipticPdes.Regularity.tangential_flux_difference
  EllipticPdes.Regularity.tangential_error_lp
  EllipticPdes.Regularity.principal_error_lp
  EllipticPdes.Regularity.absorb_principal_error
  EllipticPdes.Regularity.chart_principal_bound
  EllipticPdes.Regularity.fixedPoint_memLp
  EllipticPdes.Regularity.frozen_hessian_memLp
  EllipticPdes.Regularity.oscillation_comparison
  EllipticPdes.Regularity.holder_of_local_comparison
  EllipticPdes.Regularity.odd_test_second
  EllipticPdes.Regularity.odd_poisson
  EllipticPdes.Regularity.oddSolver_bound
  EllipticPdes.Regularity.oddSolver_difference
  EllipticPdes.Regularity.oddSolver_hessian
  EllipticPdes.Regularity.tangential_flux_dual
  EllipticPdes.Regularity.chart_flux_dual
  EllipticPdes.Regularity.flux_comparison
  EllipticPdes.Regularity.chart_flux_comparison
  EllipticPdes.Regularity.gradient_comparison
  EllipticPdes.Regularity.WholeSpace.entry_bound
  EllipticPdes.Regularity.WholeSpace.closed_range_solver
  EllipticPdes.Regularity.WholeSpace.poisson_lp
  EllipticPdes.Regularity.WholeSpace.poisson_l2
  EllipticPdes.Regularity.WholeSpace.negative_poisson_l2
  EllipticPdes.Regularity.odd_harmonic_ball
  EllipticPdes.Regularity.reflected_slope
  EllipticPdes.Regularity.reflected_decay
  EllipticPdes.Regularity.WholeSpace.kernel_second
  EllipticPdes.Regularity.WholeSpace.harmonic_convolution
  EllipticPdes.Regularity.WholeSpace.dense_tests
  EllipticPdes.Regularity.WholeSpace.kernel_norm
  EllipticPdes.Regularity.WholeSpace.dense_laplacians
  EllipticPdes.Regularity.WholeSpace.unique_poisson_lp
  EllipticPdes.Regularity.WholeSpace.unique_poisson_l2
  EllipticPdes.Regularity.WholeSpace.pair_hessian
  EllipticPdes.Regularity.WholeSpace.conjugate_entry_bound
  EllipticPdes.Regularity.convolution_slope
  EllipticPdes.Regularity.scaled_convolution_slope
  EllipticPdes.Regularity.reproduced_decay
  EllipticPdes.Regularity.radial_scale_derivative
  EllipticPdes.Regularity.harmonic_average_eq
  EllipticPdes.Regularity.radial_average_ae
  EllipticPdes.Regularity.harmonic_representative
  EllipticPdes.Regularity.exists_radial_profile
  EllipticPdes.Regularity.harmonic_slope
  EllipticPdes.Regularity.harmonic_ball_decay
  EllipticPdes.Regularity.odd_harmonic_decay
  EllipticPdes.Extension.tendsto_slabCut_term
  EllipticPdes.Regularity.test_reflect_deriv
  EllipticPdes.Regularity.patch_curl
  EllipticPdes.Regularity.comparison_harmonic
  EllipticPdes.Regularity.divergence_plane
  EllipticPdes.Regularity.reflected_component_harmonic
  EllipticPdes.Regularity.patch_zero_outside
  EllipticPdes.Regularity.comparison_decay
  EllipticPdes.Regularity.harmonic_local_decay
  EllipticPdes.Regularity.quotient_comparison_decay
  EllipticPdes.Regularity.strong_diffQuot
  EllipticPdes.Regularity.continuous_scaledOscillation
  EllipticPdes.Regularity.reflectedL2_ae
  EllipticPdes.Regularity.reflectedL2_continuous
  EllipticPdes.Regularity.holder_weak_deriv_of_quotients
  EllipticPdes.Regularity.increment_lipschitz
  EllipticPdes.Regularity.chart_scale
  EllipticPdes.Regularity.frozen_flux_remainder
  EllipticPdes.Regularity.poisson_atom
  EllipticPdes.Regularity.split_integral
  EllipticPdes.Regularity.interpolate_split
  EllipticPdes.Regularity.interpolate_tails
  EllipticPdes.Regularity.split_cell
  EllipticPdes.Regularity.chart_error_energy
  EllipticPdes.Regularity.select_cells
  EllipticPdes.Regularity.enlarged_cells
  EllipticPdes.Regularity.poisson_shells
  EllipticPdes.Regularity.patch_forcing
  EllipticPdes.Regularity.chart_gradient_replacement
  EllipticPdes.Regularity.reflectedL2_lipschitz
  EllipticPdes.Regularity.gradientExcess_le
  EllipticPdes.Regularity.chart_gradient_decay
  EllipticPdes.Regularity.sign_test
  EllipticPdes.Regularity.poisson_exterior
  EllipticPdes.Regularity.stop_averages
  EllipticPdes.Regularity.dyadic_stopping
  EllipticPdes.Regularity.dyadic_good_part
  EllipticPdes.Regularity.bounded_sign_test
  EllipticPdes.Regularity.bad_sum
  EllipticPdes.Regularity.bad_exterior
  EllipticPdes.Regularity.dyadic_cover
  EllipticPdes.Regularity.dyadic_exterior
  EllipticPdes.Regularity.weak_of_decomposition
  EllipticPdes.Regularity.poisson_weak
  EllipticPdes.Regularity.weak_limit
  EllipticPdes.Regularity.weak_truncate
  EllipticPdes.Regularity.poisson_weak_truncated
  EllipticPdes.Regularity.split_poisson_tail
  EllipticPdes.Regularity.poisson_subquadratic
  EllipticPdes.Regularity.subquadratic_entry_bound
  EllipticPdes.Regularity.all_entry_bound
  EllipticPdes.Regularity.whole_space_solver
  EllipticPdes.Regularity.local_flux
  EllipticPdes.Regularity.local_gradient_decay
  EllipticPdes.Regularity.solver_distribution
  EllipticPdes.Regularity.patch_potential
  EllipticPdes.Regularity.ball_variance
  EllipticPdes.Regularity.mean_change
  EllipticPdes.Regularity.uniform_mean_iteration
  EllipticPdes.Regularity.reflectedGradient_mem
  EllipticPdes.Regularity.half_energy
  EllipticPdes.Regularity.gradient_iteration
  EllipticPdes.Regularity.chart_iteration
  EllipticPdes.Regularity.dirichlet_patch
  EllipticPdes.Regularity.dirichlet_iteration
  EllipticPdes.Regularity.scale_condition
  EllipticPdes.Regularity.geometric_scale_condition
  EllipticPdes.Regularity.forcing_energy_bound
  EllipticPdes.Regularity.choose_scales
  EllipticPdes.Regularity.uniform_gradient
  EllipticPdes.Regularity.gradient_all_radii
  EllipticPdes.Regularity.common_local_flux
  EllipticPdes.Regularity.common_local_gradient_decay
  EllipticPdes.Regularity.common_chart_iteration
  EllipticPdes.Regularity.common_dirichlet_iteration
  EllipticPdes.Regularity.common_gradient
  EllipticPdes.Regularity.half_shift_energy
  EllipticPdes.Regularity.gradient_rate
  EllipticPdes.Regularity.initial_gradient_bounds
  EllipticPdes.Regularity.gradient_error_terms
  EllipticPdes.Regularity.reflected_ball_energy
  EllipticPdes.Regularity.boundary_gradient_family
  EllipticPdes.Regularity.weak_deriv_small_steps
  EllipticPdes.Regularity.outer_oscillation
  EllipticPdes.Regularity.hessian_of_small_steps
  EllipticPdes.Regularity.slope_sq_bound
  EllipticPdes.Regularity.physical_energy
  EllipticPdes.Regularity.constant_patch_pair
  EllipticPdes.Regularity.frozen_test
  EllipticPdes.Regularity.quotient_patch_projection
  EllipticPdes.Regularity.quotient_patch_ae
  EllipticPdes.Regularity.quotient_patch_error
  EllipticPdes.Regularity.cutoff_projection_bound
  EllipticPdes.Regularity.chart_quotient_estimate
  EllipticPdes.Regularity.patch_gradient_of_H01
  EllipticPdes.Regularity.patch_gradient_at_plane
  EllipticPdes.Regularity.cutoff_gradient
  EllipticPdes.Regularity.cutoff_pair
  EllipticPdes.Regularity.quotient_inner_energy
  EllipticPdes.Regularity.flux_norm_domination
  EllipticPdes.Regularity.weighted_test
  EllipticPdes.Regularity.weighted_absorption
  EllipticPdes.Regularity.chart_quotient_defect
  EllipticPdes.Regularity.chart_tangential_energy
  EllipticPdes.Regularity.local_quotient_limit
  EllipticPdes.Regularity.dirichlet_tangential_hessian
  EllipticPdes.Regularity.HasPatchPartial.add
  EllipticPdes.Regularity.HasPatchPartial.neg
  EllipticPdes.Regularity.HasPatchPartial.sum
  EllipticPdes.Regularity.HasPatchPartial.mul
  EllipticPdes.Regularity.flux_normal_partial
  EllipticPdes.Regularity.normal_entry
  EllipticPdes.Regularity.dirichlet_patch_hessian
  EllipticPdes.Regularity.PatchHolder.mem
  EllipticPdes.Regularity.PatchHolder.smooth
  EllipticPdes.Regularity.PatchHolder.add
  EllipticPdes.Regularity.PatchHolder.neg
  EllipticPdes.Regularity.PatchHolder.mul
  EllipticPdes.Regularity.PatchHolder.sum
  EllipticPdes.Regularity.HolderPartial.mul
  EllipticPdes.Regularity.HolderPartial.sub
  EllipticPdes.Regularity.HolderPartial.sum
  EllipticPdes.Regularity.normal_holder_from_flux
  EllipticPdes.Regularity.chart_normal_holder
  EllipticPdes.Regularity.patch_product_rule
  EllipticPdes.Regularity.flux_normal_identity
  EllipticPdes.Regularity.choose_scales_with
  EllipticPdes.Regularity.eventual_iteration
  EllipticPdes.Regularity.uniform_hessian_scales
  EllipticPdes.Regularity.chart_hessian_comparison
  EllipticPdes.Regularity.local_quotient_limit_with_tests
  EllipticPdes.Regularity.weak_variance_bound
  EllipticPdes.Regularity.uniform_tangential_variance
  EllipticPdes.Regularity.half_ball_rate
  EllipticPdes.Regularity.choose_scales_rate
  EllipticPdes.Regularity.flux_translate_on
  EllipticPdes.Regularity.flux_dual_on
  EllipticPdes.Regularity.flux_pairing
  EllipticPdes.Regularity.ball_oscillation_le
  EllipticPdes.Regularity.interior_gradient_comparison
  EllipticPdes.Regularity.near_boundary_oscillation
  EllipticPdes.Regularity.interior_poisson_quotient_test
  EllipticPdes.Regularity.interior_poisson_quotient_decay
  EllipticPdes.Regularity.eventual_ball_decay
  EllipticPdes.Regularity.choose_interior_ratio
  EllipticPdes.Regularity.uniform_interior_decay
  EllipticPdes.Regularity.uniform_interior_poisson_quotients
  EllipticPdes.Regularity.interior_weak_hessian_rate
  EllipticPdes.Regularity.shear_frozen_ellipticity
  EllipticPdes.Regularity.near_boundary_from_plane
  EllipticPdes.Regularity.uniform_interior_weak_hessian
  EllipticPdes.Regularity.half_ball_linear_change
