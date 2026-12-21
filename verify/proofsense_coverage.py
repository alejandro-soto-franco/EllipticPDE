#!/usr/bin/env python3
"""
Warrant coverage between AxiomAudit.lean and the proofsense manifest.

`adduce formalize check` compares the LaTeX statement with the Lean declaration
that discharges it. The other link goes unchecked: whether the Lean declaration
states the theorem in the literature it cites. That link is proofsense's, and
this script requires its coverage, so a result cannot be presented as checked
against the literature when no warrant names it.

Three things are asserted:

  * every declaration audited in `lean/AxiomAudit.lean` either has a warrant
    in `proofsense/manifest.json`, appears in EXEMPT below with a reason,
    or is explicitly listed as pending literature review;
  * every warrant names a declaration AxiomAudit.lean audits, so the manifest
    cannot drift onto a declaration whose axioms nothing pins;
  * every warrant's locator names a statement rather than a section, since a
    section locator hands the judge every theorem under the heading and makes
    the equivalent relation unreachable.

The transcribed sources are copyrighted and gitignored, so this runs without
them: it reads the manifest, not the literature. `proofsense resolve` is the
check that every locator hits a passage, and it needs the sources.

Run:  uv run python verify/proofsense_coverage.py
Exit code 0 iff covered.
"""

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
AUDIT = ROOT / "lean" / "AxiomAudit.lean"
MANIFEST = ROOT / "proofsense" / "manifest.json"
PENDING = ROOT / "proofsense" / "pending-review.txt"

# Audited declarations with no warrant, and why. Adding a name here is a claim
# that no transcribed statement matches it, which the README under
# proofsense/ has to justify in prose.
EXEMPT = {
    "EllipticPdes.Brouwer.brouwer_fixed_point": (
        "Brouwer's fixed-point theorem, copied from harfe/fixed-point-theorems-lean4 (MIT)"
    ),
    "EllipticPdes.kkm_stdSimplex": (
        "the Knaster-Kuratowski-Mazurkiewicz lemma on the standard simplex, derived from Brouwer's "
        "fixed-point theorem. No source in the library states it"
    ),
    "EllipticPdes.kkm": (
        "the Knaster-Kuratowski-Mazurkiewicz lemma on the convex hull of finitely many points of a "
        "normed space. No source in the library states it"
    ),
    "EllipticPdes.IsMonotoneOp.exists_le_pairing_sum_smul": (
        "the averaging step of the Debrunner-Flor lemma: for a convex combination of points of K, "
        "some vertex of positive weight has a non-negative pairing. Ferreira-Gomes-Ucer cite "
        "Debrunner-Flor in the proof of Theorem 2.16 (p. 11) and state no such lemma"
    ),
    "EllipticPdes.exists_minty_convexHull_finset": (
        "the Debrunner-Flor inequality on the convex hull of a finite set. Ferreira-Gomes-Ucer cite "
        "it without stating it, and no source in the library states the finite-dimensional lemma"
    ),
    "EllipticPdes.IsCoerciveOp.of_isBounded": (
        "coercivity is vacuous on a bounded set, because the filter cobounded inf principal K is "
        "trivial. No transcribed statement asserts it"
    ),
    "EllipticPdes.exists_weakVI_of_isBounded": (
        "the Debrunner-Flor theorem on a bounded closed convex set, with no coercivity "
        "hypothesis. Ferreira-Gomes-Ucer cite it in the proof of Theorem 2.16 and state no such "
        "result"
    ),
    "EllipticPdes.weakVI_Ioc_counterexample": (
        "the counterexample X = R, K = (0, 1], A = id, which shows that the conclusion u in K "
        "cannot replace u in the closure of K in Ferreira-Gomes-Ucer Theorem 2.16 (p. 11) for a "
        "convex set. No source states it"
    ),
    "EllipticPdes.IsMonotoneOp.weakVI_of_strongVI": (
        "the converse of Minty's lemma: a monotone operator satisfies the weak inequality wherever it "
        "satisfies the strong one. Ferreira-Gomes-Ucer Remark 2.17 (p. 12) states only the forward "
        "direction"
    ),
    "EllipticPdes.exists_strongVI": (
        "the Lions-Stampacchia theorem for a monotone hemicontinuous coercive operator and a datum f "
        "in the dual, obtained from Ferreira-Gomes-Ucer Theorem 2.16 applied to A - f and Remark 2.17. "
        "Brezis Theorem 5.6 (Stampacchia) states the linear case on a Hilbert space and no "
        "transcribed statement is the nonlinear reflexive form"
    ),
    "EllipticPdes.existsUnique_strongVI": (
        "uniqueness of that solution under strict monotonicity, by adding the two inequalities. "
        "No transcribed statement asserts it"
    ),
    "EllipticPdes.surjective_of_monotone": (
        "the Browder-Minty theorem for a monotone hemicontinuous coercive operator, onto the dual. "
        "Brezis Theorem 5.16 (p. 145) assumes strict monotonicity and states the bijective form, "
        "which EllipticPdes.bijective_of_strictlyMonotone warrants"
    ),
    "EllipticPdes.pEnergy_convex": (
        "the convexity of the p-energy (1/p) int |grad u|^p + (c/p) int |u|^p on W_0^{1,p}, which "
        "is the convexity of the norm to the power p. Evans 8.1.2 asks convexity of the "
        "integrand in the gradient variable and states no separate lemma for this functional"
    ),
    "EllipticPdes.pEnergy_continuous": (
        "continuity of the p-energy in the graph norm, which is continuity of the power of a "
        "norm. No transcribed statement asserts it"
    ),
    "EllipticPdes.pEnergy_gateaux": (
        "the Gateaux derivative of the p-energy along a line, by differentiation under the "
        "integral. Evans 8.1.2 derives the Euler-Lagrange equation inside the proof of Theorem 3 "
        "for a smooth Lagrangian and states no p-Laplacian derivative"
    ),
    "EllipticPdes.exists_weakSolution_pLaplacian": (
        "existence for the screened p-Laplacian on W_0^{1,p} by the direct method (Brezis "
        "Corollary 3.23 applied to the energy). No transcribed theorem states the p-Laplacian "
        "equation, with the screening term, as a numbered result"
    ),
    "EllipticPdes.existsUnique_weakSolution_pLaplacian": (
        "uniqueness of that solution from strict convexity of the energy. No transcribed "
        "theorem states it"
    ),
    "EllipticPdes.continuous_apply_add_smul_of_convex_gateaux": (
        "the Gateaux derivative of a convex continuous functional is continuous along a line, "
        "by the gradient inequality and continuity of the difference quotients. No transcribed "
        "statement asserts it"
    ),
    "EllipticPdes.existsUnique_weakSolution_skewPLaplacian": (
        "existence and uniqueness for the screened p-Laplacian plus a skew principal part "
        "-div (S grad u) on W_0^{1,p}, by the Browder-Minty theorem. Brezis Theorem 5.16 (p. 145) "
        "states the abstract bijectivity, which EllipticPdes.bijective_of_strictlyMonotone "
        "warrants, and no transcribed theorem states this instance"
    ),
    "EllipticPdes.isMonotoneOp_of_convex_gateaux": (
        "the Gateaux derivative of a convex functional is a monotone operator, which is classical. "
        "Ferreira-Gomes-Ucer Definition 2.15(a) defines monotonicity and Remark 2.17 treats an "
        "operator already assumed monotone, and neither states the potential case"
    ),
    "EllipticPdes.variationalInequality_of_isMinOn": (
        "a minimiser of a Gateaux differentiable functional on a convex set satisfies the strong "
        "variational inequality. Ferreira-Gomes-Ucer Remark 2.17 derives the strong inequality from "
        "a solution of the weak inequality of Theorem 2.16 for a hemicontinuous operator, by the "
        "same limit t -> 0, and starts from no minimiser"
    ),
    "EllipticPdes.exists_eq_of_potential": (
        "a coercive monotone operator that is the Gateaux derivative of a convex lower "
        "semicontinuous functional on a reflexive space is onto the dual, proved by the direct "
        "method of Brezis Corollary 3.23. Ferreira-Gomes-Ucer Theorem 2.16 concludes the weak "
        "variational inequality on a convex set for a monotone coercive operator, and no "
        "transcribed statement asserts surjectivity of a potential operator"
    ),
    "EllipticPdes.existsUnique_eq_of_potential": (
        "the uniqueness companion of exists_eq_of_potential under strict monotonicity, which is "
        "the elementary argument that two preimages give a zero of a positive pairing; no "
        "transcribed statement asserts it"
    ),
    "EllipticPdes.Analysis.IsReflexive.continuousLinearEquiv": (
        "a space isomorphic to a reflexive space is reflexive, which is elementary and which "
        "no transcribed statement states"
    ),
    "EllipticPdes.Analysis.IsReflexive.prod": (
        "the product WithLp p (X x Y) of reflexive spaces is reflexive. Brezis states only the "
        "closed-subspace and L^p cases, and the product is a routine consequence of the "
        "decomposition of a functional on the product along the two factors"
    ),
    "EllipticPdes.isClosed_W1p0": (
        "the closure of the span of the test graphs is closed in the graph space, which is the "
        "definition of topological closure; W_0^{1,p} is defined this way here and no "
        "transcribed statement asserts it"
    ),
    "EllipticPdes.isReflexive_W1p0": (
        "W_0^{1,p}(Omega) is reflexive for 1 < p < infinity and a set of finite measure, by "
        "reflexivity of the product L^p x L^p(E*) and of its closed subspaces. Evans and Brezis "
        "give this for the Sobolev space on a bounded domain through a different embedding "
        "into a product, and none of the verified locators states the graph-space form"
    ),
    "EllipticPdes.Analysis.isReflexive_Lp_finiteDimensional": (
        "L^p with values in a finite-dimensional space is reflexive, by a basis of the codomain "
        "and the scalar case. Brezis Theorem 4.10 is scalar and no transcribed statement covers "
        "the vector-valued space"
    ),
    "EllipticPdes.Extension.hasCkBoundary_aboveGraph": (
        "the model domain of Evans's flattening in App. C.1, stated for non-vacuity of the "
        "C^k boundary definition"
    ),
    "EllipticPdes.Analysis.weakConverges_iff_inner": (
        "a bridge from weak convergence against the dual to the inner-product form that "
        "exists_weakLimit states, by Riesz representation"
    ),
    "EllipticPdes.Sobolev.embL2_injective": (
        "the injectivity Evans takes for granted in writing H_0^1(U) subset L^2(U) in 5.7"
    ),
    "EllipticPdes.Sobolev.compactlyEmbedded_embL2": (
        "the H_0^1 case of the Rellich compactness in the Remark after Theorem 1 of 5.7 (p. 289) restated through the "
        "definition of compact embedding; embL2_isCompact keeps its own warrant"
    ),
    "EllipticPdes.Analysis.isReflexive_of_hilbert": (
        "Evans uses that a Hilbert space is reflexive in App. D after Theorem 3 (p. 723) without "
        "a statement; this is its proof from the Riesz representation"
    ),
    "EllipticPdes.Sobolev.testGraph_mem_W0kp": (
        "membership of the generators of the closure; a step of the definition of W_0^{k,p}"
    ),
    "EllipticPdes.Sobolev.norm_Wkp_top_le": (
        "the p = infinity case of the norm in the definition of W^{k,p}; one half of the "
        "equivalence between the maximum of the coordinate norms and Evans's sum, which the "
        "source states without a separate lemma"
    ),
    "EllipticPdes.Sobolev.sum_le_card_mul_norm_Wkp_top": (
        "the p = infinity case of the norm in the definition of W^{k,p}; the other half of the "
        "equivalence between the maximum of the coordinate norms and Evans's sum, which the "
        "source states without a separate lemma"
    ),
    "EllipticPdes.Sobolev.Wkp_zero_eq_top": (
        "Evans states the case p = 2 of W^{0,p}(U) = L^p(U) in §5.2.2 Remark (i) (p. 258) and uses "
        "general p without a statement"
    ),
    "EllipticPdes.Sobolev.norm_toH1amb": (
        "bridge to the p = 2 graph space; states no source result"
    ),
    "EllipticPdes.Sobolev.mem_Wkp_one_two_iff": (
        "bridge to the p = 2 graph space; states no source result"
    ),
    "EllipticPdes.Sobolev.mem_W0kp_one_two_iff": (
        "bridge to the p = 2 graph space; states no source result"
    ),
    "EllipticPdes.Sobolev.mem_Wkp_one_two_iff_W12": (
        "bridge to the p = 2 notion; states no source result"
    ),
    "EllipticPdes.Sobolev.norm_h1Equiv_symm_toH1amb": (
        "bridge to the p = 2 notion; states no source result"
    ),
    "EllipticPdes.Sobolev.hasWeakFDerivOn_iff_forall_hasWeakDeriv": (
        "bridge to the p = 2 notion; states no source result"
    ),
    "EllipticPdes.Sobolev.hasWeakDeriv_single_iff_hasWeakDerivOn": (
        "bridge to the p = 2 notion; states no source result"
    ),
    "EllipticPdes.Sobolev.hasWeakDeriv_single_iff": (
        "bridge to the distributional line derivative; states no source result"
    ),
    "EllipticPdes.Sobolev.hasWeakGradOn_iff_forall_hasWeakDeriv": (
        "bridge to the p = 2 notion; states no source result"
    ),
    "EllipticPdes.Regularity.HasIteratedWeakDerivOn.hasWeakDerivList": (
        "bridge to the p = 2 notion; states no source result"
    ),
    "EllipticPdes.HasWeakFDerivOn.hasFDerivAt": (
        "the general form of hasFDerivAt_of_continuousOn_hasWeakGradOn over a finite-dimensional "
        "space and a Banach codomain; exempt for the same reason, since Evans performs the "
        "passage inside the proof of 5.6.3 Theorem 6 and states no separate lemma"
    ),
    "EllipticPdes.Poincare.integral_sq_le_of_tsupport_subset_slab": (
        "the theorem warranted at EllipticPdes.Poincare.poincare_H01_euclBox, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.H1Graph.poincare_H01_of_bounded": (
        "the theorem warranted at EllipticPdes.Poincare.poincare_H01_of_bounded, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.H1Graph.embL2_isCompact": (
        "the theorem warranted at EllipticPdes.Sobolev.embL2_isCompact, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.garding": (
        "the theorem warranted at EllipticPdes.Sobolev.FullEllipticOp.garding, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.weak_solution": (
        "the theorem warranted at EllipticPdes.Sobolev.FullEllipticOp.weak_solution, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.weak_solution_of_nonneg_zeroth_of_bounded": (
        "the theorem warranted at EllipticPdes.Sobolev.FullEllipticOp.weak_solution_L2_of_nonneg_zeroth_of_bounded, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.fredholm_alternative_of_bounded": (
        "the theorem warranted at EllipticPdes.Sobolev.FullEllipticOp.fredholm_alternative_of_bounded, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.fredholm_unique_imp_exists_of_bounded": (
        "the theorem warranted at EllipticPdes.Sobolev.FullEllipticOp.fredholm_alternative_of_bounded, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.solvable_iff_orthogonal_transpose_of_bounded": (
        "the theorem warranted at EllipticPdes.Sobolev.FullEllipticOp.solvable_iff_orthogonal_solSpaceStar, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.notMem_sigmaSet_iff_solvable_of_bounded": (
        "the theorem warranted at EllipticPdes.Sobolev.FullEllipticOp.existence_three_of_bounded, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.existence_three_of_bounded": (
        "the theorem warranted at EllipticPdes.Sobolev.FullEllipticOp.existence_three_of_bounded, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.resolvent_bound_of_bounded": (
        "the theorem warranted at EllipticPdes.Sobolev.FullEllipticOp.resolvent_bound_of_bounded, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.symmetric_spectral_of_bounded": (
        "the theorem warranted at EllipticPdes.Sobolev.symmetric_fullElliptic_spectral, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.Regularity.IsSmoothBdd.comp_clm": (
        "smooth maps with bounded derivatives are stable under composition with a continuous linear map on the right; infrastructure with no source statement"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.form_ofSmul": (
        "the form of a divergence-form operator scales with the measure; infrastructure with no source statement"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.weak_ofSmul": (
        "weak solutions correspond under rescaling the measure; infrastructure with no source statement"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.interior_smooth_haar": (
        "the theorem warranted at EllipticPdes.Regularity.interior_smooth, stated over a finite-dimensional real "
        "inner product space with any additive Haar measure in place of EuclideanSpace R (Fin d) with volume; the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.NormedDivForm.FullEllipticOp.interior_smooth": (
        "the theorem warranted at EllipticPdes.Regularity.interior_smooth, transferred along toEuclidean to a "
        "divergence-form operator on a finite-dimensional real normed space with an additive Haar measure; the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.NormedDivForm.FullEllipticOp.exists_weakSolution_interior_smooth": (
        "the theorem warranted at EllipticPdes.Regularity.exists_weakSolution_interior_smooth, on a finite-dimensional real "
        "normed space with an additive Haar measure, from the normed existence theorem and interior smoothness; the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.NormedDivForm.isCompactOperator_fnL": (
        "the theorem warranted at EllipticPdes.Sobolev.embL2_isCompact, transferred along toEuclidean to W_0^{1,2} of a "
        "finite-dimensional real normed space with an additive Haar measure; the cited source states it in coordinates, "
        "so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.NormedDivForm.poincare_W1p0_of_bounded": (
        "the theorem warranted at EllipticPdes.Poincare.poincare_H01_of_bounded, transferred along toEuclidean to W_0^{1,2} of a "
        "finite-dimensional real normed space with an additive Haar measure; the cited source states it in coordinates, "
        "so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.H1Graph.exists_eLpNorm_le_of_mem_H01_haar": (
        "the theorem warranted at EllipticPdes.Embedding.eLpNorm_le_of_mem_H01, stated over a finite-dimensional real "
        "inner product space with any additive Haar measure in place of EuclideanSpace R (Fin d) with volume; the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.NormedDivForm.exists_eLpNorm_le_of_mem_W1p0": (
        "the theorem warranted at EllipticPdes.Embedding.eLpNorm_le_of_mem_H01, transferred along toEuclidean to W_0^{1,2} of a "
        "finite-dimensional real normed space with an additive Haar measure; the cited source states it in coordinates, "
        "so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.Extension.exists_aboveGraph_of_fderiv_pos": (
        "the graph lemma: the positive set of a C1 function with nonzero derivative along e_j at a zero is locally the region above a C1 graph; an instance of the implicit function theorem with no separate source statement"
    ),
    "EllipticPdes.Extension.C1Chart.graph_motion_eq_of_mem_frontier": (
        "a chart passes through the boundary point it describes; infrastructure with no source statement"
    ),
    "EllipticPdes.Extension.HasC1Boundary.image_linearEquiv": (
        "invariance of a C1 boundary under a continuous linear equivalence of R^d; Evans states the definition (C.1, p. 710) but not this invariance, and no source in the library states it"
    ),
    "EllipticPdes.Extension.hasC1BoundaryNormed_iff": (
        "independence of the C1-boundary notion on a normed space from the linear identification with R^d; infrastructure with no source statement"
    ),
    "EllipticPdes.Extension.HasC1BoundaryNormed.image_linearEquiv": (
        "invariance of a C1 boundary on a normed space under a continuous linear equivalence; no source statement"
    ),
    "EllipticPdes.Extension.hasC1BoundaryNormed_halfSpace": (
        "a half space has C1 boundary on a normed space; records that the hypothesis is satisfiable; no source statement"
    ),
    "EllipticPdes.H1Graph.denseRange_embL2": (
        "test functions are dense in L^2 of an open set, from the fundamental lemma of the calculus of variations in Mathlib; infrastructure with no source statement"
    ),
    "EllipticPdes.H1Graph.secondCountableTopology": (
        "second countability of the graph space from Mathlib's Lp.SecondCountableTopology; infrastructure with no source statement"
    ),
    "EllipticPdes.H1Graph.secondCountableTopology_H01": (
        "second countability of H_0^1 as a subspace of the graph space; infrastructure with no source statement"
    ),
    "EllipticPdes.norm_sub_proj_le": (
        "projection onto a line in a real inner product space minimises distance; infrastructure with no source statement"
    ),
    "EllipticPdes.L2Mean.mean_eq": (
        "the projection coefficient onto the constants is the integral over the total mass; infrastructure with no source statement"
    ),
    "EllipticPdes.L2Mean.norm_sub_mean_le": (
        "the mean is the constant closest in L^2; infrastructure with no source statement"
    ),
    "EllipticPdes.H1Graph.poincare_wirtinger_haar": (
        "the theorem warranted at EllipticPdes.Sobolev.poincare_wirtinger, read in the graph space for any additive Haar measure on R^d in place of volume; the cited source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.NormedDivForm.norm_gradL_graphTransfer_le": (
        "the gradient norm grows by at most the norm of the inverse identification under the graph transfer; infrastructure with no source statement"
    ),
    "EllipticPdes.NormedDivForm.poincare_wirtinger": (
        "the theorem warranted at EllipticPdes.Sobolev.poincare_wirtinger, transferred along toEuclidean to W^{1,2} of a finite-dimensional real normed space with an additive Haar measure and HasC1BoundaryNormed; the cited source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.H1Graph.smulMeasureL_mem_W12_iff": (
        "rescaling the measure preserves W^{1,2}; infrastructure with no source statement"
    ),
    "EllipticPdes.H1Graph.embW12G_isCompact": (
        "the theorem warranted at EllipticPdes.Sobolev.embW12_isCompact, read in the graph space H1Graph.W12 volume through w12Equiv; the cited source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.H1Graph.embW12G_isCompact_haar": (
        "the theorem warranted at EllipticPdes.Sobolev.embW12_isCompact, for any additive Haar measure on R^d in place of volume; the cited source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.NormedDivForm.isCompactOperator_fnL_W12": (
        "the theorem warranted at EllipticPdes.Sobolev.embW12_isCompact, transferred along toEuclidean to W^{1,2} of a finite-dimensional real normed space with an additive Haar measure and HasC1BoundaryNormed; the cited source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.W1pGraph.mapOfMP_mem_W12": (
        "the general change of variables preserves W^{1,2}; infrastructure with no source statement"
    ),
    "EllipticPdes.W1pGraph.mapEquiv_symm_mem_W12": (
        "the inverse change of variables preserves W^{1,2}; infrastructure with no source statement"
    ),
    "EllipticPdes.NormedDivForm.graphTransfer_symm_mem_W12": (
        "the inverse graph transfer preserves W^{1,2}; infrastructure with no source statement"
    ),
    "EllipticPdes.H1Graph.opNorm_embL2_le_one": (
        "the inclusion H_0^1 into L^2 has operator norm at most one; infrastructure with no source statement"
    ),
    "EllipticPdes.H1Graph.exists_extW12G": (
        "the theorem warranted at EllipticPdes.Extension.exists_extW12, read in the graph space H1Graph.W12 volume through w12Equiv; the cited source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.H1Graph.exists_extW12G_haar": (
        "the theorem warranted at EllipticPdes.Extension.exists_extW12, for any additive Haar measure on R^d in place of volume; the cited source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.NormedDivForm.exists_extW12": (
        "the theorem warranted at EllipticPdes.Extension.exists_extW12, transferred along toEuclidean to W^{1,2} of a finite-dimensional real normed space with an additive Haar measure and HasC1BoundaryNormed; the cited source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.interior_smooth": (
        "the theorem warranted at EllipticPdes.Regularity.interior_smooth, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.exists_weakSolution_interior_smooth": (
        "the theorem warranted at EllipticPdes.Regularity.exists_weakSolution_interior_smooth, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.H1Graph.embL2_isCompact_haar": (
        "the theorem warranted at EllipticPdes.Sobolev.embL2_isCompact, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.fredholm_alternative_of_bounded_haar": (
        "the theorem warranted at EllipticPdes.Sobolev.FullEllipticOp.fredholm_alternative_of_bounded, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.fredholm_unique_imp_exists_of_bounded_haar": (
        "the theorem warranted at EllipticPdes.Sobolev.FullEllipticOp.fredholm_alternative_of_bounded, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.solvable_iff_orthogonal_transpose_of_bounded_haar": (
        "the theorem warranted at EllipticPdes.Sobolev.FullEllipticOp.solvable_iff_orthogonal_solSpaceStar, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.notMem_sigmaSet_iff_solvable_of_bounded_haar": (
        "the theorem warranted at EllipticPdes.Sobolev.FullEllipticOp.existence_three_of_bounded, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.existence_three_of_bounded_haar": (
        "the theorem warranted at EllipticPdes.Sobolev.FullEllipticOp.existence_three_of_bounded, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.resolvent_bound_of_bounded_haar": (
        "the theorem warranted at EllipticPdes.Sobolev.FullEllipticOp.resolvent_bound_of_bounded, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.symmetric_spectral_of_bounded_haar": (
        "the theorem warranted at EllipticPdes.Sobolev.symmetric_fullElliptic_spectral, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.NormedDivForm.FullEllipticOp.weak_solution_of_nonneg_zeroth_of_bounded": (
        "transferred along toEuclidean from the twin warranted at EllipticPdes.Sobolev.FullEllipticOp.weak_solution_L2_of_nonneg_zeroth_of_bounded to a divergence-form operator on a "
        "finite-dimensional real normed space; the bound has an existential constant; the cited source states it in coordinates, so the warrant "
        "sits at the coordinate declaration"
    ),
    "EllipticPdes.NormedDivForm.FullEllipticOp.garding": (
        "the theorem warranted at EllipticPdes.Sobolev.FullEllipticOp.garding, proved on a divergence-form operator on a "
        "finite-dimensional real normed space directly from the integral formula with the constants of the twin; the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.NormedDivForm.FullEllipticOp.fredholm_alternative_of_bounded_haar": (
        "transferred along toEuclidean from the twin warranted at EllipticPdes.Sobolev.FullEllipticOp.fredholm_alternative_of_bounded to a divergence-form operator on a "
        "finite-dimensional real normed space; the cited source states it in coordinates, so the warrant "
        "sits at the coordinate declaration"
    ),
    "EllipticPdes.NormedDivForm.FullEllipticOp.fredholm_unique_imp_exists_of_bounded_haar": (
        "transferred along toEuclidean from the twin warranted at EllipticPdes.Sobolev.FullEllipticOp.fredholm_alternative_of_bounded to a divergence-form operator on a "
        "finite-dimensional real normed space; the cited source states it in coordinates, so the warrant "
        "sits at the coordinate declaration"
    ),
    "EllipticPdes.NormedDivForm.FullEllipticOp.solvable_iff_orthogonal_transpose_of_bounded_haar": (
        "transferred along toEuclidean from the twin warranted at EllipticPdes.Sobolev.FullEllipticOp.solvable_iff_orthogonal_solSpaceStar to a divergence-form operator on a "
        "finite-dimensional real normed space; the cited source states it in coordinates, so the warrant "
        "sits at the coordinate declaration"
    ),
    "EllipticPdes.NormedDivForm.FullEllipticOp.notMem_sigmaSet_iff_solvable_of_bounded_haar": (
        "transferred along toEuclidean from the twin warranted at EllipticPdes.Sobolev.FullEllipticOp.existence_three_of_bounded to a divergence-form operator on a "
        "finite-dimensional real normed space; the cited source states it in coordinates, so the warrant "
        "sits at the coordinate declaration"
    ),
    "EllipticPdes.NormedDivForm.FullEllipticOp.existence_three_of_bounded_haar": (
        "transferred along toEuclidean from the twin warranted at EllipticPdes.Sobolev.FullEllipticOp.existence_three_of_bounded to a divergence-form operator on a "
        "finite-dimensional real normed space; the cited source states it in coordinates, so the warrant "
        "sits at the coordinate declaration"
    ),
    "EllipticPdes.NormedDivForm.FullEllipticOp.resolvent_bound_of_bounded_haar": (
        "transferred along toEuclidean from the twin warranted at EllipticPdes.Sobolev.FullEllipticOp.resolvent_bound_of_bounded to a divergence-form operator on a "
        "finite-dimensional real normed space; the cited source states it in coordinates, so the warrant "
        "sits at the coordinate declaration"
    ),
    "EllipticPdes.NormedDivForm.FullEllipticOp.symmetric_spectral_of_bounded_haar": (
        "transferred along toEuclidean from the twin warranted at EllipticPdes.Sobolev.symmetric_fullElliptic_spectral to a divergence-form operator on a "
        "finite-dimensional real normed space; the conclusion replaces Variational.solOp by an operator G on L2 characterised by its action on data, since W01 on a normed space has no inner product; the cited source states it in coordinates, so the warrant "
        "sits at the coordinate declaration"
    ),
    "EllipticPdes.NormedDivForm.FullEllipticOp.formOn_eq_integral": (
        "the integral formula for the form on W01 of a normed space; infrastructure with no source statement"
    ),
    "EllipticPdes.NormedDivForm.FullEllipticOp.formOn_transfer": (
        "the identity between the form on a normed space and the form of the transferred operator; infrastructure with no source statement"
    ),
    "EllipticPdes.NormedDivForm.FullEllipticOp.transfer_adjoint": (
        "symmetry of the coefficient is preserved by the transfer; infrastructure with no source statement"
    ),
    "EllipticPdes.W1p0.mapEquiv": (
        "the change of variables on W01 along a continuous linear equivalence; infrastructure with no source statement"
    ),
    "EllipticPdes.W1p0.toH01": (
        "the Riesz bridge between W01 of an inner product space and H01; infrastructure with no source statement"
    ),
    "EllipticPdes.NormedClassical.nondivOperator.weak_maximum_principle": (
        "transferred along toEuclidean from the inner-product twin of EllipticPdes.Classical.weak_maximum_principle to a non-divergence-form operator on a "
        "finite-dimensional real normed space with coefficient StrongDual E -> E; the cited source states it in coordinates, so the warrant "
        "sits at the coordinate statement"
    ),
    "EllipticPdes.NormedClassical.nondivOperator.weak_minimum_principle": (
        "transferred along toEuclidean from the inner-product twin of EllipticPdes.Classical.weak_minimum_principle to a non-divergence-form operator on a "
        "finite-dimensional real normed space with coefficient StrongDual E -> E; the cited source states it in coordinates, so the warrant "
        "sits at the coordinate statement"
    ),
    "EllipticPdes.NormedClassical.nondivOperator.weak_maximum_principle_of_nonneg": (
        "transferred along toEuclidean from the inner-product twin of EllipticPdes.Classical.weak_maximum_principle_of_nonneg to a non-divergence-form operator on a "
        "finite-dimensional real normed space with coefficient StrongDual E -> E; the cited source states it in coordinates, so the warrant "
        "sits at the coordinate statement"
    ),
    "EllipticPdes.NormedClassical.nondivOperator.weak_minimum_principle_of_nonneg": (
        "transferred along toEuclidean from the inner-product twin of EllipticPdes.Classical.weak_minimum_principle_of_nonneg to a non-divergence-form operator on a "
        "finite-dimensional real normed space with coefficient StrongDual E -> E; the cited source states it in coordinates, so the warrant "
        "sits at the coordinate statement"
    ),
    "EllipticPdes.NormedClassical.nondivOperator.comparison_principle": (
        "transferred along toEuclidean from the inner-product twin of EllipticPdes.Classical.comparison_principle to a non-divergence-form operator on a "
        "finite-dimensional real normed space with coefficient StrongDual E -> E; the cited source states it in coordinates, so the warrant "
        "sits at the coordinate statement"
    ),
    "EllipticPdes.NormedClassical.nondivOperator.dirichlet_unique": (
        "transferred along toEuclidean from the inner-product twin of EllipticPdes.Classical.dirichlet_unique to a non-divergence-form operator on a "
        "finite-dimensional real normed space with coefficient StrongDual E -> E; the cited source states it in coordinates, so the warrant "
        "sits at the coordinate statement"
    ),
    "EllipticPdes.NormedClassical.nondivOperator.abs_le_of_eq_zero": (
        "transferred along toEuclidean from the inner-product twin of EllipticPdes.Classical.abs_le_of_nondivOp_eq_zero to a non-divergence-form operator on a "
        "finite-dimensional real normed space with coefficient StrongDual E -> E; the cited source states it in coordinates, so the warrant "
        "sits at the coordinate statement"
    ),
    "EllipticPdes.NormedClassical.nondivOperator.not_isLocalMax_of_neg": (
        "transferred along toEuclidean from the inner-product twin of EllipticPdes.Classical.not_isLocalMax_of_nondivOp_neg to a non-divergence-form operator on a "
        "finite-dimensional real normed space with coefficient StrongDual E -> E; the cited source states it in coordinates, so the warrant "
        "sits at the coordinate statement, itself exempt"
    ),
    "EllipticPdes.NormedClassical.nondivOperator.strong_maximum_principle": (
        "transferred along toEuclidean from the inner-product twin of EllipticPdes.Classical.strong_maximum_principle to a non-divergence-form operator on a "
        "finite-dimensional real normed space with coefficient StrongDual E -> E; the cited source states it in coordinates, so the warrant "
        "sits at the coordinate statement"
    ),
    "EllipticPdes.NormedClassical.nondivOperator.strong_maximum_principle_of_nonneg": (
        "transferred along toEuclidean from the inner-product twin of EllipticPdes.Classical.strong_maximum_principle_of_nonneg to a non-divergence-form operator on a "
        "finite-dimensional real normed space with coefficient StrongDual E -> E; the cited source states it in coordinates, so the warrant "
        "sits at the coordinate statement"
    ),
    "EllipticPdes.NormedClassical.traceHessian_transfer": (
        "the identity between the normed trace tr(D^2 u o A) and the inner-product trace of the transferred data; infrastructure with no source statement"
    ),
    "EllipticPdes.NormedClassical.nondivOperator_transfer": (
        "the identity between the normed non-divergence operator and the inner-product operator of the transferred data; infrastructure with no source statement"
    ),
    "EllipticPdes.NormedClassical.isUniformlyElliptic_canonicalCoeff": (
        "an explicit uniformly elliptic coefficient on every finite-dimensional real normed space, recording that the hypothesis is satisfiable; no source statement"
    ),
    "EllipticPdes.NormedDivForm.FullEllipticOp.weak_maximum_principle_transport": (
        "transferred along toEuclidean from the twin warranted at EllipticPdes.Sobolev.weak_maximum_principle_transport to a "
        "divergence-form operator on a finite-dimensional real normed space with an additive Haar measure; the cited source "
        "states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.NormedDivForm.exists_mem_W1p0_posPart_sub_const": (
        "transferred along toEuclidean from EllipticPdes.H1Graph.exists_mem_H01_posPart_sub_const, the inner-product form of "
        "the theorem at EllipticPdes.Sobolev.exists_mem_H01_posPart_sub_const, to W_0^{1,2} of a finite-dimensional real "
        "normed space with an additive Haar measure; the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.NormedDivForm.FullEllipticOp.weak_maximum_principle": (
        "transferred along toEuclidean from the twin warranted at EllipticPdes.Sobolev.weak_maximum_principle to a divergence-form operator on a "
        "finite-dimensional real normed space, with the subsolution in the normed W^{1,2}(Omega) of W1pGraph.W12; the cited source states it in coordinates, so the warrant "
        "sits at the coordinate declaration"
    ),
    "EllipticPdes.W1pGraph.mem_W12_iff": (
        "W^{1,2}(Omega) on a normed space is the space of graphs satisfying the weak derivative identity; this is the definition, and no source states it as a theorem"
    ),
    "EllipticPdes.W1pGraph.isClosed_W12": (
        "W^{1,2}(Omega) on a normed space is closed in the graph space; infrastructure with no source statement"
    ),
    "EllipticPdes.W1pGraph.W1p0_le_W12": (
        "W_0^{1,2}(Omega) lies in W^{1,2}(Omega) on a normed space, by integration by parts against test functions; infrastructure with no source statement"
    ),
    "EllipticPdes.W1pGraph.mapEquiv": (
        "the change of variables on the graph space along a continuous linear equivalence; infrastructure with no source statement"
    ),
    "EllipticPdes.W1pGraph.mapL_mem_W12": (
        "the change of variables preserves W^{1,2}(Omega); infrastructure with no source statement"
    ),
    "EllipticPdes.W1pGraph.toH1Graph_mem_W12_iff": (
        "the Riesz bridge identifies W^{1,2}(Omega) of the graph space with H1Graph.W12 on an inner product space; infrastructure with no source statement"
    ),
    "EllipticPdes.NormedDivForm.graphTransfer_mem_W12": (
        "the graph transfer along toEuclidean sends W^{1,2}(Omega) into W^{1,2} of the image; infrastructure with no source statement"
    ),
    "EllipticPdes.NormedDivForm.FullEllipticOp.form_eq_integral": (
        "the integral formula for the form on the graph space of a normed space; infrastructure with no source statement"
    ),
    "EllipticPdes.NormedDivForm.FullEllipticOp.weak_maximum_principle_H01": (
        "transferred along toEuclidean from the twin warranted at EllipticPdes.Sobolev.weak_maximum_principle_H01 to a divergence-form operator on a "
        "finite-dimensional real normed space; the cited source states it in coordinates, so the warrant "
        "sits at the coordinate declaration"
    ),
    "EllipticPdes.NormedDivForm.FullEllipticOp.eq_zero_of_weakSolution_H01": (
        "transferred along toEuclidean from the twin warranted at EllipticPdes.Sobolev.eq_zero_of_weakSolution_H01 to a divergence-form operator on a "
        "finite-dimensional real normed space; the cited source states it in coordinates, so the warrant "
        "sits at the coordinate declaration"
    ),
    "EllipticPdes.H1Graph.mem_H01_of_hasCompactSupport": (
        "the theorem warranted at EllipticPdes.Sobolev.mem_H01_of_hasCompactSupport, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.H1Graph.exists_mem_H01_posPart_sub_const": (
        "the theorem warranted at EllipticPdes.Sobolev.exists_mem_H01_posPart_sub_const, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.H1Graph.exists_truncation_mem_H01": (
        "the theorem warranted at EllipticPdes.Sobolev.exists_truncation_mem_H01, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.H1Graph.exists_eLpNorm_le_of_mem_H01": (
        "the theorem warranted at EllipticPdes.Embedding.eLpNorm_le_of_mem_H01_of_isBounded, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.weak_maximum_principle": (
        "the theorem warranted at EllipticPdes.Sobolev.weak_maximum_principle, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.weak_maximum_principle_H01": (
        "the theorem warranted at EllipticPdes.Sobolev.weak_maximum_principle_H01, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.eq_zero_of_weakSolution_H01": (
        "the theorem warranted at EllipticPdes.Sobolev.eq_zero_of_weakSolution_H01, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.DivForm.FullEllipticOp.weak_maximum_principle_transport": (
        "the theorem warranted at EllipticPdes.Sobolev.weak_maximum_principle_transport, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.Classical.nondivOperator.weak_maximum_principle": (
        "the theorem warranted at EllipticPdes.Classical.weak_maximum_principle, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.Classical.nondivOperator.comparison_principle": (
        "the theorem warranted at EllipticPdes.Classical.comparison_principle, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.Campanato.Haar.campanato_holderOnWith": (
        "the theorem warranted at EllipticPdes.Campanato.campanato_holderOnWith, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.H1Graph.hneg_characterization": (
        "the theorem warranted at EllipticPdes.hneg_characterization, stated over a finite-dimensional real "
        "inner product space or normed space in place of EuclideanSpace R (Fin d); the cited "
        "source states it in coordinates, so the warrant sits at the coordinate declaration"
    ),
    "EllipticPdes.poisson_weak_solution": (
        "the Lax-Milgram theorem at the form of the Laplacian. Evans applies it to that form "
        "in the example opening 6.2.2 and numbers nothing there, and his 6.2.2 Theorem 3 is the "
        "shifted statement rather than this one; the general theorem is warranted at lax_milgram"
    ),
    "EllipticPdes.Classical.sum_mul_nonpos_of_posSemidef": (
        "the trace inequality for a positive semidefinite matrix against a negative semidefinite "
        "one. Evans proves it inside step 2 of the proof of 6.4.1 Theorem 1 by orthogonal "
        "diagonalisation, and Gilbarg and Trudinger assert it in the proof of Theorem 3.1; neither "
        "numbers it."
    ),
    "EllipticPdes.Classical.sndFDeriv_nonpos_of_isLocalMax": (
        "the Hessian of a C^2 function is negative semidefinite at an interior local maximum. "
        "Evans states it as display (1) opening §6.4 without a number, and Gilbarg and Trudinger "
        "use it in the proof of Theorem 3.1."
    ),
    "EllipticPdes.Sobolev.hasWeakGradOn_comp_affineBall": (
        "a weak gradient transported through the affine map of the unit ball onto a ball picks "
        "up the factor r. Evans performs the change of variables inside the proof of 5.8.1 "
        "Theorem 2, writing v(y) = u(x + r y) and reading Dv off without a lemma, so no "
        "transcribed statement matches it"
    ),
    "EllipticPdes.Extension.mem_W12_of_hasWeakGradOn": (
        "a class with an L^2 weak gradient, paired with it, lies in the graph space W12. It is "
        "the converse of the unpacking of that space's defining constraint and states nothing "
        "either text numbers; both define W^{1,2}(Omega) as the set of such classes"
    ),
    "EllipticPdes.ae_eq_of_forall_integral_smul_eq": (
        "two locally integrable functions with the same integral against every smooth test "
        "function of compact support agree almost everywhere. Evans uses it inside the proof of "
        "the uniqueness of weak derivatives in 5.2.1. Gilbarg and Trudinger assert that "
        "uniqueness in 7.3 without proof. Neither numbers a statement of it"
    ),
    "EllipticPdes.Regularity.weakSolution_ae_eq_of_contDiffOn": (
        "a weak solution whose representative is C^2 on an open set satisfies the equation there "
        "almost everywhere, by integration by parts and the fundamental lemma of the calculus of "
        "variations. Evans reads a smooth weak solution as a classical one in 6.1.2 and 6.3.1 "
        "without stating a lemma, and Gilbarg and Trudinger likewise, so no transcribed "
        "statement matches it"
    ),
    "EllipticPdes.Classical.not_isLocalMax_of_nondivOp_neg": (
        "a strict subsolution has no interior local maximum. Gilbarg and Trudinger prove it as "
        "the first step of 3.1 Theorem 3.1 and Evans as the first step of 6.4.1 Theorem 1, and "
        "neither states it as a result, so no transcribed statement matches it"
    ),
    "EllipticPdes.Classical.avoidance_principle": (
        "two ordered functions with ordered images under L either agree or are strictly "
        "ordered on a connected open set. It is the strong maximum principle of Gilbarg and "
        "Trudinger 3.2 Theorem 3.5 applied to the difference, which neither text states as a "
        "result, so no transcribed statement matches it"
    ),
    "EllipticPdes.Classical.eq_of_eq_of_fderiv_eq": (
        "two ordered functions with ordered images under L that touch with equal derivatives "
        "at a boundary point with an interior sphere agree. It is the Hopf lemma of Gilbarg and "
        "Trudinger 3.2 Lemma 3.4 applied to the difference, which neither text states as a "
        "result, so no transcribed statement matches it"
    ),
    "EllipticPdes.Extension.hasC1Boundary_ball": (
        "the unit ball has C^1 boundary in the sense of Evans C.1 and Gilbarg and Trudinger 6.2. Both texts "
        "define the notion and neither states a lemma that a ball satisfies it, so no transcribed "
        "statement matches it; it is the instance that shows the boundary hypothesis of every "
        "bounded-domain theorem here is inhabited"
    ),
    "EllipticPdes.Regularity.hasWeakGradOn_of_contDiffOn": (
        "the classical gradient of a C^1 function on an open set is a weak gradient there, by "
        "integration by parts against a test function of compact support. Both texts read a "
        "classical derivative as a weak one without stating a lemma, Evans in 5.2.1 after the "
        "definition of the weak derivative and Gilbarg and Trudinger in 7.3, so no transcribed statement matches it"
    ),
    "EllipticPdes.Embedding.ae_const_of_hasWeakGradOn_zero": (
        "a class with zero weak gradient on a preconnected open set is constant almost "
        "everywhere. Evans uses it in the proof of 5.8.1 Theorem 1 and refers it to Problem 11 "
        "of Chapter 5, which is an exercise and not a numbered statement, so no transcribed "
        "statement matches it"
    ),
    "EllipticPdes.Extension.tendsto_eLpNorm_translate_convolution_sub": (
        "a shifted mollification converges in L^p to the function it started from. Evans "
        "performs the shift and the mollification together inside the proof of 5.3.3 Theorem 3 "
        "and states no lemma for their composition, so no transcribed statement matches it"
    ),
    "EllipticPdes.Analysis.tendsto_eLpNorm_translate_sub": (
        "continuity of translation in L^p. Evans uses it inside the proof of 5.3.3 Theorem 3, "
        "where the shift into the domain must be small in the norm, and states no "
        "lemma; Brezis states it as Lemma 4.3, which is not transcribed. Mathlib has the two "
        "halves, translation as an L^p isometry and density of the continuous compactly "
        "supported functions, and not the statement"
    ),
    "EllipticPdes.Extension.hasWeakGradOn_comp_translate": (
        "the change of variables for a weak gradient under a translation. Evans shifts the "
        "function into the domain in the proof of 5.3.3 Theorem 3 and reads the shifted "
        "derivative off without stating a lemma, so no transcribed statement matches it. It is "
        "the second of the two rigid motions the extension operator runs on, beside "
        "hasWeakGradOn_comp_reflect"
    ),
    "EllipticPdes.Extension.hasWeakGradOn_comp_reflect": (
        "the change of variables for a weak gradient under a coordinate reflection. Evans "
        "5.4 Theorem 1 reflects a C^1 function across the flat boundary of a half-ball and "
        "computes with classical derivatives throughout, stating no lemma about weak ones, so "
        "no transcribed statement matches it. It is the first step of the extension operator "
        "and is stated for an arbitrary set, since the boundary charts of that construction "
        "reflect across the image of a hyperplane"
    ),
    "EllipticPdes.Extension.eLpNorm_chartExt_le": (
        "the local half of clause (iii) of Evans 5.4 Theorem 1 for the class itself: the "
        "extension across one C^1 chart is bounded by twice the seminorm over the region above "
        "the graph, both shears preserving measure and the reflection doubling. Evans states "
        "the bound for the assembled operator over the whole domain and proves the local pieces "
        "inline, so no transcribed statement matches a single chart"
    ),
    "EllipticPdes.Extension.eLpNorm_chartExtGrad_le": (
        "the same clause for the gradient: componentwise, twice the seminorm of the matching "
        "component plus four times the chart's gradient bound against the normal one. The three "
        "maps each contribute, the shear costing the chart's bound against the normal component, "
        "the reflection doubling, and the inverse shear costing the bound once more. Evans "
        "states no local bound of this shape"
    ),
    "EllipticPdes.Extension.hasWeakGradOn_chartExt": (
        "the local half of the extension operator: a class with a weak gradient above the graph "
        "of a C^1 chart extends across that graph, the extension being the flattened class "
        "reflected across the interface and returned through the inverse chart. Evans 5.4 "
        "Theorem 1 performs the straightening and the reflection inside one proof and states no "
        "lemma for the composite, and it works throughout with a function smooth up to the "
        "boundary, reaching W^{1,p} by density, so no transcribed statement matches a weak "
        "gradient. exists_extension_bound patches the local pieces over a finite cover of the "
        "boundary, which is the remaining step of that theorem"
    ),
    "EllipticPdes.Extension.exists_extension_subset": (
        "clauses (i) and (ii) of Evans 5.4 Theorem 1 together: the extension agrees with the class "
        "on the domain and is supported inside any open set the closure of the domain sits in. "
        "Evans asserts (ii) in one sentence of the gluing step; this reaches it by multiplying "
        "by a cutoff equal to one on the domain. exists_extension_subset_bound adds clause (iii), the norm bound. Neither builds the "
        "operator as a bounded linear map, so each statement is an existence with an estimate"
    ),
    "EllipticPdes.Extension.exists_extension": (
        "the gluing step of the proof of Evans 5.4 Theorem 1, the sum of the local extensions against a partition of "
        "unity, which extends the class across the whole boundary and agrees with it on the "
        "domain. That is clause (i) of the theorem together with the existence of the extension's "
        "weak gradient; exists_extension_subset states clause (ii) on the support and "
        "exists_extension_bound clause (iii) on the norm. Steps of a proof are not "
        "transcribed statements, so no locator matches"
    ),
    "EllipticPdes.Extension.exists_localExtension_bound": (
        "the local half of clause (iii) of Evans 5.4 Theorem 1, at every exponent p >= 1: near a "
        "boundary point the extension is bounded by the class and its gradient over the "
        "domain, with a constant reading off the chart alone. Evans 5.4 Theorem 1 "
        "proves the local bound inside the proof of the assembled operator and states no "
        "lemma for a single chart, so no transcribed statement matches it"
    ),
    "EllipticPdes.Extension.exists_localExtension": (
        "the local step of the proof of Evans 5.4 Theorem 1: near a boundary point the class extends across the "
        "boundary, agreeing with the original on the part of the domain the neighbourhood meets. "
        "That is a step of a proof and no numbered statement, so no transcribed statement matches "
        "it. Evans runs the step on a function smooth up to the boundary and reads the chain rule "
        "off it; every step here is a weak gradient"
    ),
    "EllipticPdes.Extension.nonempty_boundaryPartition": (
        "the cover and the partition of unity that the gluing step of the proof of Evans 5.4 "
        "Theorem 1 glues with, bundled. Evans takes the partition for granted in one clause of "
        "that step and states no "
        "lemma for it, so no transcribed statement matches it. Mathlib proves the partition for "
        "a manifold; a normed space is one over itself, and the smoothness of each piece is read "
        "back as ContDiff so that nothing downstream meets a manifold"
    ),
    "EllipticPdes.Extension.exists_finite_chart_cover": (
        "the finite subcover of the boundary that opens the gluing step of the proof of Evans 5.4 "
        "Theorem 1, where he writes that the boundary being compact there are finitely many points whose "
        "neighbourhoods cover it. That is a step of a proof rather than a statement of its own, "
        "so no transcribed statement matches it. The dimension is asked to be positive, since a "
        "chart names a direction for its graph and dimension zero has none"
    ),
    "EllipticPdes.Extension.hasWeakGradOn_comp_linearIsometry": (
        "the change of variables for a weak gradient under the relabelling and reorientation of "
        "the coordinate axes, which Evans C.1 asks for in the definition of a C^1 boundary and "
        "which every chart of that definition begins with. Both texts change the axes without "
        "comment and state no lemma about what it does to a weak gradient, so no transcribed "
        "statement matches it. It generalises hasWeakGradOn_comp_reflect, whose sum has a single "
        "term and a sign"
    ),
    "EllipticPdes.Extension.hasWeakGradOn_comp_shear": (
        "the change of variables for a weak gradient under the shear that flattens a C^1 "
        "boundary. Evans 5.4 Theorem 1 straightens the boundary near a boundary point and works "
        "with the straightened function from there on, stating no lemma about the weak gradient "
        "of a composition with the chart, so no transcribed statement matches it. It is the third "
        "of the three maps the extension operator runs on, beside hasWeakGradOn_comp_reflect and "
        "hasWeakGradOn_comp_translate, and the only one whose derivative is not an isometry"
    ),
    "EllipticPdes.Extension.partialD_comp_shear": (
        "the chain rule for a partial derivative under the shear that flattens a C^1 boundary, "
        "which is the classical computation Evans performs inline in the proof of 5.4 Theorem 1 "
        "and states as no lemma of its own"
    ),
    "EllipticPdes.Extension.partialD_comp_reflect": (
        "the chain rule for a partial derivative under a coordinate reflection, which is the "
        "classical computation Evans performs inline in the proof of 5.4 Theorem 1 and states "
        "as no lemma of its own"
    ),
    "EllipticPdes.Regularity.caccioppoli": (
        "states a first-derivative Caccioppoli estimate, which Evans proves "
        "inside 6.3.1 Theorem 1 rather than stating as a numbered result; "
        "Gilbarg and Trudinger Theorem 8.8 is the match and is not transcribed. "
        "The De Giorgi form, for a non-negative subsolution with no datum, "
        "is a different lemma"
    ),
    "EllipticPdes.Poincare.poincare_domain": (
        "the averaging step over an arbitrary family, with no gradient and no "
        "geometry, so there is nothing to cite; poincare_H01_of_bounded is the "
        "Poincare inequality and is bound in the adduce lock"
    ),
    "EllipticPdes.Poincare.poincare_oneDim": (
        "the one-dimensional inequality on an interval, for u continuously "
        "differentiable with u a = 0 at the left endpoint alone, and with the "
        "explicit constant (b - a)^2 / 2. Evans 5.6.1 Theorem 3 is the "
        "W_0^{1,p} statement, which in one dimension asks u to vanish at both "
        "ends and names no constant, and 5.8.1 Theorems 1 and 2 subtract the "
        "mean over a connected C^1 domain or over a ball. The manuscript "
        "records this lemma as the one new analytic ingredient of the Poincare "
        "chain and prepares it for Mathlib, so no transcribed statement "
        "matches it"
    ),
    "EllipticPdes.Poincare.poincare_H01": (
        "the density step alone, carrying an abstract constant C from the test "
        "functions to their closure in H_0^1(Omega), with no geometry and no "
        "bound on C. Evans performs the corresponding passage inside the proof "
        "of 5.6.1 Theorem 3, by approximating u in W_0^{1,p}(U) with "
        "C_c^infty(U) functions, and states no separate lemma; "
        "poincare_H01_euclBox and poincare_H01_of_bounded are the inequality "
        "itself and carry the warrants"
    ),
    "EllipticPdes.Embedding.hasFDerivAt_of_continuousOn_hasWeakGradOn": (
        "a continuous function with a continuous weak gradient is Frechet "
        "differentiable with that gradient. Evans performs the passage inside "
        "the proof of 5.6.3 Theorem 6, where a weak derivative with a "
        "continuous representative is read as a classical one, and states no "
        "separate lemma, so no transcribed statement matches it"
    ),
    "EllipticPdes.Regularity.exists_gradClosed_of_hasIteratedWeakDerivOn": (
        "bookkeeping with no analytic content of its own: higher interior "
        "regularity is proved order by order, so the weak derivatives arrive "
        "as one family per order with nothing relating them, and this "
        "assembles them into a single family closed under differentiation, by "
        "uniqueness of the weak gradient on a ball. Evans carries D^alpha u as "
        "one symbol throughout and never faces the question"
    ),
    "EllipticPdes.Regularity.exists_gradClosed_of_hasIteratedWeakDerivOn_le": (
        "the same bookkeeping at a bounded order, where the whole supply is "
        "one family and nothing has to be reconciled, so it is a restatement "
        "of HasIteratedWeakDerivOn on a ball rather than a result. Evans "
        "carries D^alpha u as one symbol throughout and never faces the "
        "question"
    ),
    "EllipticPdes.Regularity.exists_localOp": (
        "builds a FullEllipticOp with global bounded-measurable coefficients out of one smooth "
        "and uniformly elliptic on an open set alone, agreeing with it on a neighbourhood of a "
        "given compact set. Evans passes from smooth coefficients on the region to the interior "
        "estimate's bounded-measurable hypotheses without stating a lemma, treating the smooth "
        "case as an instance of the bounded one throughout Theorem 3; no transcribed statement "
        "matches the localisation itself"
    ),
    "EllipticPdes.Regularity.datum_hyp": (
        "discharges the datum hypothesis of interior_smooth for a smooth compactly supported "
        "function, whose classical iterated partials already are its weak derivatives at every "
        "order, uniformly bounded because the family up to any order is finite. Evans reads a "
        "smooth datum as meeting every weak-derivative hypothesis without comment, so no "
        "transcribed statement matches this bridge on its own"
    ),
    "EllipticPdes.Regularity.localise": (
        "the localisation step of Evans §6.3.1, Theorem 3: a local weak solution of the equation "
        "with coefficients and datum smooth on an open set U, near a compact K subset of U, is a "
        "local weak solution on a smaller open set of an equation with the global "
        "bounded-measurable coefficients exists_localOp supplies and a smooth compactly "
        "supported datum. Evans performs this passage inline, cutting the smooth data off with a "
        "test function equal to one near the compact set of interest, and states no lemma for "
        "it separately from the theorem it prepares; interior_smooth and interior_smooth_global "
        "carry the numbered conclusion this step localises the hypotheses of"
    ),
    "EllipticPdes.Regularity.cutoffMul_mem_H01_of_mem_W12": (
        "the admissibility of eta u in H_0^1(Omega) for u in H^1(Omega) and a smooth cutoff "
        "eta compactly supported in the open set Omega. Evans uses it without comment "
        "whenever a cutoff multiplies an H^1 function in the proof of 6.3.1 Theorem 1, and no "
        "transcribed statement matches it as a lemma"
    ),
    "EllipticPdes.Regularity.IsLocalWeakSolution.weakForm": (
        "extends the local weak formulation from test functions to every v in H_0^1(Omega) by "
        "density of the test graphs. Evans states the weak formulation against H_0^1 "
        "directly, so this is the identity between two readings of one definition and no "
        "transcribed statement matches it"
    ),
    "EllipticPdes.Regularity.isLocalWeakSolution_iff_localWeakSol": (
        "identifies the ambient local weak formulation with the plain-integral one on "
        "representatives agreeing almost everywhere. It is bookkeeping between two encodings "
        "of the definition of a weak solution in 6.1.2 and matches no transcribed statement"
    ),
    "EllipticPdes.Regularity.reduction_weakForm": (
        "the equation solved by the cutoff eta u of a weak solution u in H^1(Omega), whose "
        "datum is eta f together with the commutator terms of the cutoff against the "
        "coefficients. Evans computes the same commutator inline in step 1 of the proof of "
        "6.3.1 Theorem 1 and states no lemma for it"
    ),
    "EllipticPdes.Regularity.exists_reductionDatum": (
        "the datum of the cutoff equation for eta u at order k, with its k weak derivatives "
        "and their bound, assembled from pieces each a cutoff against a W^{k,infinity} "
        "coefficient against a coordinate of u. Evans reads the H^m bound of the "
        "corresponding datum off the inductive hypothesis inline in step 2 of the proof of "
        "6.3.1 Theorem 2 and states no lemma for it"
    ),
    "EllipticPdes.Regularity.exists_collarFamily_of_weakDerivOn": (
        "identifies the first entries of an inductive family of weak derivatives on a compact "
        "set with the gradient of the solution, where a cutoff is identically one, from a "
        "weak derivative on the compact set alone. Evans writes D^alpha u as one symbol and "
        "never separates two representatives of it, so no transcribed statement matches this "
        "identification"
    ),
    "EllipticPdes.Regularity.isLocalWeakSolution_of_localWeakSol": (
        "builds the ambient element of W12 Omega from square-integrable representatives of a "
        "function and its weak gradient satisfying the plain weak formulation. It is the "
        "identification of u in H^1(U) with the pair (u, Du) that Evans makes by definition "
        "in 5.2.2, and no transcribed statement matches it"
    ),
    "EllipticPdes.Regularity.caccioppoli_W12": (
        "the first-derivative Caccioppoli estimate of caccioppoli for a weak solution in "
        "H^1(Omega) with no boundary condition. Evans proves it inside 6.3.1 Theorem 1, in "
        "the display before (8), without stating it as a numbered result, and Gilbarg and "
        "Trudinger Theorem 8.8 is the match and is not transcribed"
    ),
    "EllipticPdes.Embedding.not_isCompactOperator_critEmb": (
        "the sharpness of the range in 5.7 Theorem 1. Evans states compactness "
        "for q < p* and says nothing of the endpoint, and the scaling family "
        "that rules it out is a standard dilation example, which no "
        "transcribed source states, so no transcribed statement matches it. The "
        "compactness it complements is warranted at rellichEmbL_isCompact_of_lt"
    ),
    "EllipticPdes.Embedding.eLpNorm_weakSolution_le": (
        "the composition of 5.6.1 Theorem 3 with the a priori bound of 6.2.2 "
        "Theorem 3: the solution's L^q seminorm bounded by the L^2 norm of "
        "the datum, for every q up to the critical exponent. Evans states "
        "each factor and draws no such conclusion for the solution, so no "
        "transcribed statement matches it. The two factors are warranted at "
        "eLpNorm_le_of_mem_H01_of_isBounded and at "
        "weak_solution_L2_of_nonneg_zeroth_of_bounded"
    ),
    "EllipticPdes.Regularity.interior_holder_of_weakSolution": (
        "the finite-order form of the composition Evans performs inside the "
        "proof of 6.3.1 Theorem 3: higher interior regularity supplies the "
        "weak derivatives and 5.6.3 Theorem 6 clause (ii) converts them. His "
        "numbered statement is the C^infty one, under coefficients and datum "
        "of every order, which interior_smooth formalises; at finite order he "
        "draws no separate conclusion and keeps no Holder exponent, so no "
        "transcribed statement matches it. The two factors are warranted at "
        "higher_interior_regularity and exists_contDiffOn_holder_ball"
    ),
    "EllipticPdes.Campanato.campanatoOn_of_holderOnWith": (
        "the converse half of the Campanato characterisation; Fernandez-Real "
        "and Ros-Oton record only the space equality, attributed to Janson, "
        "Taibleson and Weiss, which is not transcribed, so no transcribed "
        "statement matches the direction this declaration proves"
    ),
    "EllipticPdes.Sobolev.exists_higher_eigenpair": (
        "obtains a later eigenpair by minimising the Rayleigh quotient over "
        "the part of the unit sphere orthogonal to a finite family of "
        "eigenfunctions. Evans reaches the later eigenvalues only through the "
        "spectral theorem for the compact self-adjoint solution operator, "
        "6.5.1 Theorem 1, and states no theorem that a constrained minimum is "
        "an eigenpair; the ordering appears as a Remark after 6.5.1 Theorem 2 "
        "rather than as a statement, and Courant's min-max is in neither "
        "transcribed source, so no transcribed statement matches it. The "
        "unconstrained case is warranted at exists_principal_eigenpair"
    ),
    "EllipticPdes.Analysis.hasDerivAt_integral_abs_rpow": (
        "differentiation under the integral sign for the L^q functional, a "
        "step Evans takes inside the proof of 8.4.1 Theorem 2 and states as "
        "no numbered result; the dominated convergence he cites is 'the "
        "dominated convergence theorem' of Appendix E.3, which is not "
        "transcribed. The theorem it serves is warranted at "
        "euler_lagrange_of_norm_min"
    ),
    "EllipticPdes.Sobolev.dirichlet_poincare_sharp": (
        "reads the principal eigenvalue as the optimal constant in the "
        "Poincare inequality. Evans records 0 < lambda_1 in the definition "
        "preceding 6.5.1 Theorem 2 and never states it as a Poincare "
        "constant, and the transcribed Poincare inequalities, 5.6.1 Theorem 3 "
        "and 5.8.1 Theorems 1 and 2, name no constant at all, so no "
        "transcribed statement matches it. The variational principle it reads "
        "is warranted at exists_principal_eigenpair"
    ),
    "EllipticPdes.Analysis.lpDualMap_apply": (
        "the evaluation formula of the map whose bijectivity is the duality of L^p "
        "that Gilbarg and Trudinger §7.1 (p. 146) recall without proof"
    ),
}

# A statement locator names one statement, never a whole section. Four forms
# name one, and a bare section number names none of them:
#
#   §6.3.1 Thm 1                  a numbered result inside a numbered section
#   §7.11 Lemma 7.23              a result numbered by chapter inside a numbered section
#   §1.1 Thm (Sobolev inequality) a named result in a section that numbers none
#   App. A (H3)                   a labelled property in a lettered appendix
#
# The chapter-numbered form arrived with Gilbarg and Trudinger, who number every
# result by chapter. The named and lettered forms arrived with the Fernandez-Real and Ros-Oton text,
# which numbers its appendix properties (H1) to (H8) and leaves several chapter
# theorems unnumbered. Restricting the rule to the first form would have forced
# a warrant for either to cite the enclosing section, which is the failure this
# script exists to prevent.
_MARKER = r"Thm|Theorem|Lem|Lemma|Cor|Corollary|Def|Definition|Rmk|Remark|Prop|Proposition"
STATEMENT_LOCATOR = re.compile(
    rf"""^(?:
          §?\s*(?:\d+|[IVX]+)(?:\.\d+)*\s+(?:{_MARKER})\s*(?:(?:\d+|[IVX]+)(?:\.\d+)*|\([^)]+\))
        | (?:App\.?|Appendix)\s*[A-Z]\s*\([^)]+\)
      )$""",
    re.IGNORECASE | re.VERBOSE,
)


def audited_declarations(path: Path) -> list[str]:
    """Every declaration `assert_classical_axioms` lists in AxiomAudit.lean, in file order."""
    text = path.read_text(encoding="utf-8")
    return re.findall(r"^  (EllipticPdes\.\S+)$", text, re.MULTILINE)


def pending_declarations(path: Path) -> list[str]:
    """Read the names explicitly awaiting statement-level review."""
    return [s for line in path.read_text(encoding="utf-8").splitlines()
            if (s := line.strip()) and not s.startswith("#")]


def check(
    audited: list[str], warrants: list[dict], exempt: dict, pending: tuple[str, ...] = (),
) -> list[str]:
    """Every way the manifest and AxiomAudit.lean can disagree, as failure lines."""
    warranted = {w["decl"] for w in warrants}
    failures: list[str] = []

    pending_names = set(pending)
    if len(pending_names) != len(pending):
        failures.append("duplicate entries in pending literature review")
    for decl in sorted(pending_names - set(audited)):
        failures.append(f"{decl} is pending but AxiomAudit.lean does not audit it")
    for decl in sorted(pending_names & (warranted | set(exempt))):
        failures.append(f"{decl} has a warrant or exemption; remove it from pending review")

    for decl in audited:
        if decl not in warranted and decl not in exempt and decl not in pending_names:
            failures.append(
                f"{decl} is audited but carries no warrant and is not exempt"
            )

    for decl in sorted(d for d in exempt if d not in audited):
        failures.append(f"{decl} is exempt but AxiomAudit.lean no longer audits it")

    for decl in sorted(warranted & set(exempt)):
        failures.append(f"{decl} is both warranted and exempt; drop the exemption")

    for decl in sorted(d for d in warranted if d not in audited):
        failures.append(
            f"{decl} carries a warrant but AxiomAudit.lean does not audit it"
        )

    for w in warrants:
        if not STATEMENT_LOCATOR.match(w["locator"]):
            failures.append(
                f"{w['decl']} cites {w['locator']!r}, which names a section "
                f"rather than a statement"
            )

    return failures


def main() -> int:
    for path in (AUDIT, MANIFEST, PENDING):
        if not path.exists():
            print(f"missing {path}", file=sys.stderr)
            return 2

    audited = audited_declarations(AUDIT)
    if not audited:
        print(f"no audited declarations found in {AUDIT}", file=sys.stderr)
        return 2

    warrants = json.loads(MANIFEST.read_text(encoding="utf-8")).get("warrants", [])
    pending = tuple(pending_declarations(PENDING))
    failures = check(audited, warrants, EXEMPT, pending)

    for failure in failures:
        print(f"  FAIL  {failure}")

    warranted = {w["decl"] for w in warrants}
    exempt_count = len([d for d in audited if d in EXEMPT])
    pending_names = set(pending)
    uncovered = sum(d not in warranted and d not in EXEMPT and d not in pending_names for d in audited)
    print(
        f"\n{len(audited)} audit entries: "
        f"{sum(d in warranted for d in audited)} warranted, "
        f"{exempt_count} exempt, {len(pending_names)} pending literature review, {uncovered} uncovered"
    )

    if failures:
        print(f"{len(failures)} failure(s)")
        return 1

    print("covered")
    return 0


if __name__ == "__main__":
    sys.exit(main())
