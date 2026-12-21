# proofsense warrants

This [proofsense](https://github.com/alejandro-soto-franco/proofsense) manifest
pairs this development's audited results with the literature statements they
cite. A claim of the form "this formalises Evans Theorem N" is then checkable.
The warrants cite Evans for the existence, Fredholm, spectral and
interior-regularity chain and Fernández-Real and Ros-Oton for Campanato's
characterisation of Hölder continuity. Those of `EllipticPdes.Monotone` cite
Brezis for the weak compactness, direct-method and Lax–Milgram results and
Ferreira, Gomes and Üçer for Theorem 2.16 and Remark 2.17.

proofsense supplies the formal verdict: it judges a Lean declaration against the
literature statement it cites and returns a relation, a trust rung and any
defect. adduce keeps the literature-claim side: citations, the bibliography and
overlapping-claim detection.

## Running it

```
ANTHROPIC_API_KEY=... proofsense check proofsense/manifest.json
```

The source it reads is the gitignored
`latex/litreview/sources/transcribed-mineru/`: the transcriptions are of
copyrighted textbooks and stay on the
machine that made them. A clone without them cannot run this, by design.

As of 2026-08-01 the installed binary does not run this manifest. Two blockers
stop it ahead of any warrant in this file and neither is evidence about the
warrants themselves:

- `proofsense check` requires `ANTHROPIC_API_KEY` and fails with
  `ANTHROPIC_API_KEY is not set; required for LlmEntailment` before reading a
  source.
- - `proofsense check --stub` skips the judge and fails on the pre-existing
  Evans entry with a `parsing content_list JSON` error at line 2 column 1. The
  binary expects a MinerU `content_list.json` where the manifest supplies a
  Markdown transcription and no `.json` file exists in the corpus.

The binary also exposes only `check` and has no `resolve` subcommand. Its
`check` spawns `lake exe proofsense-lean`, a target this lakefile does not
declare.
So no warrant in this manifest has been machine-checked end to end. CI enforces
`verify/proofsense_coverage.py`. That script checks that every declaration whose
axioms `lean/AxiomAudit.lean` pins has a warrant or a recorded exemption and
that no locator names a bare section. It passes.

## Locators naming theorems

A locator naming a section resolves to every theorem under that heading. The
declaration is then asked to entail all of them and the judge almost always
answers false. Measured across the nine warrants of the 2026-07-22 audit,
section granularity hands the judge 88,249 characters, 11.6 times the 7,617 that
statement granularity hands it. Section 6.3.1 alone has three theorems over
12,555 characters, of which `interior_H2_estimate` formalises one, at 1,304.

Every warrant here therefore names its theorem: `§6.3.1 Thm 1` in place of
`§6.3.1` and `App. A (H3)` in place of the whole Hölder-space appendix.
`verify/proofsense_coverage.py` enforces this and admits three forms: a numbered
result in a numbered section, a named result in a section that numbers none
(`§1.1 Thm (Sobolev inequality)`) and a labelled appendix property
(`App. A (H3)`). A bare section or a bare appendix fails.

## Coverage

`verify/proofsense_coverage.py` prints the current count: every declaration pinned in
`lean/AxiomAudit.lean` has a warrant or an entry in its `EXEMPT` table with a reason. The
original exemptions and their reasons:

| Declaration | State |
|---|---|
| `EllipticPdes.Regularity.caccioppoli` | No transcribed target. It states a first-derivative Caccioppoli estimate that Evans proves inside §6.3.1 Theorem 1 and does not state as a numbered result. Gilbarg and Trudinger Theorem 8.8 is the statement it matches and the transcribed corpus omits that text. |
| `EllipticPdes.Poincare.poincare_domain` | Nothing to cite. It is the averaging step: it takes `n` bounds over an arbitrary family and returns their average with no gradient and no geometry. `poincare_H01_of_bounded` is the Poincaré inequality and is bound in `latex/.adduce/formalization.lock.toml`. |
| `EllipticPdes.Poincare.poincare_oneDim` | No transcribed target. It is the interval inequality `∫_a^b u² ≤ (b-a)²/2 ∫_a^b (u')²` for `u` continuously differentiable with `u(a) = 0` at the left endpoint alone. Evans §5.6.1 Theorem 3 is the `W_0^{1,p}` statement and in one dimension it asks `u` to vanish at both ends and names no constant. Theorems 1 and 2 of §5.8.1 subtract the mean over a connected `C¹` domain or over a ball. The manuscript records this lemma as the one new analytic ingredient of the Poincaré chain and prepares it for Mathlib. |
| `EllipticPdes.Poincare.poincare_H01` | Nothing to cite. It is the density step alone: it takes an abstract constant `C` from the test functions to their closure in `H₀¹(Ω)` with no geometry and no bound on `C`. Evans performs the corresponding passage inside the proof of §5.6.1 Theorem 3 by approximating `u ∈ W_0^{1,p}(U)` with `C_c^∞(U)` functions and states no separate lemma. |
| `EllipticPdes.Embedding.hasFDerivAt_of_continuousOn_hasWeakGradOn` | No statement to name. It reads a continuous weak gradient as a classical derivative. Evans performs the passage inside the proof of §5.6.3 Theorem 6, where a weak derivative with a continuous representative is treated as a classical one, and states no separate lemma. |
| `EllipticPdes.Regularity.exists_gradClosed_of_hasIteratedWeakDerivOn` | Nothing to cite. Since higher interior regularity is proved order by order, the weak derivatives arrive as one family per order with nothing relating them. The declaration assembles them into a single family closed under differentiation by uniqueness of the weak gradient on a ball. Evans writes `D^α u` as one symbol throughout and never faces the question. |
| `EllipticPdes.Campanato.campanatoOn_of_holderOnWith` | No statement to name. It is the converse of property (H3). Fernández-Real and Ros-Oton record that converse only as the space equality `L^{p,β} = C^{k,α}` in the remark following (H8), attributed to Janson, Taibleson and Weiss and proved there. The transcribed corpus omits that source. |

The first two were findings of the 2026-07-22 warrant audit
(`docs/review/2026-07-22-warrant-audit.md`). Neither was ever a live
misattribution in the manuscript: `caccioppoli` is cited nowhere in
`latex/manuscript` and the adduce lock binds `poincare_H01_of_bounded`. The
audit judged the declarations against sections they had been pointed at during
that run.

### General statements

The general theorems of the library, stated over a finite-dimensional real inner product space
or normed space in place of `EuclideanSpace ℝ (Fin d)` (the `EllipticPdes.DivForm`,
`EllipticPdes.H1Graph`, `EllipticPdes.Classical.nondivOperator` and
`EllipticPdes.Campanato.Haar` declarations and the slab Poincaré inequality),
are exempt as a class. Each states the theorem of a coordinate declaration that
has the warrant. Since the cited sources state those theorems in coordinates, a
warrant at the general declaration would assert a statement the source does not
make. `EXEMPT` names the coordinate declaration
for each.

## Known divergence

`poisson_weak_solution` cites Evans §6.2.2 Theorem 3, the First Existence
Theorem. For the general operator `L` it states that there is `γ ≥ 0` such that
for every `μ ≥ γ` and every `f ∈ L²(U)` the problem `Lu + μu = f` has a unique
weak solution. The declaration proves Lax-Milgram existence for
`laplaceBilin`, the pure Dirichlet form `B[u,v] = ∑ᵢ ⟪∂ᵢu, ∂ᵢv⟫` that has no
drift, no zeroth-order term and no shift `μ`. It takes the Poincaré bound as a
hypothesis and does not derive coercivity from Gårding. The declaration admits
any continuous functional on `H₀¹` where Evans takes `f ∈ L²` and so is more
general in the datum. In the operator it is narrower, although generality in the
operator is what the cited theorem provides. The general-operator statements are
`weak_solution_L2_of_nonneg_zeroth_of_bounded` and `existence_three_of_bounded`.
This pairing was the weakest of the four the 2026-07-22 audit let stand, at
confidence 0.70. The audit judged it at section granularity.

`interior_H2_estimate` quantifies `u` over `H01 Ω`. Since Evans §6.3.1 Theorem 1
requires only `u ∈ H¹(U)` and its Remark (i) says `u ∈ H¹₀(U)` is not required,
the declaration is a special case of the theorem it cites. The drift work of
2026-07-22 closed the other two grounds the audit raised and this one remains.

The warrant claims `formalises`, the stricter reading and the one the manuscript
makes, where `follows_from` is the weaker. A run should report the divergence,
since recording the weaker claim to obtain a pass would hide a known difference.

`interior_holder_estimate` and `interior_holder_estimate_one` both cite Evans
§5.6.3 Theorem 6, whose case (ii) at `k = 2, p = 2, n = 3` and at
`k = 1, p = 2, n = 1` gives Hölder exponent `1/2` in each case. Two differences
stand. Where Evans states the theorem on a bounded open set with `C¹` boundary
and concludes on the closure, both declarations are interior and are stated on a
ball whose closure of the larger radius lies in the domain. Where Evans bounds
the Hölder norm by `‖u‖_{W^{k,p}}`, both declarations bound it by `‖f‖ + ‖u‖`
after applying the interior `H²` estimate to reach the `W^{2,2}` norm. Both
differences narrow the claim and neither weakens it.

`spectrum_compact_operator` is cited in the manuscript to Brezis, *Functional
Analysis, Sobolev Spaces and Partial Differential Equations*, §6.3. The
transcribed corpus omits Brezis. Evans states the same theorem as Appendix D
Theorem 6. Its third clause is read as the disjunction that the nonzero spectrum
is finite or
a sequence tending to zero, where the declaration states countability together
with finiteness above every `δ > 0`. The warrant therefore names Evans where
the manuscript names Brezis. The divergence lies between the two texts and the
declaration states what Evans Appendix D Theorem 6 states.

Since Appendix D numbers its theorems 1 to 7 straight through §D.1 to §D.6,
`App. D (Thm 6)` names one statement. Appendix B labels the inequalities of §B.2
by name and gives them no numbers. There `App. B (Hölder's inequality)` names
the `p`-`q` conjugate-exponent inequality of item (e), a different statement
from the general Hölder inequality of item (g).

The three Poincaré warrants all cite Evans §5.6.1 Theorem 3. That theorem
restricts to `1 ≤ p < n` and so needs the hypothesis `n > 2` at `p = 2`. The
declarations
hold in every dimension, since the box route through the one-dimensional
inequality and Fubini replaces the Gagliardo-Nirenberg-Sobolev route. The
constant it yields is `C_P = L/√(2n)` in place of the sharp one. Evans exhibits
no constant at all.

`exists_eLpNorm_six_le` cites the Sobolev inequality of Fernández-Real and
Ros-Oton §1.1 in place of Evans §5.6.1, because the declaration is stated at the
`Lᵖ`-seminorm level on a pair of nested balls and that is closer to the
Fernández-Real form.

## Monotone-operator results

Eleven declarations of `EllipticPdes.Monotone` have warrants, each with a
recorded divergence. Eight cite Brezis.
`isClosed_toWeakSpace_of_convex` and `isCompact_toWeakSpace_closedBall` state
one direction of the equivalences in Theorems 3.7 (Mazur) and 3.17 (Kakutani).
`isCompact_toWeakSpace_of_bounded_convex_closed` states Corollary 3.22. Every
Brezis statement takes a Banach space where the declarations take a real normed
space and state reflexivity as the predicate `IsReflexive`. The two
direct-method
declarations state Corollary 3.23 for a real-valued function, where the source
allows values in `(-∞, +∞]`. `laxMilgram_symm_of_potential` assumes symmetry and
states clause (17) alone, although Corollary 5.8 asks symmetry only for its
clause (18).
`bijective_of_strictlyMonotone` states Theorem 5.16 with hemicontinuity in place
of continuity. `laxMilgram_of_reflexive` states clause (17) of Corollary 5.8
on a reflexive Banach space with no symmetry.

Three cite Ferreira, Gomes and Üçer. `exists_weakVI_closure` states Theorem 2.16
(printed p. 11, checked against the rendered page): a monotone coercive
operator on a nonempty convex subset of a reflexive Banach space has a point
`u` in the closure of the set with `0 ≤ ⟨A v, v - u⟩` for every `v` in the set.
`exists_weakVI` adds closedness of the set to conclude `u` in the set, the form
that Remark 2.17 (p. 12) assumes. The divergence recorded for both is that the
declarations take the operator on all of `X` and ask monotonicity and coercivity
on the set. `weakVI_Ioc_counterexample` proves that the closure cannot be
dropped on
a convex set. `IsHemicontinuousOp.strongVI_of_weakVI` states Remark 2.17.

The remaining declarations of the layer are exempt, because no transcribed
statement matches them. No source in the library states the
Knaster–Kuratowski–Mazurkiewicz lemma. `kkm_stdSimplex` and `kkm` are exempt.
The proof of Theorem 2.16 cites the Debrunner–Flor theorem without stating it.
The exempt declarations are `exists_le_pairing_sum_smul`, `exists_minty_convexHull_finset`,
`IsCoerciveOp.of_isBounded` and `exists_weakVI_of_isBounded` together with the
counterexample `weakVI_Ioc_counterexample`. Remark 2.17 states Minty's lemma in
one
direction only. The converse `weakVI_of_strongVI` is exempt, as are
`exists_strongVI` and `existsUnique_strongVI` (Lions–Stampacchia) and
`surjective_of_monotone` (Browder–Minty without strictness, where Brezis
Theorem 5.16 assumes it). No source statement asserts
that a coercive potential operator is onto the dual (`exists_eq_of_potential`)
or that strict monotonicity makes the preimage unique
(`existsUnique_eq_of_potential`). The skew p-Laplacian
`existsUnique_weakSolution_skewPLaplacian` is an instance of Theorem 5.16 that
no transcribed theorem states. The docstrings of `isMonotoneOp_of_convex_gateaux`
and `variationalInequality_of_isMinOn` cite Remark 2.17 for the setting they
work in. Remark 2.17 begins from a solution of the weak inequality. It contains
no statement that the Gateaux derivative of a convex functional is monotone and
none that a minimiser satisfies the strong inequality.

## Reflexivity results

`isReflexive_Lp` states Brezis Theorem 4.10 for a finite measure, where the
source takes an arbitrary measure space. `IsReflexive.submodule` states
Proposition 3.20 for a real normed space with the predicate `IsReflexive`, where
the source takes a Banach space. Three declarations are exempt. A space
isomorphic to a reflexive space (`IsReflexive.continuousLinearEquiv`) and the
product `WithLp p (X × Y)` of reflexive spaces (`IsReflexive.prod`) are
elementary and no transcribed statement states them. `isReflexive_Lp_finiteDimensional`
is the vector-valued space where Theorem 4.10 is scalar.

### Pending literature review

[pending-review.txt](pending-review.txt) lists declarations in the axiom
audit awaiting a statement-level literature warrant or a justified
exemption. The coverage check reports these separately. The list grants
no warrant and records no result as verified against the literature.
