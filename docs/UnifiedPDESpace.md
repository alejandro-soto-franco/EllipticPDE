# Proposal for a unified PDE formalisation space

## Recommendation

Use one source repository for Lean developments in functional analysis and PDE, organised as separately buildable packages. Retain independent package identities and version tags for elliptic, parabolic, geometric and control theory. A single repository can share interfaces and test changes across packages while each package remains installable at a pinned release.

Keep numerical solvers and empirical research in their present repositories. The Rust/CUDA Feil–Nendel solver is useful for numerical experiments and conjecture testing, but it is not itself a Lean formalisation. Link its test cases to formal theorem statements where a mathematical equivalence or estimate is proved.

## Evidence from the current repositories

- EllipticPDE is a Lean 4.35.0 project with a Mathlib dependency. Its library has graph-based Sobolev spaces, weak derivatives, divergence-form operators, Fredholm and spectral theory, and regularity results.
- ParabolicPDE is a Lean 4.35.0 project. Its manifest pins EllipticPDE v0.12.0 as a dependency. Its source includes time-dependent forms, time-space weak derivatives, energy estimates and existence results. The phase-two branch is active.
- Analysis on Manifolds has Lean files that alias Mathlib tangent spaces and scaffold integration. Its Lean 4.30.0-rc1 cache link is dangling, and its integration file has no theorem yet. Treat it as a source and development programme, not as a released formal library.
- Fleming contains a Lean package with formal results about logistic functions, QLIKE and a factorial function. The paper describes HJB verification arguments, but the inspected Lean modules do not formalise that HJB theorem.
- feil-nendel is a Rust/CUDA numerical solver for the Feil–Nendel HJB. Its current directory is not a Git checkout. Keep its computational results and software lifecycle distinct from the Lean theorem library.

## Package layout to evaluate

    PDEFormalization/
      Core/              functional spaces, weak derivatives, bilinear forms
      Elliptic/           elliptic operators, regularity, Fredholm theory
      Parabolic/          time-dependent spaces and evolution equations
      Manifolds/          charts, bundles, integration, geometric analysis
      Control/            dynamic programming and HJB theory
      Examples/           cross-package examples with pinned theorem inputs

Do not move source files until dependency direction and build isolation have been tested in a prototype. Core must not import elliptic, parabolic or control modules. Manifold results should extend Mathlib interfaces through transport theorems rather than duplicate their definitions. Control theory should depend on functional analysis and the specific PDE results it uses, not on numerical solver crates.

## Cross-cutting interfaces

- A function-space inclusion with dense range and a continuous map into a pivot space.
- Weak derivatives on locally convex or normed spaces, with explicit completeness and integrability assumptions.
- Bilinear and sesquilinear forms on distinct trial and test spaces, with coercivity or inf-sup hypotheses stated separately.
- Pullback and transport along linear isometries, diffeomorphisms and smooth families, with continuity estimates.
- A source map from each note or paper statement to its formal declaration, exact assumptions, proof dependencies and verification result.

## Proposed integration sequence

1. Pin and independently build EllipticPDE and ParabolicPDE at their current commits. Record which shared declarations are duplicated or imported.
2. Prototype a Lake workspace that builds both projects without changing their public imports. Test local path dependencies and independent package targets.
3. Identify a stable Core boundary from actual shared imports. Move only a small set of genuinely shared definitions and prove downstream compatibility before broad migration.
4. Build a statement map from the PDE course notes, manifold notes, Fleming paper and Feil–Nendel paper. Mark a statement formalised only when a Lean declaration matches its hypotheses and conclusion.
5. Develop HJB formalisation in a dedicated Control package. Start with the dynamic programming equation and comparison/verification assumptions, then connect to the specific market-making Hamiltonian.
6. Bring manifold weak derivatives and geometric operators into the shared core only after their chart invariance and measure assumptions are proved.
7. Release package versions independently from the workspace. Promote a unified workspace release after clean builds, audits and dependency compatibility pass.

## Decisions that remain evidence-driven

A monorepo reduces cross-repository version drift, but increases release coordination. Separate repositories permit independent ownership and cadence, but the current ParabolicPDE-to-EllipticPDE pin needs regular updates. The prototype should compare clean-clone build time, version bumps, and ability to reproduce each package independently before choosing the permanent structure.
