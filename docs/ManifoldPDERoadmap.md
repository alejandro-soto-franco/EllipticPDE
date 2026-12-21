# A shared foundation for manifold analysis and PDE

## Aim

Formalise the calculus on manifolds notes and the PDE course notes in one library, with elliptic PDE on fixed and varying manifolds as a central application. Reuse Mathlib's manifold, vector bundle, measure, distribution and functional analysis APIs where they fit. Keep coordinate definitions as local tools, with invariant definitions and transport theorems as the public interface.

The notes currently available are the 110.441 Calculus on Manifolds outline and Kobe Marshall-Stevens' combined PDE course notes in elliptic-pdes-planning/reference/kms-papers/pde-course-notes. The PDE notes cover weak derivatives and Sobolev spaces, boundary theory, embeddings and compactness, linear elliptic equations, regularity, nonlinear variational equations, nondivergence theory, Schauder estimates and quasilinear equations.

## Design choices

- Define Sobolev spaces on manifolds using sections of vector bundles and weak covariant derivatives, with local chart characterisations proved as equivalences.
- Express elliptic operators through bundle maps and bilinear forms. State coercivity, boundedness and ellipticity independently of coordinates.
- Separate the analytic hypotheses from geometric ones. A theorem should say whether it needs compactness, completeness, a boundary, an orientation, bounded geometry, or a fixed metric.
- Represent a family of manifolds over a parameter space as a smooth bundle with fibrewise metric and measure. State uniform estimates over compact parameter ranges. Treat cobordisms as manifolds with boundary and specified incoming and outgoing boundary pieces.
- Treat charts, partitions of unity and pullback as transport infrastructure. Prove invariance under diffeomorphism before building coordinate estimates on top.
- Reuse Mathlib.Analysis.InnerProductSpace.LaxMilgram and its coercive equivalence when the hypotheses are Hilbertian. For Banach trial and test spaces, expose the operator hypotheses explicitly, including boundedness below, dense range, inf-sup or surjectivity as required.

## Dependency ladder

1. **Audit the existing base.** Inventory Mathlib's manifold calculus, bundles, differential forms, measures and Sobolev APIs. Map every theorem in both note sets to an existing declaration, an EllipticPDE theorem, or a missing result. Record assumptions and source page or section.
2. **Manifold calculus.** Charts and smooth maps, tangent and cotangent bundles, vector and tensor bundles, partitions of unity, differential forms, orientation, integration, Stokes and de Rham degree. This layer should not depend on PDE.
3. **Weak analysis on bundles.** Locally integrable sections, distributions, weak covariant derivatives, Sobolev spaces, density, extension, trace, embeddings and compactness. Prove chart equivalences and transport first.
4. **Invariant linear elliptic theory.** Divergence-form operators on vector bundles, weak formulations, coercivity, Lax-Milgram, Fredholm theory and spectra. Prove fixed-manifold results before parameter-dependent results.
5. **Regularity.** Difference quotients in charts, interior and boundary estimates, higher regularity, maximum principles, Schauder and Calderón–Zygmund theory. State chart-independent conclusions and track chart constants.
6. **Nonlinear and geometric PDE.** Direct methods and Euler–Lagrange equations, minimal surfaces, quasilinear equations, continuity and Perron methods.
7. **Families and cobordisms.** Fibrewise Sobolev spaces and operators, identification maps between fibres, uniform coercivity and compactness, boundary traces on incoming and outgoing faces, and parameter-dependent solution theory.

## Immediate formalisation milestones

1. Finish general normed-space weak derivative and trial/test operator interfaces, and distinguish results that require Hilbert, reflexive, finite-dimensional or locally compact hypotheses.
2. Add chart transport for weak derivatives and Sobolev norms on finite-dimensional manifolds.
3. Define bundle-valued first Sobolev spaces locally and prove independence from the chosen atlas and partition of unity.
4. Transfer the existing Euclidean Rellich and Fredholm results to compact manifolds with boundary, then prove a family version under uniform geometric bounds.
5. Formalise trace and boundary conditions before applying the framework to cobordisms.

The current WeakDerivProd and TrialTest files are exploratory first steps. They must build and their declarations must be reviewed against the intended generality before being treated as stable interfaces.

## Review discipline

For each note theorem, record the exact statement and hypotheses, the source location, the Lean declaration or planned module, and the proof dependencies. A successful Lean build verifies a declaration against its type. It does not verify that the type matches the notes. Keep this statement audit alongside the formalisation map and update it when hypotheses change.
