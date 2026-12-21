# Subcritical semilinear existence in PDE I

## Source record

James Guo is named on the title page of *AS.110.631: Partial Differential Equations I, Course Lecture Notes*, Fall 2025, Johns Hopkins University. Part 4, §IX.1, “Existence for a Nonlinear PDE”, starts on printed page 69. The raw TeX and the matching PDF were consulted in the private source archive.

## Source-to-Lean map

| Notes statement | Lean target | Match |
| --- | --- | --- |
| Rellich compactness of `H₀¹(Ω) → L^q(Ω)` for bounded domains and `2 ≤ q < 2⋆` | `EllipticPdes.Embedding.rellichEmbL_isCompact_of_lt` | Proved for bounded measurable sets, with measurability and `d > 2` explicit |
| Direct-method attainment of the Dirichlet energy on the unit `L^q` sphere | `EllipticPdes.Embedding.exists_dirichlet_minimiser_of_lt_on` | Proved for bounded measurable sets when the constraint is nonempty |
| Euler Lagrange equation for a constrained minimiser | `EllipticPdes.Embedding.exists_weakSolution_dirichlet_of_lt_on` | Proved as a weak equation with multiplier equal to the Dirichlet energy |
| Choose a nonnegative constrained minimiser | `EllipticPdes.Embedding.exists_nonneg_dirichlet_minimiser_of_lt_on` | Proved on bounded open sets with a nonempty constraint |
| Remove the positive multiplier for `p > 1` | `EllipticPdes.Embedding.normalize_dirichlet_multiplier` | Positive scaling gives the signed weak equation with coefficient one |
| Nonnegative nonzero weak solution, TeX lines 3275 to 3294 | `exists_nonneg_power_solution` | A bump supplies the unit constraint on every nonempty bounded open set |
| Strict positivity, line 3176 | `power_solution_pos` | Requires a nontrivial nonnegative classical solution on a connected open set |
| Boundary regularity, lines 3300 to 3348 | Open | The weak solution still needs global second derivative estimates and boundary Schauder regularity |

For the power equation take `d ≥ 3` and `1 < p < (d+2)/(d-2)`.
With `q = p+1`, the weak solution must have positive `L^q` norm, be nonnegative
almost everywhere and satisfy `∫ ∇u · ∇v = ∫ u^p v` for every zero trace
Sobolev test function. The notes request positivity throughout an open set.
Their variational proof needs connectedness to deduce this from nontriviality.

## Independent specification

Assume that `Ω ⊆ ℝᵈ` is bounded and measurable and that `d > 2`. Choose `2 ≤ q < 2⋆`, and require the `L^q` image of `H₀¹(Ω)` to contain a unit vector. The theorem then produces `u ∈ H₀¹(Ω)` with `‖u‖_{L^q} = 1` and positive Dirichlet energy `λ = ∫_Ω |∇u|²`. For every `v ∈ H₀¹(Ω)`, it proves `∫_Ω ∇u · ∇v = λ ∫_Ω |u|^{q-2} u v`.

Lean parameterises the nonlinearity by `q = p + 1`. Rellich compactness supplies the compactness hypothesis for the direct method. Since `H₀¹(Ω)` can be trivial on measurable sets, the nonempty constraint condition is explicit.

## Source issues found during formalisation

1. In §IX.1 the notes define `E_q(u) = E(u) / ‖u‖_{L^q}` and state `E_q(cu) = E_q(u)`. For positive `c`, the quotient scales by `c`, since Dirichlet energy has degree two and the norm has degree one. The derivative calculation uses `‖u‖^{-2}`. Minimisation on the unit `L^q` sphere, as formalised in Lean, agrees with that calculation.
2. Their printed exponent arithmetic gives `(n+2)/(n-2) + 1 = 2n/(2n-2)`. Simplifying the left side gives `2n/(n-2) = 2⋆`.
3. Positivity and boundary regularity are concluded after the variational argument. Lean currently proves the weak Euler–Lagrange equation. The nonnegative minimiser is now available. Applying the positivity theorem to this weak solution requires a classical representative.

Both source files use “Yamate Problem”, although the standard name is “Yamabe problem”. The archived wording is unchanged.

## Hypotheses for the remaining steps

Lean proves closure of the zero trace Sobolev space under
absolute value and shows that the Dirichlet energy cannot increase. The rescaling in
§IX.1 uses a positive multiplier and requires `p > 1`.

For strict positivity everywhere, the strong minimum principle needs
connectedness or a solution that is nonzero on every connected component.
A solution on one component extended by zero can vanish on another.
Interior smoothness for arbitrary real `p > 1` uses positivity on the
component where the bootstrap is performed, since the power is smooth on
the positive half line.

The regularity subsection uses `W₀^{2,r}` where the Dirichlet estimate
gives `W^{2,r} ∩ W₀^{1,r}`. The former imposes additional first derivative
trace conditions. Global estimates require boundary regularity and zero
Dirichlet data, supplied here by the stated smooth boundary assumption
and the solution space. In the first Sobolev step the exponent of
`u^p` is `ns / (p(n-s))`. The gain factor is
`n / (np - s(p+1))` while the denominator is positive.
The final Morrey step uses `2 - n/n = 1` and gives every Hölder exponent
strictly below one.

## Regularity proof audit

The declarations below belong to `EllipticPdes.Regularity` in
[PowerBootstrap.lean](../../lean/EllipticPdes/Regularity/PowerBootstrap.lean).
Line numbers refer to the raw TeX.

| Lines | Required claim | Lean result |
| --- | --- | --- |
| 3306 to 3318 | Global Dirichlet estimate for forcing in Lᵗ, 1 < t < ∞ | Open for general t |
| 3320 to 3340 | Iterate while s < np/(1+p) | `power_bootstrap_finite` and `power_bootstrap_threshold` prove termination given the one step improvement |
| 3340 | Transfer Lⁿᵖ integrability to the forcing | `memLp_power` with target exponent n |
| 3342 | Construct a Hölder representative up to the boundary | `power_boundary_data_of_grad` needs gradient integrability above dimension |
| 3346 | Preserve the Hölder exponent under the power map | `holder_power` on the compact closure |
| 3344 to 3348 | Global boundary Schauder estimate and smooth interior bootstrap | Open |
| 3176 to 3183 | Recover the classical equation and strict positivity | `power_classical_of_rellich` given a continuous representative on the closure, twice continuously differentiable inside, and connectedness |

For a direct check of the iteration, set r = n/s. The next reciprocal index
is p(r−1)−1. At r = n/2 the decrease is (n+2−p(n−2))/2, which is positive
by subcriticality. Subsequent decreases are at least this large until
r ≤ 1+1/p. The stopping condition printed on line 3339 uses np/(n−p).
Solving ns/(p(n−s)) = n gives np/(1+p). Equality already suffices.
If the initial s = 2 reaches this threshold, the iteration takes zero steps.

The classical upgrade uses compactness of the closure to obtain square
integrability of the continuous forcing. It identifies the Laplace form
with identity diffusion, applies the weak equation almost everywhere and
uses continuity on the open set to obtain equality everywhere there.
## Zero boundary values

For a bounded open set in positive dimension with C¹ boundary, a continuous
function on the closure agreeing almost everywhere with an H₀¹ function
must vanish on the frontier. The proof of `boundary_zero_of_H01` also
covers unbounded sets. If a boundary value were positive, truncating
between zero and half that value would give a function constant on the
interior portion of a small ball. Its zero extension has zero weak gradient
throughout the ball. Constancy almost everywhere contradicts the two
different values on the open interior and exterior portions. Applying the
same argument to the negative function gives the reverse inequality.

The graph chart in `frontier_approached_from_outside` supplies exterior points.
Under the additional bound ∇u ∈ Lᵖ with p > d, `holder_zero_trace_of_grad`
constructs the representative by applying Morrey to the zero extension.
Here p denotes the gradient exponent. For the power equation,
`power_boundary_data_of_grad` also gives Hölder forcing with exponent 1 − d/p.
The outstanding estimates must produce the gradient integrability from the
weak equation and control second derivatives up to the boundary.

## Quadratic estimates and boundary Schauder recovery

The assertion at TeX line 3306 concerns general bounded domains. The following
model estimates use Lebesgue measure and the negative Laplacian. The weak
formulation pairs the gradient with the gradient of every admissible test
function and the forcing with the test function itself.

| Independent specification | Declaration in `EllipticPdes.Regularity` |
| --- | --- |
| For a smooth compactly supported function on any open set, the squared L² norm of the Hessian equals the squared L² norm of the Laplacian | `hessian_energy_eq_laplacian` |
| For a whole space H¹ weak solution with L² forcing, every second distributional derivative has L² norm bounded by the forcing norm | `poisson_hessian_l2` |
| On the upper half space in dimension n, every Hessian entry has L² norm at most n times the forcing norm | `halfSpace_hessian_l2` |
| Given Hölder forcing and Hölder representatives for the tangential diagonal entries, the normal second derivative has a representative with Hölder constant bounded by the sum of those constants | `normal_schauder_of_tangential` |

The half space formulation uses whole space H¹ functions vanishing almost
everywhere on the lower half space for the solution and tests. The load
is an L² function on the whole space. Taking its zero extension gives the
same norm as on the upper half space. The pure normal derivative is taken
inside the open half space because differentiating the zero extension twice
can produce a boundary distribution.

For the Schauder step at lines 3344 to 3348, the weak equation determines
the normal entry as minus the forcing minus the sum of the tangential
diagonal entries. This gives the same exponent on the closure. The remaining
estimates must control the tangential and mixed entries from the data,
handle the coefficients produced by flattening a curved boundary and give
the global Lᵗ estimates for the exponents in the iteration.

See [CalderonZygmund.lean](../../lean/EllipticPdes/Regularity/CalderonZygmund.lean)
and [Schauder.lean](../../lean/EllipticPdes/Regularity/Boundary/Schauder.lean).

## Curved patches and the remaining analytic estimates

The raw TeX invokes the global estimates at lines 3306, 3317, 3342 and
3344 to 3346. The following intermediate results supply parts of a proof
of those estimates. They are additional arguments beyond the text.

[Localisation.lean](../../lean/EllipticPdes/Regularity/Boundary/Localisation.lean)
uses a rigid motion followed by a graph shear. For a boundary chart with
graph γ independent of coordinate j, the shear sends y to y + γ(y)eⱼ.
Its inverse subtracts the same displacement. The chart preserves volume
and all restricted Lᵖ norms. On an already rotated graph patch,
`poisson_shear` transforms a weak identity valid for compactly supported
C¹ tests. Its matrix acts on ξ through the energy |ξ − ξⱼ∇γ|².
If |∇γ|² ≤ M, then this energy dominates |ξ|²/(2 + 2M).
A C³ chart gives a C² matrix. Both the matrix and its first derivative
are Lipschitz on each compact patch. The freezing radius is uniform there.

For any open cover of the compact closure, `global_lp` chooses a finite
subcover before the field and exponent. Local bounds Aᵢ give the global
bound (∑ Aᵢᵖ)^(1/p) for finite positive p. For a finite cover with Lebesgue
number δ, local Hölder constants Cᵢ and uniform bound M, `global_holder`
gives max(max Cᵢ, 2M/δ^α). These results require local bounds for the
same field in common coordinates.

In [Schauder.lean](../../lean/EllipticPdes/Regularity/Boundary/Schauder.lean),
`holder_of_oscillation_decay` takes a square integrable field on a full
ball. Write E(r) for its squared oscillation integral divided by r^(d+2α),
where d is the ambient dimension. From E(r) ≤ θ E(2r) + A and
θM² + A ≤ M², an initial bound M² on the larger scales propagates to
all smaller scales. Campanato gives a Hölder representative on the
concentric ball of one fifth the radius.

The PDE argument still needs the local Lᵖ Hessian bounds for general p
and a proof of the oscillation inequality for the extended tangential
and mixed derivatives. Flattening introduces variable coefficients and
localising the solution introduces derivatives of the cutoff. Both terms
must be controlled before applying the finite cover estimates.

### Tangential equation and local perturbation estimate

At lines 3342–3346 of `PDEs-Notes.tex`, the bootstrap uses global
Calderón–Zygmund regularity and then boundary Schauder regularity.
`Regularity/Boundary/TangentialEquation.lean` proves two intermediate steps.

* For a shift v tangent to the flat face with r + ‖v‖ ≤ R, the flux
  difference on the smaller half-ball splits into the translated matrix
  acting on the gradient difference and the matrix difference acting on
  the original gradient. The weak identity requires integrable test
  pairings at both shifts. Lipschitz control of the matrix bounds the
  coefficient term uniformly for unit directions.
* On a compact part of a C³ chart, fix a positive frozen estimate
  constant C. Choose a radius so that each coefficient varies by at most
  1/(2Cn²), where n is the dimension. For a matrix field H already in
  Lᵖ, the frozen bound ‖H‖ₚ ≤ C‖A(x) : H‖ₚ then gives
  ‖H‖ₚ ≤ 2C‖A : H‖ₚ on that patch. The contraction with A must belong
  to Lᵖ and the frozen contraction must be measurable up to a null set.
  The absorption argument works for 1 ≤ p ≤ ∞. This range concerns
  absorption alone.

The weak identity still needs a decay estimate for tangential gradient
differences. The matrix argument still needs the frozen half-space
estimate for 1 < p < ∞, control of the lower order terms and passage to
weak solutions without assuming Hessian integrability. In particular,
the source's zero Dirichlet data give no zero normal derivative trace.

### Energy iteration and comparison on balls

`frozen_hessian_memLp` (in the namespace
`EllipticPdes.Regularity`) gives a second route to the perturbation
estimate. Given a square-integrable Hessian H and forcing f, iterate
U ↦ S(f + (a − A) : U) from zero. Here S maps a forcing to the Hessian
of the frozen solution. The theorem requires H to solve this fixed point
equation almost everywhere. If the L² Lipschitz constant of S times the
coefficient error bound is below one, the iterates tend to H in L².
An invariant Lᵖ ball for the iterates then bounds H by convergence in
measure. Only the iterates require the Lᵖ estimate. Constructing S with
the two bounds and proving the fixed point identity for a localised
weak solution remain open. The half-space L² estimate for the Laplacian
alone does not provide this solver.

`holder_of_local_comparison` takes the energy of an extended derivative
on the doubled ball as initial data. On each small ball it needs a
comparison field w, a constant c and a bound |w − c| ≤ Lr. The squared
error integral and the term (Lr)² times the ball volume enter separately,
each with factor two. After division by the Campanato scale, the former
must fit the additive error and the latter must contract the oscillation
at twice the radius. Constructing w from the tangential equation with
these bounds remains open.

Lines 3342–3346 of `PDEs-Notes.tex` still require global boundary regularity.

### Odd reflection and the tangential flux comparison

For the step at line 3342 of `PDEs-Notes.tex`, `Boundary/OddPoisson.lean`
reduces the diagonal frozen Dirichlet equation to a whole-space equation.
The argument uses integrable localised data in transposition form. Tests
vanish on the plane and may have nonzero normal derivative. Odd reflection
preserves the equation because each diagonal second derivative contributes
two equal reflection signs. A whole-space Hessian solver with bound C
gives a half-space bound 2C by extending the forcing and restricting the
output. The same transfer works for differences. Mixed normal and
tangential coefficients need a change of coordinates before using this
argument. The isotropic whole-space estimate is proved below.

For the Schauder step at lines 3344–3346, `Boundary/TangentialDual.lean`
moves the tangential difference quotient onto a test function. Subtract
a constant c from the transformed forcing before extending by zero.
If the absolute deviation from c is bounded by B on the larger half-ball,
the dual estimate costs at most B times the square root of its volume.
There is no inverse power of the translation length in this bound.

In `Boundary/FluxComparison.lean`, orthogonal projection gives a
divergence-free field W within this distance of the flux quotient D,
given square-integrable representatives of the two translated fluxes.
For a gradient quotient Q the comparison error is bounded by
‖D − W‖₂ + ‖Q − D‖₂. The correction belongs to the closure of gradients
of compactly supported tests on the smaller half-ball.

To finish the Campanato argument one still needs to bound the second
term at the correct scale and pass from
quotients to the extended Hessian entries.

### Whole-space transposition and boundary-centred balls

At line 3342 the notes invoke a global estimate at exponent n.
`Regularity/WholeSpace.lean` proves an unconditional quadratic result.
For each i and j the linear contraction S on L² satisfies

    −∫ (S f) Δφ = ∫ f ∂ᵢ∂ⱼφ

for every smooth compactly supported φ. The proof bounds each Hessian
entry by the Laplacian on tests, extends to the closed range, projects
onto that space and takes the adjoint with the appropriate sign.
Identifying S f with the Hessian of a given potential still requires
uniqueness for the differentiated equation. For general p,
`poisson_lp` requires both the test estimate and density of test
Laplacians. Its sign convention is Δu = f.

For lines 3344–3346, `Boundary/ReflectionDecay.lean` proves that the
odd extension of a Dirichlet harmonic replacement satisfies the
distributional harmonic equation on a ball centred on the plane.
The upper-side hypothesis uses boundary-vanishing tests in transposition
form. The upper half-space extension must be integrable.
One may cut it off outside the ball.

In dimension n the reflected mean square oscillation integral is at most
2 L² |B₁| r^(n+2) when the upper-side derivative norm is bounded by L.
This holds for either parity with a compatible centre value. The estimate
uses differentiability up to the plane.

### Density and duality at line 3342

In positive dimension, `WholeSpace.dense_laplacians` proves density
of test Laplacians in Lᵖ for 1 < p < ∞. A dual annihilator has harmonic
convolutions with all smooth compactly supported kernels. Approximation
in the dual exponent shows that these convolutions vanish at infinity.
Each convolution therefore vanishes everywhere by the maximum principle.
Hahn–Banach separation then gives density.

`WholeSpace.unique_poisson_lp` now needs only the Hessian test estimate.
`WholeSpace.conjugate_entry_bound` transfers this estimate to the
conjugate exponent with the same constant. The subquadratic estimate is proved
in `StrongPoisson.lean`. Passage to a curved domain still needs
localisation and control of the lower order terms.

### Weak harmonic decay at lines 3344–3346

`Boundary/RadialAverage.lean` differentiates a radial average in inverse
radius. The derivative is a multiple of a test Laplacian paired with
the weak solution. It vanishes by the equation. Lebesgue differentiation
identifies the fixed-scale average with the solution almost everywhere.

For a square-integrable field harmonic on B(x,4R), `harmonic_slope`
gives a smooth representative on B(x,R) with derivative bounded by
C(n) ‖u‖₂ / (R √(Rⁿ)). The norm covers the whole input field. Use
zero extension beyond the outer ball for a local estimate.

For 0 < r ≤ R, `odd_harmonic_decay` bounds the squared deviation integral
on B(x,r) by C(n) ‖v‖₂² (r/R)^(n+2), where v is the odd extension.
The upper-side field must lie in L¹ and L² and satisfy the Dirichlet
equation against boundary-vanishing tests on B(x,4R).

### Projected gradients at the boundary

For lines 3344–3346, `Boundary/ComparisonHarmonic.lean` identifies
the components of the projected gradient as weak harmonic replacements.
The correction lies in the energy closure of zero-extended test gradients.
This preserves symmetry of mixed derivatives across the plane.
The cutoff argument extends the divergence equation to smooth tests
vanishing on the plane. Reflection is even for the normal component and
odd for the tangential components.

Write H for the tangential quotient of the gradient of a whole-space
weak potential. Its gradient must be integrable, square-integrable and
zero below the plane. Given a flux quotient D and a divergence-free
comparison W, `quotient_comparison_decay` produces a comparison P with

    ‖H − P‖₂ ≤ ‖D − W‖₂ + ‖H − D‖₂.

For each reflected component v of P, let E(r) be the integral of its
squared deviation from its average on the ball of radius r. In ambient
dimension n, `Boundary/LocalDecay.lean` supplies the estimate

    E(r) ≤ C(n) (r/R)^(n+2) E(4R),    0 < r ≤ R.

The quotient theorem centres the balls at the chart origin. Applying it
to the curved problem requires a localised potential, control of the
coefficient error ‖H − D‖₂ and passage to the Hessian as the step tends
to zero. The comparison estimate by itself does not give Hölder
continuity of the actual Hessian.

### Passage to the limit and coefficient estimates

In `Boundary/HessianLimit.lean`, a uniform L² bound on the difference
quotients gives a weak derivative. Along every nonzero null sequence
the quotients converge strongly in L². For each ball the reflected
quotients need only satisfy the Campanato estimate eventually, with
one constant for all balls. The limiting derivative then has a Hölder
representative after reflection on the smaller ball.

`Boundary/CoefficientScale.lean` uses a C³ chart on a compact patch.
For radius r and step h the translated matrix differs from its frozen
value by at most L(r + |h|) per entry. Its difference quotient varies
by at most Lr from the centre. This proof uses more smoothness than
C²,α for α < 1.

For |h| ≤ r, `Boundary/ChartEnergy.lean` integrates the chart flux
error after subtracting the constant flux. With Q the sum of absolute
gradient quotients, O the sum of absolute deviations from a reference
gradient b and B its ℓ¹ norm, the squared error on U is bounded by

    3 L² (4 r² ∫_U Q² + ∫_U O² + r² B² |U|).

This requires square integrability of Q and O on the patch. Uniform
Campanato control still requires bounds on these terms for the solution
and an iteration over nested patches.

In `Atom.lean`, replacing the input on a cell by its signed mean
controls the quadratic energy of the replacement. The remainder has
mean zero and at most twice the original L¹ mass. For data vanishing
on a ball of radius 4R, the Poisson Hessian paired with a mean-zero
test on the concentric ball of radius r ≤ R gains a factor r/R.

`Subquadratic.lean` integrates a split distribution bound for 1 < p < 2.
The multiplier for the p-th moment is Kp(1/(p−1) + 1/(2−p)), where K
is the tail constant.

### Selection, summation and boundary decay

`BadCells.lean` selects maximal disjoint cells from a nested or
disjoint family when each cell has finitely many bad ancestors. The
selected cells cover the same union. A separate measure estimate
controls countable enlargements using the lower mass threshold and the
volume ratio. For shell data vanishing inside radius 4 · 2ⁿr with
L² norm at most M(2ⁿr)^(d/2), the absolute dual pairings sum to at most
2MC times the L¹ mass of the mean-zero test.

`Exterior.lean` tests each shell against the sign of the adjoint
output. For a mean-zero L² input b supported in a ball, the L¹ mass
of the adjoint output outside the fourfold dilation is at most K‖b‖₁.
The constant is independent of the centre and radius.

`Stopping.lean` and `Dyadic.lean` select disjoint half-open cubes for
continuous integrable input in positive dimension. Their averages of
|f| lie in (t, 2ᵈt]. Outside their union |f| ≤ t pointwise.
`GoodPart.lean` constructs the measurable replacement g with
‖g‖₂² ≤ 2ᵈt‖f‖₁. On each cube the remainder has mean zero and L¹ mass
at most twice the input mass there.

`BadSum.lean` sums the exterior estimates over the disjoint cubes
by moving the operator onto a bounded test. Countable additivity
applies to the resulting L² pairing. The covering balls may overlap.
`DyadicExterior.lean` bounds their enlarged volume and proves weak
type (1,1) for the adjoint of the distributional Poisson solver on
continuous L¹ ∩ L² inputs.

For such an input f, `TruncatedWeak.lean` takes b equal to f where
|f| > s and zero elsewhere. For every real s and every t > 0,

    t |{x : |S* b(x)| > 2t}| ≤ C ∫_{|f| > s} |f|.

The continuous approximations vanish on |f| = s. The proof allows
that level set to have positive measure. The complementary input includes equality. Its L²
bound controls the output above t. Together these give the split
distribution estimate for the full output above 3t.

`StrongPoisson.lean` applies `interpolate_tails` for 1 < p < 2.
Duality and the quadratic estimate give, for every 1 < p < ∞,

    ‖∂ᵢ∂ⱼφ‖ₚ ≤ B ‖Δφ‖ₚ,    φ smooth with compact support.

The sign changes when passing from the negative Poisson adjoint
to the test estimate. `whole_space_solver` gives the unique bounded
extension T of Δφ ↦ ∂ᵢ∂ⱼφ. The identity Δ(Tf) = ∂ᵢ∂ⱼf holds in
distributions for all Lᵖ data. Identifying Tf with the Hessian of
a given weak potential still requires a uniqueness argument.

`Boundary/GradientDecay.lean` estimates the squared oscillation E of
a reflected component of the gradient Q at the chart origin. For
0 < r ≤ R and ambient dimension n, it gives

    E(r) ≤ 8 B² + 2 C (8 B² + 2 E(4R)) (r/R)^(n+2).

Here B = 8R ‖f ∘ shear‖₂ + ‖Q − F‖₂. The forcing norm is local to the
half-ball of radius 4R. The flux F agrees with the transformed flux
there. Choosing F equal to Q outside the patch makes the global
difference norm local. The proof uses a global weak gradient with zero
extension below the plane and integrable components above it.

On a normalised C³ chart, `Boundary/LocalFlux.lean` constructs this
extension and proves

    ‖Q − F‖₂² ≤ n (Lρ)² ∫_{half-ball of radius ρ} (Σᵢ |Qᵢ|)².

The chart matrix equals the identity at the origin. One constant L
works for all balls contained in the compact patch. The theorem
`local_gradient_decay` uses ρ = 4R.

### Local potential and gradient iteration

`Boundary/PatchPotential.lean` cuts off a weak potential on a full
ball of radius ρ. The potential and gradient must vanish below the
plane and satisfy the weak derivative identity across it. The global
gradient is integrable and agrees with the input on the ball of
radius ρ/2. For H¹₀ data, `Boundary/DirichletPatch.lean` supplies this
identity by extending by zero before applying the shear. A tangential
cutoff preserves the graph and its derivatives on the chart ball.
The patch must map its upper half into the physical domain and its
lower half and flat face into the complement.

`Boundary/MeanIteration.lean` bounds the change of mean by the square
root of the outer squared oscillation divided by the inner volume.
For nested radii rₙ, write Vₙ for the ball volume. If the oscillation
integrals stay below Vₙ₊₁(Mqⁿ)² with 0 ≤ q < 1, an initial absolute
mean bound A gives the uniform bound A + M/(1−q).

`Boundary/ChartIteration.lean` proves these bounds together for the
reflected gradient at the chart origin. It uses the weak equation and
a scalar inequality involving the forcing norm, chart constants and
chosen radii. The inner energy bound follows from the induction.
`dirichlet_iteration` starts from the H¹₀ potential and weak equation
in chart coordinates.

For geometric radii with ratio a, `Boundary/ScaleCondition.lean` reduces
the scale inequalities to one smallness condition. Write N for the
ambient dimension, τ = aᴺ, κ = (4a)^(N+2), J = τM² and B = A + M/(1−q).
If the squared forcing norm on each half-ball is at most F times the
full ball volume, set P = 8F + 2N³L²(J + B²). The sufficient condition
at outer radius r₀ is

    8r₀²P + 2C(8r₀²P + 2J)κ ≤ τJq².

Here 0 < a ≤ q < 1 and the chart comparison requires 4a ≤ 1. A
pointwise forcing bound gives the required volume estimate.

`choose_scales` fixes q = 1/2 and chooses a small enough that
4C · 4^(N+2) a² < 1/4. Continuity at radius zero for M = 1
gives an outer radius s. Multiplication by M² recovers the inequality
for every amplitude. In `Boundary/UniformGradient.lean`,
the amplitude M dominates the forcing bound, all initial absolute means
and the square root of each ratio of initial oscillation to the first
inner volume. Taking A = M gives B = 3M and F = M².

For bounded forcing and a normalised C³ chart, `uniform_gradient`
starts from the weak Dirichlet equation. At the chart origin,
`gradient_all_radii` gives, for every 0 < r ≤ s,

    E(r) ≤ |Bᵣ| (2M (r/s)^α)²,    |mean(r)| ≤ 4M,
    α = log(1/2) / log(a).

## Common constants across boundary centres

`boundary_gradient_family` chooses the initial radius, exponent and
amplitude before choosing the normalised chart, domain or solution.
Fix the patch radius ρ and a Lipschitz bound L for the shear matrix.
Assume a common forcing bound F and an upper bound H for the integral
of each squared physical gradient component over the domain.

The normal diagonal entry of the shear matrix equals one at the centre
and bounds each squared tangential slope. Since the shear preserves
volume, `physical_energy` bounds each transformed component energy
on the upper half-ball by J. Reflection doubles this bound.

    J = 2(H + (1 + Lρ)H)
    M = max(|F|, √(2J / |B(sa)|)).

The variance identity bounds both the initial oscillation and the
initial mean. Using the smaller ball in the denominator allows the first
contraction. A global application still needs a normalised family with
these common bounds.

## Tangential second derivatives

`gradient_error_terms` controls the squared oscillation and mean terms
in the frozen flux estimate. The factor 4r² still multiplies the energy of the
gradient difference quotient.

`hessian_of_small_steps` needs an L² bound B on the localised whole-space
quotients for sufficiently small nonzero steps. It constructs a weak
derivative with norm at most B. For a Hölder representative it also
requires a stable one-step oscillation inequality for reflected
quotients. The first valid index may depend on the centre and radius.
Strong convergence passes that inequality to the derivative before
iteration. The outer scales follow from the norm bound.

### Local L² regularity from the weak equation

On a normalised C³ shear chart, `dirichlet_tangential_hessian` gives
one radius for every weak Dirichlet solution with bounded measurable
forcing in the patch. If G is the transformed gradient, each pair
of indices i and tangential k has a common L² representative for
the weak derivatives ∂ₖGᵢ and ∂ᵢGₖ. The radius depends on the chart
and the original patch radius. The L² bound depends on the solution.

Choose a cutoff χ supported in the full ball. For the
tangential difference quotient w of the potential, the test is χ²w.
An inward translation followed by an L² limit puts its gradient in the
closure of the test gradients on the half-ball. This step allows the
support to meet the flat face.

`chart_tangential_energy` keeps one factor of χ on the coefficient
error. On a patch with 8(d+1)Lr ≤ 1, the energy inequality absorbs
the term involving the unknown gradient quotient. Here d counts the
tangential directions and L bounds coefficient variation. The bound
on the half-ball of radius r/2 holds for all steps of magnitude less
than r. Weak compactness and discrete integration by parts identify
the derivative without assuming any Hessian integrability.

### Full weak Hessian on a curved patch

`dirichlet_patch_hessian` gives every weak derivative ∂ⱼGᵢ in L² on
the smaller half-ball. Both indices include the normal direction.
The statement concerns the gradient in flattened coordinates.

Write F for the transformed flux and S for the shear. The weak equation
gives ∂₀F₀ = −f ∘ S − ∑ₖ₌₁ᵈ ∂ₖFₖ. Each term on the right belongs
to L² by the tangential result and the local product rule. Subtracting
the mixed terms from F₀ leaves A₀₀G₀. Since A₀₀
is at least one, its reciprocal is C¹. Multiplication by that
reciprocal recovers the missing derivative.

### Oscillation decay

At lines 3344–3346 the boundary Schauder step needs regular boundary
data. For this problem the solution has zero trace. The general
implication stated there would fail for arbitrary boundary values,
even for a harmonic function.

In a normalised chart, `chart_hessian_comparison` uses the weak equation
and bounds on the variation of the source and gradient at each radius.
The comparison holds for sufficiently small tangential steps. The
threshold may shrink with the radius.

For a family with common comparison constants, outer radius and
quotient energy bound, `uniform_tangential_variance` chooses the scales
before the patch. We take the contraction to be \(a^\beta\) for \(0<\beta<1\).
This absorbs the harmonic term because \(a^{2-2\beta}\) tends to zero.
Testing weak convergence against the centred limit transfers the
variance bound to the weak derivative. For each tangential derivative
\(z\) of a gradient component, `half_ball_rate` gives

\[
  \inf_{c\in\mathbb R}\int_{B_r^+}|z-c|^2
  \le |B_r| B^2(r/s)^{2\beta},\qquad 0<r\le s.
\]

Here \(\beta\) is the exponent in the comparison data. Matching the
source exponent requires the gradient bound at that exponent too.

Given Hölder representatives of the gradient and all Hessian entries
with a tangential index, `chart_normal_holder` recovers the pure normal
entry from the flux identity on the closed half-ball. Its derivative
identity uses test functions supported in the open half-ball.

The interior argument tests the weak equation on a ball and its
translate. Subtracting a forcing constant bounds the quotient test
pairing by the centred forcing norm. The harmonic replacement in
`interior_poisson_quotient_decay` gives a recurrence with exponent
\(d+1+2\beta\). For \(0<\beta<1\) one radius ratio works across centres
with common forcing and initial oscillation bounds. Given a common
outer \(L^2\) bound for the quotients, `interior_weak_hessian_rate`
passes the estimate to the weak Hessian at every smaller radius.

Near the face, `near_boundary_from_plane` restricts the comparison
from the doubled ball at the projected centre. The frozen matrices
share an ellipticity bound by `shear_frozen_ellipticity` when their
chart slopes share a bound. The current harmonic comparison still
requires the frozen matrix to be the identity. At a new centre, let
\(S\) be the derivative of the graph shear. The frozen matrix is
\(S^{-1}S^{-\top}\). Choose an orthogonal map \(O\) sending \(e_0\)
to \(S^{-\top}e_0/|S^{-\top}e_0|\). Then \(T=S^{-1}O\) gives
\(T^{-1}AT^{-\top}=I\) and
\((Ty)_0=|S^{-\top}e_0|y_0\).
Both operator norms are at most one plus the slope norm because the
shear and its inverse have this bound. The ball containment in
`half_ball_linear_change` uses these norms. The construction of \(T\)
for the frozen chart and transport of the harmonic comparison through
it remain to be formalised. The interior and boundary estimates still
need to give a single Hölder representative on the patch.

### Scope of the semilinear argument

The semilinear argument still needs boundary regularity. Its
Dirichlet condition fixes the trace of the solution alone. The
second-order Sobolev conclusion should use \(W^{2,p}\) with zero trace of the
solution. Closure of compactly supported smooth functions in \(W^{2,p}\)
would also force zero first derivative traces on a smooth domain.
