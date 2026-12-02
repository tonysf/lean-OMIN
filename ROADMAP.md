# Coste Formalization Roadmap

Coste's Curve Selection Lemma (Theorem 3.2) and Definable Choice
(Theorem 3.1) now follow from the proved split cell decomposition. This
roadmap records the proof through those results and the remaining work.

## Status Summary

The one-variable milestone is complete. The library now proves:

- Coste 2.2: a definable scalar function is constant or continuous and
  strictly monotone on a nonempty subinterval;
- Coste 2.1: a finite subdivision whose gaps are continuous and constant,
  strictly increasing, or strictly decreasing;
- the existing finite-bad-set `monotonicity` API;
- one-sided endpoint limits in `EReal`;
- scalar and `Rn n` eventual continuity near a right endpoint.

The proof includes the finite-fiber selector, injective-subinterval extraction,
the four local `Φ` patterns, the `Ψ` boundary-and-reflection contradiction,
finite local-behavior frontiers, continuity refinement, and the empty-coordinate
case `Rn 0`.

The former monotonicity and one-variable eventual-continuity structure fields
have been retired. The public theorem names and signatures remain unchanged.

## Current Boundary

`LeanOMIN/Ominimal/Core.lean` contains primitive definability operations,
including definability of real addition and multiplication as in Coste's
Definition 1.4. The stable exports `uniformFiniteness`, `cellDecomposition`,
and `piecewiseContinuity` now have proved bodies. The old three theorem-shaped
fields have been removed.

The decomposition theorems expose adapted partitions into recursive
cylindrical cells and selectors for a prescribed coordinate split.
`SharedPrefix.lean` records the common prefix partitions of Coste's
Definition 2.4 and proves that projecting the entire family to a prefix
gives exactly the cells of its common partition. The Chapter 2 induction
and the final piecewise-continuity refinement preserve those witnesses.

## Chapter 1

`SemialgebraicSets.lean` defines Boolean combinations of polynomial sign
conditions and proves Exercise 1.7 in every real o-minimal expansion.
`SemialgebraicLine.lean` characterizes their line sets as finite unions of
points and open intervals. `AffineProjection.lean` eliminates one coordinate
from a finite system of affine equalities and strict inequalities with
polynomial coefficients over any linearly ordered field.
`QuadraticProjection.lean` eliminates one quadratic
equation and reduces a strict sign test at a square root to polynomial signs
over a real closed field. Over the reals the projection also allows one
quadratic equality together with finitely many strict affine inequalities.
`SemialgebraicProjectionReduction.lean` reduces general real semialgebraic
projection to semialgebraicity of the fibers of signed root queries. Its
proof rewrites Boolean formulas in terms of finitely many sign patterns,
samples those patterns with roots of coefficient-polynomial families, and
recovers simultaneous sign conditions from finitely many signed queries.
`SemialgebraicHermiteProjection.lean` supplies the coefficient argument for
the signed root-query fibers. On each degree stratum the Hermite matrix
scales by a positive power of the leading coefficient to a matrix with
polynomial entries. The characteristic coefficient signs then determine
the signature. `HermiteSignature.lean` identifies the signature of the
weighted trace form with the signed count of the distinct real roots.
This proves the Tarski–Seidenberg theorem over `ℝ` for projection along
every final coordinate block. `SemialgebraicStructure.lean` uses this
closure and polynomial coordinate substitution to construct
`OMinStructure.semialgebraic`.
`OrderedFieldPolynomialSampling.lean` proves the coefficient root bound
over any ordered field and derives sign sampling from the polynomial
intermediate value property. `RealClosedIrreducibleDegree.lean` proves the
degree bound of two for irreducibles using the square-closed quadratic
extension and the Sylow two-subgroup of a finite splitting field.
`OrderedPolynomialIntermediateValue.lean` uses this bound to obtain
polynomial intermediate values over every real closed ordered field.
For projection over those fields, it remains to prove semialgebraicity
of signed root-query fibers.
`PolynomialSignDecomposition.lean` gives a shared-prefix decomposition on
which prescribed polynomial signs are constant in any real o-minimal expansion.

`OrderedEndpoints.lean` proves the supremum alternative of Exercise 1.8.
`RealClosedFromOminimal.lean` proves Exercise 1.9 by taking intermediate
values of polynomial sign cuts, with no completeness hypothesis on the
ordered field. `DefinableFunctionAlgebra.lean` proves Exercise 1.11 on the
subtype of an arbitrary definable domain. `EuclideanLocalInfimum.lean`
proves Exercise 1.16 for Euclidean balls. It gives the definable finite
local infima, the definable negative-infinity locus, and convergence to
the extended-real limit inferior as the radius decreases to zero.
`NaturalMultipleRelation.lean` proves the nondefinability example after 1.13.

## Completed: One-Variable Package

The implementation is split across `LeanOMIN/Chapter2/`:

- `Monotonicity.lean`: interval, finite-fiber, selector, local-pattern,
  drop-set, definable-interior, and finite-frontier infrastructure;
- `CrossPatterns.lean`, `Coste22.lean`, and `Coste22Continuity.lean`: Coste
  2.2, including the `sInf (interior Cₓ)` boundary construction and domain
  reflection;
- `Subdivision.lean`, `SubdivisionRefinement.lean`,
  `LocalConstantLocus.lean`, `StrictMonotoneContinuity.lean`, and
  `MonotonicitySubdivision.lean`: finite ordered subdivisions, refinement,
  the three behavior loci, globalization on gaps, and continuity refinement;
- `EndpointLimits.lean`, `CoordinateEval.lean`,
  `VectorEventuallyContinuous.lean`, and `OneVariableConsequences.lean`:
  endpoint limits and coordinatewise eventual continuity.

Two details are important for later reuse:

- continuity is proved only after restricting to interior image values or
  removing the finite image-frontier exception set; an endpoint of an open
  image interval is never assigned a preimage;
- vector eventual continuity takes a finite minimum of positive coordinate
  radii, with a separate radius `1` proof for `Rn 0`.

See [`ONE_VARIABLE_CHECKLIST.md`](ONE_VARIABLE_CHECKLIST.md) for the completed
acceptance record and [`ONE_VARIABLE_HELPERS.md`](ONE_VARIABLE_HELPERS.md) for
the implementation map.

## Next Frontier: Chapter 2 Simultaneous Induction

Coste proves the following three results together. For dimension `n`, keep the
order:

1. `UF_n`: Uniform Finiteness;
2. `CDCD_n`: Cell Decomposition;
3. `PC_n`: Piecewise Continuity.

The induction step may use all three results in smaller dimensions.
`LineDecomposition.lean` proves cell decomposition on the line using finite
frontiers. `LinePiecewiseContinuity.lean` uses that decomposition and the
open-subset consequence of Coste 2.2 to prove piecewise continuity there.

### Cell preliminaries

The graph and four band constructors have definable carriers, explicit
projections, topological charts, and split selectors. Graph carriers are nowhere
dense, bands inherit openness from their bases, and cells are connected over
the reals. The affine band normalization maps are definable under
`DefinableRealField`, which records definability of real addition and
multiplication.

The dimension dichotomy and density of full-dimensional cells are proved
for cells built recursively from these constructors. Each recursive cell has
a definable homeomorphism with `Rn d`, including a definable inverse. Pulling
back along these parameterizations preserves fiber cardinality and transports
continuity on pieces.

These facts support lower-dimensional transport and constancy arguments in all
three induction components.

### Coste 2.9: Uniform Finiteness

For definable `A ⊆ Rn (n - 1) × ℝ` with finite fibers, prove a uniform bound on
their cardinalities.

The dimension-one base case, ordered fiber functions, and normalization
to `(-1,1)` are proved. Loci of any prescribed finite fiber size are
definable. The good locus is open and definable for bounded finite fibers,
including empty fibers. Its characterization uses normality at every
height in the compact interval `[-1,1]`. Fiber size is constant on connected
subsets of the good locus.

The density proof chooses the least nonnormal height over each bad base
point. It uses piecewise continuity in the base dimension to make the chosen
height, its two nearest fiber bounds, and membership of its graph continuous
on a common nonempty open piece.

`UniformFinitenessStep.lean` proves the induction step under the
lower-dimensional hypotheses. It uses constant fiber size on each
full-dimensional cell and pulls families back through definable parameters
on smaller cells. The resulting bound is the maximum of the cell bounds.
Instantiating the step with the line results proves Uniform Finiteness in
ambient dimension two. The simultaneous induction proves the general result.

### Coste 2.10: Cell Decomposition

For finitely many definable subsets of `Rn n`, construct a `SplitCdcdOf` adapted
to them.

`PlaneDecomposition.lean` proves the step for arbitrary base dimension. It
applies Uniform Finiteness to the union of the fiber frontiers, enumerates
the boundary sections, and refines the base by the finite graph and band
membership tests. The preceding dimension's Cell Decomposition and Piecewise
Continuity give one refinement on which each boundary section is continuous.
The resulting graph and band cells carry last-coordinate selectors. The line
results and the proved bound give an unconditional plane decomposition.

### Coste 2.12: Piecewise Continuity

For definable `f : A → ℝ`, construct a cdcd adapted to `A` on whose cells
`f` is continuous.

`PiecewiseContinuityStep.lean` proves the induction step from open-subset
continuity, ambient recursive decomposition, and piecewise continuity in
smaller dimensions. It adapts the decomposition to the continuity locus and
transports the smaller cells through definable homeomorphisms. A final common
refinement combines the resulting continuous pieces.

`VerticalMonotonicity.lean` proves existence of definable endpoints for
initial vertical intervals of continuity and monotonicity.
`OpenBoxContinuity.lean` uses a smaller base ball to obtain a common interval
of vertical continuity and monotonicity. The horizontal continuity locus is
definable and meets each open piece of the box. Cell decomposition then gives
a subbox on which the separate continuity and vertical monotonicity imply
joint continuity. `Chapter2Induction.lean` combines the three successor steps
in a strong induction starting at dimension zero.

## Chapter 3

### Coste 3.1: Definable Choice

The proof applies split cell decomposition to a definable subset of `Rn m × Rn n` and keeps
the cells contained in the target set. Disjoint cell carriers can have
overlapping projected domains. The list order assigns each base point to the
first cell whose domain contains it. The proof restricts each stored selector
to its assigned definable piece and glues the selectors over those pieces.
The split decomposition gives the result for all `m` and `n` directly.

### Coste 3.2: Curve Selection

For definable `A ⊆ Rn n` and `b ∈ closure A`:

1. define `X = {(t,x) | x ∈ A ∧ ‖x-b‖ < t}`;
2. prove its projection is `Ioi 0`;
3. apply definable choice to obtain `δ(t) ∈ A` with `‖δ(t)-b‖ < t`;
4. use the proved vector eventual-continuity theorem on `(0,ε)`;
5. extend at zero with value `b` and rescale to `[0,1)`.

The public `definableChoice` and `curveSelection` statements retain their
original signatures. They use the proved split cell decomposition.

### Coste 3.9–3.12: Connected Components

Each connected component is the union of the cells it contains in an
adapted decomposition. There are finitely many components, each definable.
The finite-cell closure argument with Curve Selection proves that each
component is definably path connected and relatively clopen. Topological
preconnectedness agrees with definable preconnectedness. Nonempty coordinate fibers of
cylindrical cells are cylindrical cells. Restricting an adapted decomposition
to any fiber gives the same uniform upper bound on the number of components.

### Coste 3.13: Affine Sections

`AffineProjectionParameters.lean` identifies nonempty affine subspaces
with symmetric idempotent matrices and a fixed vector. `AffineSections.lean`
cuts out the parameter space by polynomial equations, defines the family
of affine sections, and bounds the number of connected components uniformly
over all affine subspaces.

### Coste 3.14–3.18: Dimension

`Dimension.lean` and `DimensionValue.lean` define dimension by definable
injections from `Rn d`. `DefinableInvariance.lean` bounds `d` by the ambient
dimension, so the supremum of admissible `d` is attained on nonempty sets.
The dimension agrees with the largest cell in any adapted decomposition.
The dimension laws for definable images, unions, and products are proved.

For a nonempty cell fiber, the prefix and fiber dimensions add to the
original cell dimension. Over a shared prefix cell, each top cell has
constant fiber dimension. In a definable family, each fiber dimension level
is therefore a definable union of prefix cells. The part of the total set
over a level of dimension `d` has dimension `d` plus the dimension of that
level. Strict fiberwise dimension decrease gives strict total dimension
decrease, as in Exercise 3.19. Applying the same formula to the graph of a
definable map proves Exercise 3.20 for the fibers of the map.

Every cell is locally closed, and a definable set is a finite union of
locally closed definable sets. The frontier of any definable set has
dimension below the ambient dimension.

### Coste 3.21–3.22: Closure and Dimension

`FiberClosure.lean` defines the base locus where taking a fiber and taking
the closure fail to commute and proves that it has dimension below the base
dimension. For a single coordinate, the exceptional values form a finite
set. `ClosureDimension.lean` uses this fact and induction on the dimension
of each coordinate slice to prove that the closure remainder has strictly
smaller dimension. Taking the closure preserves dimension.

`MeasureZero.lean` proves that definable sets are measurable and that
Lebesgue measure vanishes exactly for sets of dimension below the ambient
dimension. The proof uses the graph and band cases of cell decomposition
and Fubini's theorem.

## Chapter 4

### Coste 4.1–4.2

`GoodCoordinates.lean` constructs a polynomial curve through the origin whose
intersection with each thin fiber in a definable family is finite. For families
with fibers of dimension at most `n` in ambient dimension `n+1`, it gives a
single definable polynomial shear after which projection onto the first `n`
coordinates has finite fibers. The shear has an explicit definable inverse.

### Coste 4.3–4.4

`FiniteFiberExtension.lean` proves that a continuous definable section
extends to the closure of its domain under the compact finite-fiber and local
connectedness hypotheses. Its extended graph equals the graph closure.
`FiniteFiberFrontier.lean` identifies extended ordered sections and computes
closures of bands. `FrontierStacks.lean` and `ShearedFrontiers.lean` retain the
ordered sections over base cells after applying good coordinates to the
frontiers of a compact set and its definable subsets.

`DefinableTriangulation.lean` proves Coste 4.4 in every dimension. A closed
bounded definable set has a finite rational simplicial complex and a
definable homeomorphism compatible with any prescribed finite family of
definable subsets. The successor step shears the fiber frontiers, refines
the base triangulation along the ordered stack, and glues the graph and
band triangulations by induction on face rank.

### Coste 4.5–4.7

`ProjectedTriangulation.lean` proves the projection-preserving version.
The first vertex coordinate can be real and all remaining coordinates
are rational. `FunctionTriangulation.lean` applies it to the graph of a
continuous definable function on a closed bounded domain. The function
is the first coordinate in the model and is affine on each simplex.
`ParameterFrontier.lean` and the fiber dimension results control the
finite exceptional parameter slices in the construction.

### Coste 4.8–4.11

`ReparameterizedTriangulation.lean` handles a prescribed finite mesh in the
real parameter, including nonrational mesh points. `NontriangulableMap.lean`
proves that the compact multiplication example cannot be triangulated,
and `ThinFiberClosureCounterexample.lean` checks the two-parameter
fiber-dimension obstruction. `LocalConicEuclidean.lean` proves local conic
structure for Euclidean distance using the radial-gauge statement in
`LocalConicStructure.lean`. `SmallSublevelTrivialization.lean` proves
Exercise 4.11 for the positive part of a small sublevel, with the
homeomorphism preserving the level.

## Chapter 5

`TypeSpace.lean` proves that the space of ultrafilters of definable sets
is compact Hausdorff, with a clopen basis given by membership in the
ultrafilter. Every clopen has a unique definable representative.
`LineTypes.lean` classifies the principal and nonprincipal types of the
line. `TypeDimension.lean` and `TypeLiftDimension.lean` give the
dimension and positive infinitesimal lifting formulas.

`TypeGerms.lean` identifies the field of a principal type with the reals
and recovers its actual fiber. `RealClosedGerms.lean` proves real closedness
by lifting odd-degree polynomials to large parameter sets and choosing
real roots definably. `GenericFibers.lean` proves the Boolean, product and
projection laws. `GenericFiberPolynomials.lean` represents polynomial
equations and inequalities by definable families, and
`GenericFiberLine.lean` proves the one-dimensional cut decomposition.
`FiberTransfer.lean` proves Coste 5.9 for definable families of formulas,
including existential quantification over any finite block of coordinates.

For 5.10, `GenericFiberClosure.lean` transfers closure of real fibers and
`FiberGlobalClosure.lean` compares it with global closure on a large
parameter set. `PolyhedronExtension.lean` extends open and closed simplices and their
finite complexes to the germ field, with preservation of affine
independence and face intersections. For 5.13–5.21, the family map modules
prove descent of maps with composition and image laws, fiberwise
continuity and closedness, and descent of homeomorphisms with their inverses.

`LineFamilyTriviality.lean` proves compatible Hardt triviality for line
fibers by aligning the ordered cut sections with integer coordinates on
each base cell. `LineParameterTriviality.lean` handles arbitrary fiber
dimension over the real line. `LineHardt.lean` restricts the ambient
homeomorphisms to the prescribed family and gives the product with an
actual reference fiber.

`HardtCompactification.lean` reduces the general 5.22 partition theorem
to compatible triangulation of closed bounded generic fibers in the
unit cube. It includes compression, restriction to the original family,
and globalization by a finite clopen cover of the type space.
`PrincipalFiberTriangulation.lean` proves the triangulation premise at
principal types. `GenericFrontierArrangement.lean` transfers a single
real-coefficient shear giving finite fibers on the generic frontier union.
`GenericTriangulationStep.lean` lifts through the projected triangulation by
assembling the frontier prisms uniformly on a large set. `Hardt.lean`
supplies the closed bounded generic triangulation premise in all dimensions
and proves Coste 5.22 as `OMinStructure.exists_hardt_partition`.

`HardtLocalCone.lean` proves Exercise 5.23 by trivializing the family on
small positive Euclidean distance levels. `HardtFiberTypes.lean` proves
the compatible fiber-type finiteness of 5.25. For 5.26,
`AlgebraicEmbeddingTypes.lean` applies this result to a coefficient family
and encodes finite systems of degree at most `d` by a single polynomial
of degree at most `2 * d`. `SemialgebraicEmbeddingTypes.lean` specializes
the result to the concrete semialgebraic structure.

For 5.24, `FunctionFamilyTriviality.lean` defines compatible domain and
range trivializations and obtains a finite partition from local ones.
`FunctionFamilyDescent.lean` descends a generic commuting diagram.
`ProjectedFamilyFrontiers.lean` and `ProjectedFamilyStacks.lean` construct
fiberwise compact frontier stacks by shearing the unmarked coordinates.
`CompactProjectedFamilyTriviality.lean` lifts the projected model by
induction. `FunctionFamilyCompactification.lean` transports the resulting
trivialization through the compressed graph. Two marked endpoint tracks
keep the open range interval available for decompression.
`FunctionHardt.lean` proves compatible triviality for scalar families
continuous on each fiber (5.24), finiteness of their topological types
(5.27), and the sparse polynomial application in an o-minimal expansion
defining real exponentiation (5.28). The proof of 5.24 in the notes uses
continuity in the graph-embedding step. `DiscontinuousFunctionFamily.lean`
gives a definable counterexample to the printed statement with marked
subfamilies and no continuity hypothesis. `DiscontinuousFunctionTypes.lean`
rules out the finite unmarked types in 5.27 under the same omission.
`FiniteDomainFunctionTriviality.lean` handles finite source fibers.

## Chapter 6

### Coste 6.1–6.5: One-Variable Smoothness

Secant slopes are definable in both arguments. Monotonicity gives the left
and right extended-real limits at every interior point of the domain.
The neighborhood formula for a definable relation proves definability of
the finite derivative graphs and the infinite limit loci. Strictly positive
one-sided derivatives imply strict increase for continuous functions on
an interval. `DerivativeExercise.lean` proves the extended-real supremum
formula in Exercise 6.3 with continuity and gives a discontinuous
counterexample to its assertion using only left derivatives.

The finite exceptional set for differentiability follows from the one-variable
monotonicity theorem and Mathlib's almost-everywhere differentiability theorem
for monotone functions. Iterating definability of the derivative proves
`C^k` regularity away from a finite set for each finite `k`, first for
scalar functions and then for curves. Curve velocities are definable on their
differentiability loci. Smooth Curve Selection uses a shorter parameter interval
to avoid the finite exceptional set at positive times.

### Coste 6.6–6.8

`ParametricLimits.lean`, `ParametricDerivatives.lean`, and
`CoordinatePartials.lean` prove definability of finite parametric limits
and coordinate partial derivatives. `DenseOpenSmoothness.lean` proves that
a definable scalar map or finite-dimensional vector map on an open definable
set is `C^k` on an open definable subset whose complement in the domain has
dimension below the ambient dimension.

`SmoothCells.lean` equips smooth cylindrical cells with graph charts over
open definable coordinate domains. `SmoothDecomposition.lean` proves adapted
smooth cylindrical decomposition with common prefix partitions and intrinsic
piecewise `C^k` regularity for definable scalar functions, for every finite
order. In the induction, smooth charts transport smaller-dimensional
decompositions and a smooth stack refines the ordered sections in each lift.

### Coste 6.9–6.10

`DefinableFDeriv.lean` proves definability of the scalar Fréchet derivative
relation and the coordinate gradient on open definable sets.
`CellTangents.lean` defines chart-independent tangent spaces and identifies
the tangent vectors realized by curves, including derivatives at accumulation
times of returns to the cell. `DefinableTangents.lean` proves that the tangent
and normal bundles are definable and constructs the smooth bundle
parametrization and definable intrinsic differential.
`TangentExerciseStatements.lean` gives the distinct-endpoint secant formula
on positive-dimensional manifolds and the tangent map into the tangent
bundle of the real line.

### Coste 6.11

`ManifoldTubularNeighborhood.lean` proves that a definable smooth
manifold of order at least two has a definable tubular neighborhood
with a smooth Euclidean radius. It uses a definable normal bundle
from the scaled-secant tangent formula and a smooth positive minorant
of the admissible radii. The inverse of normal addition is smooth of
one less order. `RetractionDerivative.lean` identifies the differential
of the normal retraction with the orthogonal tangent projection in
free-coordinate charts.
`NormalAdditionC1.lean` gives a definable graph of
`x ↦ x * sqrt |x|` with noninjective normal addition in every neighborhood
of its zero section. `C1TubularObstruction.lean` exhibits a closed definable
`C^1` manifold with this obstruction for every continuous positive radius.
`DefinableEuclideanDistance.lean` gives unique Euclidean nearest points
on a tube and calculates the gradient of squared distance there.
`DistanceHessian.lean` identifies the derivative of that gradient
on the manifold with twice the orthogonal normal projection and
identifies its kernel with the tangent space.

`DifferentialRank.lean` proves definability of rank loci and a dimension
bound on the image of the critical locus. `IntrinsicGradient.lean` constructs
orthogonal tangent projections and definable intrinsic gradients on smooth cells.

### Smooth charts and partitions of unity

`SmoothCellNormalization.lean` gives a definable diffeomorphism of each
smooth cylindrical cell with the Euclidean space of its dimension.
`FiniteSmoothAtlas.lean` gives a finite free-coordinate atlas for any
positive-order definable smooth manifold. `ManifoldImmersionCharts.lean`
identifies that manifold model with local definable immersion charts.
`SmoothPartitionOfUnity.lean`
constructs a definable finite-order smooth partition of unity subordinate
to a finite definable open cover.

### Coste 6.12–6.15

`ManifoldClosedEmbedding.lean` proves the closed graph embedding for a
locally closed smooth manifold. `SmoothCutoff.lean` constructs the translated
finite-order cutoff with strict increase on its transition interval.
`DefinableCompactness.lean` chooses a definable path realizing all sufficiently
small positive values and proves the positive lower-bound consequence over
the reals. `OrderedDefinableCompactness.lean` derives the same implication
from fiber choice and finite point and interval pieces over a densely ordered
base with its order topology. The closed-manifold tubular result follows
from 6.11 for order at least two.

### Coste 6.16–6.19

`SmoothDefiningEquations.lean` gives smooth equations for cells away
from their closure remainders. `ClosedSetEquation.lean` produces
continuous definable equations for closed definable sets that are
smooth off the zero set. `TubularSublevelClosure.lean` proves closure of
the capped normal sublevel after adjoining the missing boundary in 6.16.
`ClosedDefinableEmbedding.lean` lifts locally
closed definable sets to closed graphs, and `SmoothProjection.lean`
realizes each definable set as a coordinate projection of a globally
defined finite-order smooth zero set with one extra variable.

## Verification Invariants

At every retirement:

- `lake build` terminates successfully;
- `LeanOMIN/` remains free of `sorry` and `admit`;
- public theorem names and signatures remain unchanged;
- the removed field name has no remaining references;
- no theorem-shaped replacement assumption is introduced.

## Next Parallel Proof Tasks

1. Prove that the characteristic polynomial of a symmetric matrix over a
   real closed ordered field splits.
2. Extend the trace and conjugate-pair parts of the Hermite signature
   formula to arbitrary real closed fields.
