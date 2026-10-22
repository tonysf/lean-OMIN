# One-Variable Helper Map

This document maps the completed one-variable proof to its Lean modules and
principal internal declarations. It replaces the former speculative helper
inventory: Coste 2.2 and the local-pattern argument are implemented, not future
work.

Internal declarations remain chapter-local unless a later proof needs them.
The stable public surface is still
`OMinStructure.monotonicity` and
`OMinStructure.oneVarEventuallyContinuous`.

## H1. Interval and One-Dimensional O-Minimal Helpers

`LeanOMIN/Chapter2/Monotonicity.lean` contains:

- open-interval shrinking and finite-set isolation;
- the finite-or-contains-`Ioo` dichotomy for definable subsets of `ℝ`;
- definable images and preimages used by scalar maps;
- one-dimensional definable interior and frontier;
- finiteness of `A \ interior A` and of the frontier;
- constancy on connected intervals disjoint from a finite frontier.

These results are shared by Coste 2.2, the continuity refinement, and the
subdivision proof.

`LeanOMIN/Chapter2/Subdivision.lean` packages finite ordered breakpoints as:

- `RealSubdivision`;
- `RealSubdivision.gap` and `RealSubdivision.breakpoints`;
- `subdivisionOfFinset`;
- `RealSubdivision.exists_mem_gap_of_mem_Ioo_not_mem_breakpoints`;
- `RealSubdivision.gap_subset_exactly_one_of_three`.

The representation has `n` interior breakpoints and `n + 1` nonempty gaps, so
`n = 0` is handled by the same API.

`LeanOMIN/Chapter2/SubdivisionRefinement.lean` proves that every gap of a
subdivision whose breakpoint set contains an older one lies inside a gap of
the older subdivision.

## H2. Finite Fibers and the Selector

The finite-fiber stack in `Monotonicity.lean` proves:

- absence of a constant subinterval forces every fiber to be finite;
- the image is infinite and therefore contains an interval;
- the minimum of a finite nonempty fiber is definable;
- the selector is a right inverse;
- the selector image contains an interval on which the original map is
  injective.

This completes Coste 2.2's injective-subinterval stage. No definable-choice
axiom is used: the selector is constructed from the order on `ℝ`.

## H3. Local `Φ` Patterns

`Monotonicity.lean` defines the four local sign patterns and proves their
definability and cover on an injective interval. Its globalization endpoints
are:

- `strictMonoOn_of_locPattern_mp`;
- `strictAntiOn_of_locPattern_pm`.

The same module contains the right/left drop sets, their definable interiors,
interval-start/end sets, and the `sInf`/`sSup` barrier lemmas used in the
boundary argument.

`LeanOMIN/Chapter2/CrossPatterns.lean` supplies the explicit endpoint encoding
for the two cross patterns:

- `crossPattern_pm_iff_exists_endpoints`;
- `crossPattern_mp_iff_exists_endpoints`;
- `definable_crossPatternPMSet`;
- `definable_crossPatternMPSet`.

The encoding uses coordinate lifting and projection, so definability follows
from the primitive `OMinStructure` closure operations.

## H4. Coste 2.2 Boundary and Reflection

`LeanOMIN/Chapter2/Coste22.lean` contains the completed contradiction:

- `exists_Ioo_subset_locPatternPP_and_injOn_of_infinite` retains injectivity
  while shrinking a hypothetical infinite `Φ+,+` locus;
- `exists_crossPattern_pm_at_sInf_dropRightInterior` constructs `Ψ+,−` at
  `sInf (interior Cₓ)`;
- `crossPatternPMSet_infinite_of_right_cofinal` and
  `exists_Ioo_subset_crossPatternPM_of_locPatternPP_and_injOn` produce a
  `Ψ+,−` interval;
- `definableMapOf_reflect_domain`, `locPattern_pp_reflect_domain`, and
  `crossPattern_pm_reflect_domain` transport the argument through
  `t ↦ f(-t)`;
- `finite_locPatternPPSet_of_injOn` proves finiteness of `Φ+,+`;
- `finite_locPatternMMSet_of_injOn` obtains the `Φ−,−` case by output
  negation;
- `exists_strictMonoOn_or_strictAntiOn_Ioo_of_injOn` removes the two finite
  loci and globalizes one remaining cross pattern;
- `coste22_exists_strictMonotoneOn_Ioo` combines this with injectivity
  extraction.

This is the intended boundary-and-reflection proof. The older attempted
`sSup rightAboveSet` route is not a pending obligation.

## H5. Continuity in Coste 2.2

`LeanOMIN/Chapter2/Coste22Continuity.lean` provides:

- `exists_continuous_strictMonoOn_Ioo`;
- `exists_continuous_strictAntiOn_Ioo`;
- `continuousOn_of_subsingleton_image`;
- `coste22_exists_continuous_const_or_strictMonotoneOn_Ioo`.

The proof first chooses an open interval strictly inside the image and then
chooses preimages of its interior values. It does not assume that endpoints of
an open image interval have preimages.

## H6. Local Behavior and Subdivision

`LeanOMIN/Chapter2/LocalConstantLocus.lean` defines
`LocallyConstantOnIooAt` and `localConstantLocus`, with definability and
openness proved by explicit endpoint and violation sets.

`LeanOMIN/Chapter2/MonotonicitySubdivision.lean` adds:

- `localIncreasingLocus` and `localDecreasingLocus`;
- definability, openness, ambient membership, and pairwise disjointness of the
  three behavior loci;
- globalization of each local behavior over a connected gap;
- `RealSubdivision.GapOrderBehavior`;
- the finite-bad-set bridge
  `monotonicity_finiteBad_of_behaviorSubdivision`.

Coste 2.2 makes the complement of the three loci finite. Sorting that
complement gives the order-behavior subdivision.

Strict monotonicity alone does not justify continuity. The implementation
therefore uses `LeanOMIN/Chapter2/StrictMonotoneContinuity.lean`:

- `strictMonotoneContinuityExceptionSet` records points whose image value lies
  outside the image interior;
- the exception set is finite on an injective definable interval;
- outside it, strict increase or decrease gives `ContinuousAt`.

Refining by these finite exceptions gives continuous increasing/decreasing
gaps; constant gaps are continuous directly.

## H7. Endpoint Limits

`LeanOMIN/Chapter2/EndpointLimits.lean` proves the six scalar cases in `EReal`:

- right and left limits for `StrictMonoOn`;
- right and left limits for `StrictAntiOn`;
- right and left limits for a subsingleton image.

`RealSubdivision.exists_limitAt_leftEndpoint_EReal` uses the first gap, and
`RealSubdivision.exists_limitAt_rightEndpoint_EReal` uses the last gap. The
last-gap indexing also covers a subdivision with no interior breakpoint.

`RealSubdivision.exists_endpointLimits_EReal_of_gapOrderBehavior` in
`LeanOMIN/Chapter2/OneVariableConsequences.lean` packages both endpoints.

## H8. Vector Eventual Continuity

`LeanOMIN/Chapter2/CoordinateEval.lean` proves:

- `OMinStructure.definableCoordinateEval`;
- `OMinStructure.definableMap_coordinate`.

`LeanOMIN/Chapter2/VectorEventuallyContinuous.lean` provides:

- `exists_common_Ioo_continuousOn_of_coordinatewise`;
- `OMinStructure.vectorEventuallyContinuous_of_scalar`.

For positive dimension, the common interval uses the finite infimum of the
positive coordinate radii. For `Rn 0`, it uses radius `1` and the vacuous
`continuousOn_pi` proof.

`RealSubdivision.exists_continuousOn_Ioo_right_of_gapwise` in
`OneVariableConsequences.lean` supplies the scalar theorem from the first
continuous subdivision gap.

## Interface Result

`LeanOMIN/Ominimal.lean` re-exports the proved results under the unchanged
names:

- `OMinStructure.monotonicity`;
- `OMinStructure.oneVarEventuallyContinuous`.

The corresponding fields have been removed from `OMinStructure`. The five
remaining theorem-shaped fields are:

- `uniformFiniteness_axiom`;
- `cellDecomposition_axiom`;
- `piecewiseContinuity_axiom`;
- `definableChoice_axiom`;
- `curveSelection_axiom`.

## Next Consumer

The next work is the Chapter 2 simultaneous induction. It should reuse:

- the proved scalar monotonicity theorem in the open-box step of Piecewise
  Continuity;
- finite-frontier and interval helpers where one-dimensional fibers appear;
- subdivision endpoint and connected-gap APIs in the dimension-one base case.

Begin with the cell preliminaries and the normalized-fiber/good-locus layer for
Uniform Finiteness.
