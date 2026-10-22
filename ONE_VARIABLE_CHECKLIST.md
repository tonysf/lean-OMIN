# One-Variable Completion Checklist

This document records the completed proof tranche behind Coste 2.2, Coste 2.1,
Exercise 2.3, and the exported theorem
`OMinStructure.oneVarEventuallyContinuous`.

The implementation details and principal theorem names are indexed in
[`ONE_VARIABLE_HELPERS.md`](ONE_VARIABLE_HELPERS.md).

## Outcome

- [x] Coste 2.2 is proved.
- [x] Coste 2.1 is proved in finite-subdivision form.
- [x] The existing finite-bad-set theorem `OMinStructure.monotonicity` is
  derived from the subdivision theorem without changing its signature.
- [x] Both one-sided endpoint limits are proved in `EReal`.
- [x] Scalar eventual continuity is lifted coordinatewise to `Rn n`.
- [x] `Rn 0` is handled separately.
- [x] The former monotonicity structure field is removed.
- [x] The former one-variable eventual-continuity structure field is removed.
- [x] No replacement theorem-shaped assumption is introduced.

The five theorem-shaped `OMinStructure` fields still in scope are:

- `uniformFiniteness_axiom`
- `cellDecomposition_axiom`
- `piecewiseContinuity_axiom`
- `definableChoice_axiom`
- `curveSelection_axiom`

They belong to the Chapter 2 induction and Chapter 3 stages, not to this
completed checklist.

## Completed Proof Order

### T1. Interval, definable-interior, and finite-set support

- [x] Extract smaller nonempty open intervals.
- [x] Prove the finite-or-contains-an-interval dichotomy for definable subsets
  of `ℝ`.
- [x] Define one-dimensional definable interior and frontier.
- [x] Prove the frontier and the difference from the interior are finite.
- [x] Prove side-constancy on connected intervals avoiding a finite frontier.
- [x] Sort a finite bad set together with both endpoints into a
  `RealSubdivision`.
- [x] Cover the complement of the breakpoints by pairwise disjoint nonempty
  gaps, including the no-interior-breakpoint case.

### T2. Finite-fiber selection and injectivity

- [x] A fiber is finite when no nonempty subinterval is constant.
- [x] The image is infinite in the same case.
- [x] The minimum of each finite nonempty fiber is selected definably.
- [x] The selector is a right inverse on its domain.
- [x] Its image yields a nonempty interval on which the original map is
  injective.

### T3. Local pattern infrastructure

- [x] Define and prove definability of the four local `Φ` patterns.
- [x] Prove their exhaustive four-way cover on an injective interval.
- [x] Define the cross-pattern `Ψ+,−` and `Ψ−,+` loci through explicit
  endpoint witnesses.
- [x] Prove the required domain-reflection and output-negation lemmas.
- [x] Package the right- and left-drop sets, interiors, interval endpoints, and
  barrier lemmas.

### T4. Finiteness of the same-sign patterns

- [x] Strengthen the extracted `Φ+,+` interval so injectivity is retained.
- [x] For `Cₓ = {y | x < y ∧ f y < f x}`, use
  `sInf (interior Cₓ)` to produce a `Ψ+,−` boundary point.
- [x] Prove the `Ψ+,−` locus is definable and infinite under the contrary
  hypothesis, then extract a nonempty interval from it.
- [x] Reflect the domain with `h(t) = f(-t)` to obtain the incompatible
  `Ψ−,+` behavior.
- [x] Deduce finiteness of `Φ+,+`.
- [x] Obtain finiteness of `Φ−,−` by output negation.

This is the completed Coste boundary-and-reflection argument; the earlier
`sSup rightAboveSet` route is not an outstanding task.

### T5. Strict monotonicity and Coste 2.2

- [x] Remove the two finite same-sign loci from the four-pattern cover.
- [x] Extract an interval carrying only `Φ−,+` or `Φ+,−`.
- [x] Globalize the local pattern to `StrictMonoOn` or `StrictAntiOn`.
- [x] For continuity, first choose values strictly inside an open subinterval
  of the image and only then choose their preimages.
- [x] Restrict to the resulting domain interval and prove continuity there.
- [x] Combine this with the locally constant case to prove Coste 2.2.

No endpoint of an open image interval is incorrectly assigned a preimage.

### T6. Coste 2.1 in subdivision form

- [x] Define the open local-constant, local-increasing, and local-decreasing
  loci.
- [x] Prove the three loci definable and pairwise disjoint.
- [x] Prove their complement finite: an infinite complement would contain an
  interval contradicting Coste 2.2.
- [x] Build a subdivision from the finite complement.
- [x] Use connectedness to put every gap in exactly one behavior locus.
- [x] Globalize local constancy and local strict monotonicity across a gap.
- [x] Refine strict gaps by their finite image-frontier exception sets so that
  every final gap is continuous.
- [x] Exercise constant, increasing, and decreasing gaps, as well as an empty
  interior bad set.

### T7. Public monotonicity API

- [x] Add subdivision points and continuity exceptions to one finite bad set.
- [x] For every good point, select a symmetric interval inside its unique gap.
- [x] Restrict continuity and the gap behavior to that interval.
- [x] Preserve the public theorem name and statement.

### T8. Endpoint limits

- [x] Prove the `EReal` right limit on the first gap.
- [x] Prove the `EReal` left limit on the last gap.
- [x] Cover increasing, decreasing, and constant gaps.
- [x] Cover a subdivision with no interior breakpoints.

### T9. Scalar and vector eventual continuity

- [x] Obtain scalar continuity immediately to the right of the endpoint from
  the first subdivision gap.
- [x] Prove coordinate evaluation is definable.
- [x] Apply scalar eventual continuity to every coordinate.
- [x] For `n > 0`, take the finite minimum of the positive radii.
- [x] For `Rn 0`, use radius `1` and the vacuous product continuity proof.
- [x] Combine coordinates with `continuousOn_pi`.
- [x] Preserve the public theorem name and statement.

## Module Map

- Core helper stack: `LeanOMIN/Chapter2/Monotonicity.lean`
- Cross patterns and Coste 2.2:
  `CrossPatterns.lean`, `Coste22.lean`, `Coste22Continuity.lean`
- Subdivision and behavior loci:
  `Subdivision.lean`, `SubdivisionRefinement.lean`,
  `LocalConstantLocus.lean`, `StrictMonotoneContinuity.lean`,
  `MonotonicitySubdivision.lean`
- Endpoint and vector consequences:
  `EndpointLimits.lean`, `CoordinateEval.lean`,
  `VectorEventuallyContinuous.lean`, `OneVariableConsequences.lean`
- Public interface: `LeanOMIN/Ominimal.lean`

## Verification Record

- [x] Focused elaboration passes for the one-variable modules.
- [x] A terminating `lake build` passes.
- [x] `git diff --check` passes.
- [x] No `sorry` or `admit` is introduced.
- [x] No warning beyond the six pre-existing `unnecessarySimpa` warnings is
  introduced.
- [x] The two retired field names have no remaining references.
- [x] Exactly five theorem-shaped structure fields remain.

## Immediate Follow-On

The next frontier is the simultaneous Chapter 2 induction, starting with cell
preliminaries and Uniform Finiteness (Coste 2.9), followed by Cell
Decomposition (2.10) and Piecewise Continuity (2.12). See
[`ROADMAP.md`](ROADMAP.md).
