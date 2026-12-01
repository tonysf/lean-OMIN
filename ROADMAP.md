# Backward Roadmap to Coste 3.2

This roadmap tracks the proof path to Coste's Curve Selection Lemma
(Theorem 3.2) over the abstract `OMinStructure` interface.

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

`LeanOMIN/Ominimal/Core.lean` contains primitive definability operations and
the five theorem-shaped fields that still remain:

1. `uniformFiniteness_axiom`
2. `cellDecomposition_axiom`
3. `piecewiseContinuity_axiom`
4. `definableChoice_axiom`
5. `curveSelection_axiom`

Their stable exported theorem names are:

- `uniformFiniteness`
- `cellDecomposition`
- `piecewiseContinuity`
- `definableChoice`
- `curveSelection`

No replacement field should be added for an intermediate result. Each field is
removed only after its exported theorem has a proved body.

## Dependency Order

1. Complete the cell preliminaries needed by the Chapter 2 induction.
2. Prove Uniform Finiteness, Cell Decomposition, and Piecewise Continuity
   simultaneously by dimension.
3. Derive Definable Choice from split cell decomposition.
4. Derive Curve Selection from definable choice and the proved one-variable
   eventual-continuity theorem.

The one-variable package is no longer on the critical path as an assumption;
it is proved input to steps 2 and 4.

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

The induction step may use all three results in smaller dimensions. In
dimension one, o-minimality supplies the decomposition and the proved
monotonicity theorem supplies piecewise continuity.

### Cell preliminaries

Before the induction, finish the constructor-level API for `CellOf` and
`SplitCellOf`:

- projections of graph and band cells;
- definability of graph and band carriers;
- explicit homeomorphisms with `Rn d`;
- the open/full-dimensional criterion and density of full-dimensional cells;
- definable connectedness of cells;
- disjointness and selector data for split cells.

These facts support lower-dimensional transport and constancy arguments in all
three induction components.

### Coste 2.9: Uniform Finiteness

For definable `A ⊆ Rn (n - 1) × ℝ` with finite fibers, prove a uniform bound on
their cardinalities.

Proof plan:

1. normalize fibers into `(-1,1)` by an explicit definable homeomorphism;
2. define the ordered fiber functions and the definable good, bad, and normal
   loci;
3. use lower-dimensional piecewise continuity to prove density of the good
   locus;
4. adapt a lower-dimensional cdcd to that locus;
5. use cell connectedness to make fiber cardinality constant on
   full-dimensional cells;
6. transport lower-dimensional cells through their cell homeomorphisms and
   apply the induction hypothesis.

This retires `uniformFiniteness_axiom`.

### Coste 2.10: Cell Decomposition

For finitely many definable subsets of `Rn n`, construct a `SplitCdcdOf` adapted
to them.

Proof plan:

1. form the definable boundary family over `Rn (n - 1)`;
2. use `UF_n` to bound and enumerate boundary fibers by ordered graph
   functions;
3. partition the base by the finite graph/band membership type;
4. use `CDCD_(n-1)` and `PC_(n-1)` so every boundary section is continuous on
   each base cell;
5. build graph and band cells and attach their explicit selectors.

Returning the split form here is deliberate: Chapter 3 reuses its selectors.
This retires `cellDecomposition_axiom`.

### Coste 2.12: Piecewise Continuity

For definable `f : A → ℝ`, construct a cdcd adapted to `A` on whose cells
`f` is continuous.

Proof plan:

1. prove the open-box case using the one-variable monotonicity theorem in the
   last coordinate;
2. combine continuity in base variables with monotone last-coordinate slices;
3. adapt `CDCD_n` to the continuity locus;
4. transport lower-dimensional cells through their homeomorphisms and apply
   the induction hypothesis.

This retires `piecewiseContinuity_axiom` and completes the Chapter 2 induction
package.

## Chapter 3

### Coste 3.1: Definable Choice

Apply split cell decomposition to a definable subset of `Rn m × Rn n` and keep
the cells contained in the target set. Disjoint cell carriers can have
overlapping projected domains. Use the list order to assign each base
point to the first cell whose domain contains it. Restrict each stored selector
to its assigned definable piece and glue the selectors over those disjoint
pieces. First prove the one-coordinate case and iterate it for general `n`.

This retires `definableChoice_axiom`.

### Coste 3.2: Curve Selection

For definable `A ⊆ Rn n` and `b ∈ closure A`:

1. define `X = {(t,x) | x ∈ A ∧ ‖x-b‖ < t}`;
2. prove its projection is `Ioi 0`;
3. apply definable choice to obtain `δ(t) ∈ A` with `‖δ(t)-b‖ < t`;
4. use the proved vector eventual-continuity theorem on `(0,ε)`;
5. extend at zero with value `b` and rescale to `[0,1)`.

This retires `curveSelection_axiom` and reaches the present target milestone.

## Verification Invariants

At every retirement:

- `lake build` terminates successfully;
- `LeanOMIN/` remains free of `sorry` and `admit`;
- public theorem names and signatures remain unchanged;
- the removed field name has no remaining references;
- no theorem-shaped replacement assumption is introduced.

## Immediate Next Action

Begin the Chapter 2 induction package with the missing cell preliminaries and
the `UF_n` definitions: normalized fibers, ordered fiber functions, and the
good/bad/normal loci.
