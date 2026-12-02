# LeanOMIN

Lean 4 formalization of Michel Coste's lecture notes on o-minimal geometry,
with a longer-term goal of supporting work on first-order optimization.

## Scope

This repository develops reusable infrastructure for definable sets, definable
maps, and o-minimal geometry over the reals. Coste's Curve Selection Lemma
(Theorem 3.2) is proved from split cell decomposition. The development follows
Coste's simultaneous induction for Uniform Finiteness, Cell Decomposition,
and Piecewise Continuity.

The development is library-first. Where Coste's exposition does not align
directly with Mathlib APIs, the formalization uses a mathematically equivalent
Lean-friendly statement.

## Current Status

- `lake build` passes, and `LeanOMIN/` is `sorry`-free.
- Every semialgebraic set is definable in an o-minimal expansion of the reals.
  The one-dimensional semialgebraic sets are exactly finite unions of points
  and open intervals. Finite systems of affine equalities and strict
  inequalities with polynomial coefficients admit semialgebraic projection
  in one coordinate. A single quadratic equation admits the same projection
  over any real closed field. The Tarski–Seidenberg theorem over `ℝ` gives
  semialgebraic projection along every finite coordinate block and yields
  the concrete semialgebraic o-minimal structure. Coste's bounded-degree
  finiteness theorem for algebraic set embeddings is specialized to it.
- The one-variable package is proved:
  - Coste 2.2, including finite-fiber selection, the `Φ`/`Ψ` boundary and
    reflection argument, strict monotonicity on a subinterval, and continuity
    after restricting to interior image values;
  - Coste 2.1 in finite-subdivision form, with continuous constant,
    strictly-increasing, or strictly-decreasing behavior on every gap;
  - one-sided endpoint limits in `EReal`;
  - scalar and finite-dimensional vector eventual continuity, including
    `Rn 0`.
- The exported theorem signatures `OMinStructure.monotonicity` and
  `OMinStructure.oneVarEventuallyContinuous` are unchanged and now have proved
  bodies. Their former structure fields have been removed.
- The Chapter 2 preliminaries include definable homeomorphisms from recursive
  cells to `Rn d`, density of full-dimensional cells, and finite fiber
  frontiers.
- `Chapter2Induction.lean` proves Uniform Finiteness, decomposition into
  recursive cylindrical cells, and Piecewise Continuity in all dimensions.
  The strengthened witnesses include a common decomposition at each prefix
  dimension. Split decompositions supply selectors for any final coordinate block.
- The exported Definable Choice and Curve Selection theorems use this
  decomposition and the one-variable continuity theorem.
- `OMinStructure` requires definability of real addition and multiplication.
  The former Uniform Finiteness, Cell Decomposition, and Piecewise
  Continuity fields are now proved theorems with their original signatures.

- Definable sets have finitely many definable connected components. Points
  of the same component can be joined by a definable path within it. One
  bound works for the number of components in every fiber of a definable family
  and for all affine sections of a fixed definable set (Coste 3.13).
- Dimension is defined by definable injections, with `⊥` for the empty set.
  It agrees with cell dimension and satisfies the image, union, product,
  and fiber dimension formulas. The closure preserves dimension, and the
  closure remainder of a nonempty definable set has strictly smaller dimension.
- Scalar functions and finite-dimensional curves on open definable subsets
  of the line are `C^k` away from a finite set for each finite `k`.
  Scalar derivatives and curve velocities are definable on their
  differentiability loci. Curve Selection admits a `C^k` curve at positive times.
- Coste's good-coordinate construction makes a family of projections
  finite-to-one by a single definable polynomial shear. Finite-fiber
  graph extension and compatible finite rational triangulation of closed
  bounded definable sets are proved in every dimension. Continuous
  definable functions on compact definable sets have triangulations
  that make the functions affine on simplices. The triangulation results
  also give local Euclidean conic structure and triviality over small
  positive sublevels.
- The space of definable types is compact Hausdorff with a clopen basis.
  At each type, definable germs form a real closed ordered field. Generic
  fibers preserve Boolean operations, products, projections, and
  polynomial equations. Formula transfer relates them to the real fibers,
  and definable maps, continuity, and homeomorphisms descend on large
  parameter sets. Simplicial complexes extend to the germ field with the
  same face incidence.
- Hardt's theorem gives a finite definable partition of an arbitrary base
  with compatible product homeomorphisms on every piece. The proof uses
  triangulation of closed bounded generic fibers. The finiteness of compatible
  fiber types and of bounded-degree algebraic embedding types follows.
- Scalar families continuous on each fiber admit compatible domain and range
  trivializations over a finite definable partition. This gives finite
  topological function types and the sparse polynomial result in an o-minimal
  expansion defining the real exponential. A discontinuous family shows
  why Coste 5.24 and 5.27 need continuity.
- Definable sets admit adapted `C^k` cylindrical decompositions for every
  finite `k`. Definable scalar functions are intrinsically `C^k` on the
  cells of such a decomposition. On an open definable domain, scalar and
  vector-valued maps are `C^k` away from a lower-dimensional definable set.
- Smooth cells have definable tangent and normal bundles and a definable
  intrinsic gradient and a rank-sensitive bound on the dimension of images.
  A definable set has Lebesgue measure zero exactly when its dimension is
  below the ambient dimension.
- A definable smooth manifold of order at least two has a definable
  tubular neighborhood with a smooth radius. The normal addition map has a
  definable inverse of one less order. On a tube the Euclidean nearest
  point is unique, and the Hessian of squared distance on the manifold is
  twice the normal projection. A definable `C^1` graph shows the
  obstruction to this construction at order one.
- Definable smooth manifolds have finite free-coordinate atlases.
  Finite definable open covers admit definable finite-order smooth
  partitions of unity.
- Definable sets are coordinate projections of zero sets of globally
  definable finite-order smooth functions. Closed definable sets have
  continuous definable equations that are smooth off their zero sets.
## Roadmap

The detailed backward proof roadmap lives in [`ROADMAP.md`](ROADMAP.md).

1. Formalize a concrete semialgebraic o-minimal structure over `ℝ` for
   examples and bounded-degree algebraic embedding types.
2. Extend the geometry where the notes use an arbitrary real closed field.

## Repository Layout

- `LeanOMIN.lean`: top-level import.
- `LeanOMIN/Basic.lean`: coordinates, encodings, products, graphs, and
  projection helpers.
- `LeanOMIN/Ominimal/Core.lean`: primitive definability and the real-field
  operations.
- `LeanOMIN/Chapter1/`: semialgebraic sets, line decomposition, and
  real closedness from one-dimensional o-minimality.
- `LeanOMIN/Chapter2/`: proved one-variable, cell, and ordered fiber
  infrastructure for the Chapter 2 induction.
- `LeanOMIN/Chapter3/`: Definable Choice, Curve Selection, connected components,
  and dimension.
- `LeanOMIN/Chapter4/`: good coordinates, finite-fiber extension, and
  triangulation.
- `LeanOMIN/Chapter5/`: types, ordered fields of definable germs, and
  generic-fiber transfer.
- `LeanOMIN/Chapter6/`: definable derivatives, smooth curve selection,
  smooth decomposition, tangent and normal bundles, and tubular neighborhoods.
- `LeanOMIN/Ominimal.lean`: public re-export surface and stable theorem names.
- `LeanOMIN/Examples.lean`: interface sanity checks.
- `OMIN.pdf`: reference copy of Coste's lecture notes.

## Building from a fresh checkout

Install Git and [Elan](https://github.com/leanprover/elan#installation), the
Lean toolchain manager. Use the commands below with Elan's `lake` on your `PATH`.

```bash
git clone https://github.com/tonysf/lean-OMIN.git
cd lean-OMIN
lake exe cache get
lake build
```

Elan selects Lean `v4.30.0-rc1` from `lean-toolchain`. Lake uses the checked-in
`lake-manifest.json` to fetch the pinned Mathlib revision and its dependencies.
The cache step downloads prebuilt Mathlib artifacts for a faster build. If the
cache is unavailable, `lake build` can compile the dependencies from source.
Use `lake update` when you intend to change the dependency pins.
