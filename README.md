# LeanOMIN

Lean 4 formalization of Michel Coste's lecture notes on o-minimal geometry.

## Scope

This repository develops reusable infrastructure for definable sets, definable
maps, and o-minimal geometry over the reals. The next major target is Coste's
Curve Selection Lemma (Theorem 3.2), reached through the Chapter 2 induction
package and definable choice.

The development is library-first. Where Coste's exposition does not align
directly with Mathlib APIs, the formalization uses a mathematically equivalent
Lean-friendly statement.

## Current Status

- `lake build` passes, and `LeanOMIN/` is `sorry`-free.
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
- Five theorem-shaped `OMinStructure` fields remain explicit:
  - `uniformFiniteness_axiom`
  - `cellDecomposition_axiom`
  - `piecewiseContinuity_axiom`
  - `definableChoice_axiom`
  - `curveSelection_axiom`

The immediate frontier is the simultaneous Chapter 2 induction, beginning
with Uniform Finiteness (Coste 2.9), then Cell Decomposition (2.10) and
Piecewise Continuity (2.12). Definable Choice (3.1) and Curve Selection (3.2)
follow.

## Roadmap

The detailed backward proof roadmap lives in [`ROADMAP.md`](ROADMAP.md).

1. Prove the Chapter 2 induction package and retire its three theorem-shaped
   fields.
2. Derive Definable Choice and Curve Selection and retire the final two fields.
3. Add a concrete semialgebraic or o-minimal instance over `ℝ`.
4. Continue through the later chapters of Coste's notes.

## Repository Layout

- `LeanOMIN.lean`: top-level import.
- `LeanOMIN/Basic.lean`: coordinates, encodings, products, graphs, and
  projection helpers.
- `LeanOMIN/Ominimal/Core.lean`: primitive o-minimal interface and the five
  remaining theorem-shaped fields.
- `LeanOMIN/Chapter2/`: proved one-variable infrastructure and the future
  Chapter 2 induction package.
- `LeanOMIN/Ominimal.lean`: public re-export surface and stable theorem names.
- `LeanOMIN/Examples.lean`: interface sanity checks.
- `OMIN.pdf`: local reference copy of Coste's lecture notes.

## Building

```bash
lake build
```

The required Lean toolchain is pinned in `lean-toolchain`.
