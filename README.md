# LeanOMIN

Lean 4 formalization of [Michel Coste’s *An Introduction to O-Minimal Geometry*](OMIN.pdf),
with checked results from all six chapters over the real field.

**Tarski–Seidenberg over ℝ is proved in arbitrary finite dimensions.** If
$A \subseteq \mathbb{R}^{m+n}$ is semialgebraic, its projection onto the first
$m$ coordinates is semialgebraic. In Lean this is
[`LeanOMIN.IsSemialgebraic.prefixProjection`](LeanOMIN/Chapter1/HermiteSignature.lean#L128).
The proof is sorry-free. It uses the
[Hermite signature formula](LeanOMIN/Chapter1/HermiteSignature.lean#L118)
and yields a [concrete semialgebraic o-minimal structure](LeanOMIN/Chapter1/SemialgebraicStructure.lean#L207).

[![Lean CI](https://github.com/tonysf/lean-OMIN/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/tonysf/lean-OMIN/actions/workflows/lean_action_ci.yml)

## Use the projection theorem

```lean
import LeanOMIN.Chapter1.HermiteSignature

open LeanOMIN

example {m n : ℕ} {A : Set (Rn (m + n))} (hA : IsSemialgebraic A) :
    IsSemialgebraic (prefixProjection m n A) :=
  hA.prefixProjection

#print axioms LeanOMIN.IsSemialgebraic.prefixProjection
-- [propext, Classical.choice, Quot.sound]
```

`Rn n` denotes `Fin n → ℝ`. Use `import LeanOMIN` for the whole library.
The geometric results apply to any o-minimal expansion of the ordered real
field, represented in Lean by [`OMinStructure`](LeanOMIN/Ominimal/Core.lean#L110).

## Verified results by chapter

| Coste chapter | Results and Lean entry points |
| --- | --- |
| **1. O-minimal structures** | [Tarski–Seidenberg](LeanOMIN/Chapter1/HermiteSignature.lean#L128), [one-dimensional semialgebraic sets](LeanOMIN/Chapter1/SemialgebraicLine.lean), and [`OMinStructure.semialgebraic`](LeanOMIN/Chapter1/SemialgebraicStructure.lean#L207). |
| **2. Cell decomposition** | [Monotonicity](LeanOMIN/Ominimal.lean#L162) and the [simultaneous proof of uniform finiteness, cylindrical cell decomposition, and piecewise continuity](LeanOMIN/Chapter2/Chapter2Induction.lean#L51) in all dimensions. |
| **3. Components and dimension** | [Definable choice and curve selection](LeanOMIN/Ominimal.lean#L207), [finitely many connected components](LeanOMIN/Chapter3/ConnectedComponents.lean#L117) with a [uniform bound in definable families](LeanOMIN/Chapter3/CellFibers.lean#L201), [fiber dimension](LeanOMIN/Chapter3/FiberDimension.lean), and [dimension of closures and their remainders](LeanOMIN/Chapter3/ClosureDimension.lean#L45). |
| **4. Triangulation** | Compatible triangulation of [closed bounded definable sets](LeanOMIN/Chapter4/DefinableTriangulation.lean#L52) and [continuous definable functions on them](LeanOMIN/Chapter4/FunctionTriangulation.lean#L116), and [local conic structure](LeanOMIN/Chapter4/LocalConicEuclidean.lean#L58). |
| **5. Generic fibers** | [Formula transfer](LeanOMIN/Chapter5/FiberTransfer.lean), [Hardt triviality for sets](LeanOMIN/Chapter5/Hardt.lean#L34), [triviality for fiberwise continuous scalar families](LeanOMIN/Chapter5/FunctionHardt.lean#L35), and [finiteness of semialgebraic embedding types of real algebraic sets](LeanOMIN/Chapter5/SemialgebraicEmbeddingTypes.lean#L32) at fixed ambient dimension and degree bound. |
| **6. Smoothness** | [Smooth cell decomposition and piecewise regularity](LeanOMIN/Chapter6/SmoothDecomposition.lean#L142) at every finite order, [definable gradients](LeanOMIN/Chapter6/DefinableFDeriv.lean#L124), [tubular neighborhoods for $k\ge 2$](LeanOMIN/Chapter6/ManifoldTubularNeighborhood.lean#L68), and [Coste 6.19, projection of a definable $C^k$ zero set](LeanOMIN/Chapter6/SmoothProjection.lean#L76). |

The [proof roadmap](ROADMAP.md) gives the detailed coverage and qualifications.
It records the counterexamples behind the continuity hypothesis for Coste’s
function-family results and the regularity requirement for tubular neighborhoods.

## Open work and scope

- **Projection over arbitrary real closed ordered fields.** The
  [irreducible-degree bound and polynomial intermediate values](LeanOMIN/Chapter1/RealClosedIrreducibleDegree.lean)
  are proved, as is [sign sampling](LeanOMIN/Chapter1/OrderedFieldPolynomialSampling.lean).
  The remaining step is [semialgebraicity of signed root-query fibers](LeanOMIN/Chapter1/SemialgebraicProjectionReduction.lean#L44).
- **Łojasiewicz inequalities**, including the Kurdyka–Łojasiewicz inequality,
  are outside the current coverage.
- The chapter map covers the main results of the notes. An item-by-item audit
  of the examples and exercises remains open.

## Build

Install Git and [Elan](https://github.com/leanprover/elan#installation), then run
these commands with Elan’s `lake` on your `PATH`.

```bash
git clone https://github.com/tonysf/lean-OMIN.git
cd lean-OMIN
lake exe cache get
lake build
```

Elan selects the version in [`lean-toolchain`](lean-toolchain). Lake reads the
Mathlib and dependency pins from [`lake-manifest.json`](lake-manifest.json).
`lake exe cache get` downloads prebuilt Mathlib artifacts. `lake build` can
compile dependencies from source when the cache is unavailable. Use
`lake update` when you intend to change the dependency pins.
