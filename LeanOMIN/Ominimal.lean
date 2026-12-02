import LeanOMIN.Ominimal.Core
import LeanOMIN.Chapter1.AffineProjection
import LeanOMIN.Chapter1.DefinableFunctionAlgebra
import LeanOMIN.Chapter1.HermiteRootPartition
import LeanOMIN.Chapter1.HermiteSignature
import LeanOMIN.Chapter1.NaturalMultipleRelation
import LeanOMIN.Chapter1.PolynomialSignDecomposition
import LeanOMIN.Chapter1.QuadraticFormSignaturePullback
import LeanOMIN.Chapter1.QuadraticProjection
import LeanOMIN.Chapter1.QuadraticSignatureAdditivity
import LeanOMIN.Chapter1.QuadraticSignatureCompatibility
import LeanOMIN.Chapter1.RealClosedFromOminimal
import LeanOMIN.Chapter1.RealClosedIrreducibleDegree
import LeanOMIN.Chapter1.RealPolynomialInterpolation
import LeanOMIN.Chapter1.SemialgebraicHermiteProjection
import LeanOMIN.Chapter1.SemialgebraicLine
import LeanOMIN.Chapter1.SemialgebraicStructure
import LeanOMIN.Chapter2.BandCell
import LeanOMIN.Chapter2.BandCharts
import LeanOMIN.Chapter2.BandHomeomorph
import LeanOMIN.Chapter2.BandSelectors
import LeanOMIN.Chapter2.BaseFiberTransport
import LeanOMIN.Chapter2.CellRefinement
import LeanOMIN.Chapter2.Chapter2Induction
import LeanOMIN.Chapter2.ContinuityLocus
import LeanOMIN.Chapter2.CylindricalCells
import LeanOMIN.Chapter2.DefinableCellCharts
import LeanOMIN.Chapter2.FiberExtrema
import LeanOMIN.Chapter2.FiberFrontier
import LeanOMIN.Chapter2.FiberNeighbors
import LeanOMIN.Chapter2.GoodFiberDensity
import LeanOMIN.Chapter2.GoodFibers
import LeanOMIN.Chapter2.GraphCell
import LeanOMIN.Chapter2.LineDecomposition
import LeanOMIN.Chapter2.LinePiecewiseContinuity
import LeanOMIN.Chapter2.LowDimensionalContinuity
import LeanOMIN.Chapter2.MonotoneSliceContinuity
import LeanOMIN.Chapter2.NormalDefinable
import LeanOMIN.Chapter2.NormalFibers
import LeanOMIN.Chapter2.NonnormalHeight
import LeanOMIN.Chapter2.NormalizeFibers
import LeanOMIN.Chapter2.OneVariableConsequences
import LeanOMIN.Chapter2.OpenBoxContinuity
import LeanOMIN.Chapter2.ParametricContinuity
import LeanOMIN.Chapter2.PiecewiseContinuityStep
import LeanOMIN.Chapter2.PlaneDecomposition
import LeanOMIN.Chapter2.SharedPrefix
import LeanOMIN.Chapter2.UniformFiniteness
import LeanOMIN.Chapter2.UniformFinitenessStep
import LeanOMIN.Chapter2.VerticalContinuity
import LeanOMIN.Chapter3.AffineSections
import LeanOMIN.Chapter3.CellFibers
import LeanOMIN.Chapter3.ClosureDimension
import LeanOMIN.Chapter3.ComponentPaths
import LeanOMIN.Chapter3.ConnectedComponents
import LeanOMIN.Chapter3.CurveSelection
import LeanOMIN.Chapter3.DefinableChoice
import LeanOMIN.Chapter3.DefinableConnectedness
import LeanOMIN.Chapter3.DefinableInvariance
import LeanOMIN.Chapter3.DefinablePaths
import LeanOMIN.Chapter3.DimensionProduct
import LeanOMIN.Chapter3.FiberDimension
import LeanOMIN.Chapter3.FrontierDimension
import LeanOMIN.Chapter3.LocallyClosed
import LeanOMIN.Chapter3.MapFiberDimension
import LeanOMIN.Chapter3.MeasureZero
import LeanOMIN.Chapter4.DefinableTriangulation
import LeanOMIN.Chapter4.EuclideanLocalInfimum
import LeanOMIN.Chapter4.FiniteFiberFrontier
import LeanOMIN.Chapter4.FunctionTriangulation
import LeanOMIN.Chapter4.GoodCoordinates
import LeanOMIN.Chapter4.LineTriangulation
import LeanOMIN.Chapter4.LocalConicEuclidean
import LeanOMIN.Chapter4.LocalConicStructure
import LeanOMIN.Chapter4.NontriangulableMap
import LeanOMIN.Chapter4.ReparameterizedTriangulation
import LeanOMIN.Chapter4.ShearedFrontiers
import LeanOMIN.Chapter4.SmallSublevelTrivialization
import LeanOMIN.Chapter4.ThinFiberClosureCounterexample
import LeanOMIN.Chapter5.AlgebraicEmbeddingTypes
import LeanOMIN.Chapter5.DiscontinuousFunctionFamily
import LeanOMIN.Chapter5.DiscontinuousFunctionTypes
import LeanOMIN.Chapter5.FamilyMapCalculus
import LeanOMIN.Chapter5.FamilyHomeomorphism
import LeanOMIN.Chapter5.FiberGlobalClosure
import LeanOMIN.Chapter5.FiberwiseContinuity
import LeanOMIN.Chapter5.FiniteDomainFunctionTriviality
import LeanOMIN.Chapter5.FiniteFiberTypes
import LeanOMIN.Chapter5.FunctionFamilyDescent
import LeanOMIN.Chapter5.FunctionHardt
import LeanOMIN.Chapter5.GenericFiberLine
import LeanOMIN.Chapter5.GenericFiberPolynomials
import LeanOMIN.Chapter5.GenericFrontierArrangement
import LeanOMIN.Chapter5.Hardt
import LeanOMIN.Chapter5.HardtCompactification
import LeanOMIN.Chapter5.HardtLocalCone
import LeanOMIN.Chapter5.LineFamilyTriviality
import LeanOMIN.Chapter5.LineHardt
import LeanOMIN.Chapter5.LineParameterTriviality
import LeanOMIN.Chapter5.LineTypes
import LeanOMIN.Chapter5.LowDimensionalHardt
import LeanOMIN.Chapter5.LowDimensionalTypeHardt
import LeanOMIN.Chapter5.PolyhedronExtension
import LeanOMIN.Chapter5.PrincipalFiberTriangulation
import LeanOMIN.Chapter5.ProjectedFamilyStacks
import LeanOMIN.Chapter5.RealClosedGerms
import LeanOMIN.Chapter5.ScalarMapHardt
import LeanOMIN.Chapter5.SemialgebraicEmbeddingTypes
import LeanOMIN.Chapter5.SparsePolynomialTypes
import LeanOMIN.Chapter5.TypeGerms
import LeanOMIN.Chapter5.TypeLiftDimension
import LeanOMIN.Chapter5.TypePushforward
import LeanOMIN.Chapter5.TypeSpace
import LeanOMIN.Chapter6.C1TubularObstruction
import LeanOMIN.Chapter6.ChartTubularNeighborhood
import LeanOMIN.Chapter6.CurveDerivative
import LeanOMIN.Chapter6.DefinableTangents
import LeanOMIN.Chapter6.DefinableEuclideanDistance
import LeanOMIN.Chapter6.DerivativeExercise
import LeanOMIN.Chapter6.DerivativeSigns
import LeanOMIN.Chapter6.DifferentialRank
import LeanOMIN.Chapter6.DistanceHessian
import LeanOMIN.Chapter6.FiniteSmoothAtlas
import LeanOMIN.Chapter6.IntrinsicGradient
import LeanOMIN.Chapter6.ManifoldDifferential
import LeanOMIN.Chapter6.ManifoldClosedEmbedding
import LeanOMIN.Chapter6.ManifoldImmersionCharts
import LeanOMIN.Chapter6.ManifoldSmoothExtension
import LeanOMIN.Chapter6.ManifoldTubularNeighborhood
import LeanOMIN.Chapter6.NearestPointProjection
import LeanOMIN.Chapter6.NormalAdditionC1
import LeanOMIN.Chapter6.NormalBundleManifold
import LeanOMIN.Chapter6.OrderedDefinableCompactness
import LeanOMIN.Chapter6.RetractionDerivative
import LeanOMIN.Chapter6.RegularLevelTangents
import LeanOMIN.Chapter6.SmoothCurveSelection
import LeanOMIN.Chapter6.SmoothCellNormalization
import LeanOMIN.Chapter6.SmoothDecomposition
import LeanOMIN.Chapter6.SmoothPartitionOfUnity
import LeanOMIN.Chapter6.SmoothProjection
import LeanOMIN.Chapter6.SmoothTubularRadius
import LeanOMIN.Chapter6.TangentExerciseStatements
import LeanOMIN.Chapter6.TangentSecants
import LeanOMIN.Chapter6.TubularExtension
import LeanOMIN.Chapter6.TubularSublevelClosure
import LeanOMIN.Ominimal.Topology

open Set

namespace LeanOMIN

namespace OMinStructure

variable (S : OMinStructure)

/-- Proposition 2.5 for a chosen cell in a decomposition. -/
def cellHomeomorph {n : ℕ} (c : CellOf S.Definable n) :
    c.carrier ≃ₜ Rn c.shape.dim :=
  c.homeomorph

/-- The exported Monotonicity Theorem interface. -/
theorem monotonicity
    {f : ℝ → ℝ} {a b : ℝ} (hf : S.DefinableMap (Set.Ioo a b) f) :
    ∃ bad : Finset ℝ,
      ∀ x ∈ Set.Ioo a b, x ∉ (bad : Set ℝ) →
        ∃ ε > 0,
          Set.Ioo (x - ε) (x + ε) ⊆ Set.Ioo a b ∧
          ContinuousOn f (Set.Ioo (x - ε) (x + ε)) ∧
            (StrictMonoOn f (Set.Ioo (x - ε) (x + ε)) ∨
              StrictAntiOn f (Set.Ioo (x - ε) (x + ε)) ∨
              Set.Subsingleton (f '' Set.Ioo (x - ε) (x + ε))) :=
  monotonicity_finiteBad hf

/-- Endpoint regularity corollary used before Coste 3.2: a definable one-variable map into
`ℝ^n` is continuous on some interval just to the right of the endpoint. -/
theorem oneVarEventuallyContinuous
    {n : ℕ} {a : ℝ} {f : ℝ → Rn n} (hf : S.DefinableMap (Set.Ioi a) f) :
    ∃ ε > 0, ContinuousOn f (Set.Ioo a (a + ε)) :=
  S.vectorEventuallyContinuous_of_definableMap_Ioi hf

/-- The exported Uniform Finiteness interface. -/
theorem uniformFiniteness
    {m : ℕ} {A : Set (Rn (m + 1))} (hA : S.Definable A)
    (hfin : ∀ x : Rn m, Finite {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A}) :
    ∃ k : ℕ, ∀ x : Rn m, Nat.card {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A} ≤ k :=
  S.hasUniformFiniteness m hA hfin

/-- The exported Cell Decomposition interface. -/
theorem cellDecomposition
    {m n : ℕ} (sets : List (Set (Rn (m + n))))
    (hsets : ∀ A ∈ sets, S.Definable A) :
    ∃ D : SplitCdcdOf S.Definable m n, D.AdaptedTo sets := by
  obtain ⟨D, hadapt, _⟩ := S.cellDecomposition_of_definableRealField sets hsets
  exact ⟨D, hadapt⟩

/-- The exported Piecewise Continuity interface. -/
theorem piecewiseContinuity
    {n : ℕ} {A : Set (Rn n)} {f : Rn n → ℝ}
    (hA : S.Definable A) (hf : S.DefinableScalarMap A f) :
    ∃ D : CdcdOf S.Definable n,
      D.AdaptedTo [A] ∧ ∀ c ∈ D.cells, c.carrier ⊆ A → ContinuousOn f c.carrier := by
  obtain ⟨D, hadapt, _, hcont, _⟩ := S.piecewiseContinuity_with_sharedPrefixes hA hf
  exact ⟨D, hadapt, hcont⟩

/-- Coste, Theorem 3.1: definable choice on a projection of a definable subset of
`ℝ^m × ℝ^n`. -/
theorem definableChoice
    {m n : ℕ} {A : Set (Rn (m + n))} (hA : S.Definable A) :
    ∃ f : Rn m → Rn n,
      S.DefinableMap (prefixProjection m n A) f ∧
      MapsTo (fun x => Fin.append x (f x)) (prefixProjection m n A) A :=
  S.definableChoice_of_cellDecomposition hA

/-- Coste, Theorem 3.2: curve selection in `ℝ^n`. -/
theorem curveSelection
    {n : ℕ} {A : Set (Rn n)} {b : Rn n}
    (hA : S.Definable A) (hb : b ∈ closure A) :
    ∃ γ : ℝ → Rn n,
      S.DefinableMap (Set.Ico (0 : ℝ) 1) γ ∧
      ContinuousOn γ (Set.Ico (0 : ℝ) 1) ∧
      γ 0 = b ∧
      MapsTo γ (Set.Ioo (0 : ℝ) 1) A :=
  S.curveSelection_of_definableChoice (fun h => S.definableChoice h) hA hb

end OMinStructure

end LeanOMIN
