import LeanOMIN.Chapter2.MultiCoordinateSplit
import LeanOMIN.Chapter2.OpenBoxContinuity
import LeanOMIN.Chapter2.PlaneDecomposition
import LeanOMIN.Chapter2.VerticalMonotonicity

open Set

namespace LeanOMIN

/-- Open-subset continuity completes the simultaneous induction with a common
cell decomposition at each prefix dimension. -/
theorem OMinStructure.chapter2WithSharedPrefixes_of_openSubsetContinuity_step (S : OMinStructure)
    [DefinableRealField S]
    (hOpenStep : ∀ m, S.OpenSubsetContinuity m → S.HasRecursiveCellDecomposition (m + 1) →
      S.OpenSubsetContinuity (m + 1)) (n : ℕ) :
    S.OpenSubsetContinuity n ∧ S.HasUniformFiniteness n ∧
      S.HasSharedPrefixCellDecomposition n ∧ S.HasRecursivePiecewiseContinuity n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      exact ⟨S.openSubsetContinuity_zero, S.hasUniformFiniteness_zero,
        S.hasSharedPrefixCellDecomposition_zero, S.hasRecursivePiecewiseContinuity_zero⟩
    | succ m =>
      obtain ⟨hOpenPrev, hUniformPrev, hCDPrev, hPCPrev⟩ := ih m (Nat.lt_succ_self m)
      have hShared := S.hasSharedPrefixCellDecomposition_step hUniformPrev hCDPrev hPCPrev
      have hCD := hShared.toRecursive
      have hOpen := hOpenStep m hOpenPrev hCD
      have hUniform : S.HasUniformFiniteness (m + 1) := by
        apply S.hasUniformFiniteness_of_lowerDimensions hOpen
        · intro U hU
          exact hCD [U] (by simpa using hU)
        · intro d hd
          exact (ih d hd).2.1
      have hPC := S.hasRecursivePiecewiseContinuity_of_lowerDimensions hOpen hCD
        (fun d hd => (ih d hd).2.2.2)
      exact ⟨hOpen, hUniform, hShared, hPC⟩

/-- The conditional induction with the shared-prefix witness omitted. -/
theorem OMinStructure.chapter2_of_openSubsetContinuity_step (S : OMinStructure)
    [DefinableRealField S]
    (hOpenStep : ∀ m, S.OpenSubsetContinuity m → S.HasRecursiveCellDecomposition (m + 1) →
      S.OpenSubsetContinuity (m + 1)) (n : ℕ) :
    S.OpenSubsetContinuity n ∧ S.HasUniformFiniteness n ∧
      S.HasRecursiveCellDecomposition n ∧ S.HasRecursivePiecewiseContinuity n := by
  obtain ⟨hOpen, hUF, hCD, hPC⟩ :=
    S.chapter2WithSharedPrefixes_of_openSubsetContinuity_step hOpenStep n
  exact ⟨hOpen, hUF, hCD.toRecursive, hPC⟩

/-- Coste's simultaneous Chapter 2 induction for expansions of the real field. -/
theorem OMinStructure.chapter2WithSharedPrefixes (S : OMinStructure) [DefinableRealField S]
    (n : ℕ) :
    S.OpenSubsetContinuity n ∧ S.HasUniformFiniteness n ∧
      S.HasSharedPrefixCellDecomposition n ∧ S.HasRecursivePiecewiseContinuity n :=
  S.chapter2WithSharedPrefixes_of_openSubsetContinuity_step (fun _ hOpen hCD =>
    S.openSubsetContinuity_step_of_verticalEndpoints hOpen hCD (by
      intro U a b f hU hab hf
      exact S.exists_definableVerticalEndpoint hU hab hf)) n

/-- The Chapter 2 theorems with the shared-prefix witness omitted. -/
theorem OMinStructure.chapter2 (S : OMinStructure) [DefinableRealField S] (n : ℕ) :
    S.OpenSubsetContinuity n ∧ S.HasUniformFiniteness n ∧
      S.HasRecursiveCellDecomposition n ∧ S.HasRecursivePiecewiseContinuity n := by
  obtain ⟨hOpen, hUF, hCD, hPC⟩ := S.chapter2WithSharedPrefixes n
  exact ⟨hOpen, hUF, hCD.toRecursive, hPC⟩

/-- Uniform Finiteness for definable families over `Rn m`. -/
theorem OMinStructure.hasUniformFiniteness (S : OMinStructure) [DefinableRealField S] (m : ℕ) :
    S.HasUniformFiniteness m :=
  (S.chapter2 m).2.1

/-- Coste 2.10 with recursive cells and a shared decomposition at each prefix level. -/
theorem OMinStructure.hasSharedPrefixCellDecomposition (S : OMinStructure) [DefinableRealField S]
    (n : ℕ) : S.HasSharedPrefixCellDecomposition n :=
  (S.chapter2WithSharedPrefixes n).2.2.1

/-- Cell Decomposition with selectors for any final coordinate block and a
common decomposition at every prefix level. -/
theorem OMinStructure.cellDecomposition_with_sharedPrefixes (S : OMinStructure)
    [DefinableRealField S] {m n : ℕ} (sets : List (Set (Rn (m + n))))
    (hsets : ∀ A ∈ sets, S.Definable A) :
    ∃ D : SplitCdcdOf S.Definable m n, D.AdaptedTo sets ∧
      (∀ c ∈ D.cells, IsCylindricalCell S c.core) ∧ D.toCdcd.HasSharedPrefixes := by
  obtain ⟨B, hAdapt, hCells, hShared⟩ := S.hasSharedPrefixCellDecomposition (m + n) sets hsets
  obtain ⟨D, hD⟩ := B.exists_splitCdcdOf (m := m) (n := n) hCells
  refine ⟨D, ?_, ?_, hD ▸ hShared⟩
  · show D.toCdcd.AdaptedTo sets
    rwa [hD]
  · intro c hc
    apply hCells
    rw [← hD]
    exact List.mem_map_of_mem hc

/-- Cell Decomposition with selectors for any final coordinate block. -/
theorem OMinStructure.cellDecomposition_of_definableRealField (S : OMinStructure)
    [DefinableRealField S] {m n : ℕ} (sets : List (Set (Rn (m + n))))
    (hsets : ∀ A ∈ sets, S.Definable A) :
    ∃ D : SplitCdcdOf S.Definable m n, D.AdaptedTo sets ∧
      ∀ c ∈ D.cells, IsCylindricalCell S c.core := by
  obtain ⟨D, hAdapt, hCells, _⟩ := S.cellDecomposition_with_sharedPrefixes sets hsets
  exact ⟨D, hAdapt, hCells⟩

/-- Piecewise Continuity on recursive cylindrical cells. -/
theorem OMinStructure.hasRecursivePiecewiseContinuity (S : OMinStructure)
    [DefinableRealField S] (n : ℕ) : S.HasRecursivePiecewiseContinuity n :=
  (S.chapter2 n).2.2.2

/-- Coste 2.12 with a common cell decomposition at each prefix dimension. -/
theorem OMinStructure.piecewiseContinuity_with_sharedPrefixes (S : OMinStructure)
    [DefinableRealField S] {n : ℕ} {A : Set (Rn n)} {f : Rn n → ℝ}
    (hA : S.Definable A) (hf : S.DefinableMap A f) :
    ∃ D : CdcdOf S.Definable n, D.AdaptedTo [A] ∧
      (∀ c ∈ D.cells, IsCylindricalCell S c) ∧
      (∀ c ∈ D.cells, c.carrier ⊆ A → ContinuousOn f c.carrier) ∧ D.HasSharedPrefixes :=
  S.hasRecursivePiecewiseContinuity_with_invariant_of_lowerDimensions CdcdOf.HasSharedPrefixes
    (S.chapter2WithSharedPrefixes n).1 (S.hasSharedPrefixCellDecomposition n)
    (fun d _ => S.hasRecursivePiecewiseContinuity d) hA hf

end LeanOMIN
