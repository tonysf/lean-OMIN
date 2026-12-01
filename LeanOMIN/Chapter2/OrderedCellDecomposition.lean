import LeanOMIN.Chapter2.Chapter2Induction

open Set

namespace LeanOMIN

/-- Cell decomposition retaining each ordered stack of graph and band
cells and its continuous definable sections. -/
theorem OMinStructure.exists_orderedStackDecomposition (S : OMinStructure) {m : ℕ}
    (sets : List (Set (Rn (m + 1)))) (hSets : ∀ X ∈ sets, S.Definable X) :
    ∃ (D : SplitCdcdOf S.Definable m 1) (B : CdcdOf S.Definable m)
      (k : {b // b ∈ B.cells} → ℕ)
      (f : ∀ b : {b // b ∈ B.cells}, Fin (k b) → Rn m → ℝ)
      (U : ∀ b : {b // b ∈ B.cells}, SplitStack b.val (f b)),
      D.AdaptedTo sets ∧ D.cells = B.cells.attach.flatMap (fun b => (U b).cells) ∧
      (∀ b i, S.DefinableMap b.val.carrier (f b i)) ∧
      (∀ b i, ContinuousOn (f b i) b.val.carrier) ∧
      ∀ b x, x ∈ b.val.carrier → StrictMono (fun i => f b i x) := by
  obtain ⟨_, hUF, hCD, hPC⟩ := S.chapter2 m
  have hStack {C : CellOf S.Definable m} {k : ℕ} {f : Fin k → Rn m → ℝ}
      (hC : IsCylindricalCell S C) (hf : ∀ i, S.DefinableMap C.carrier (f i))
      (hCont : ∀ i, ContinuousOn (f i) C.carrier)
      (hStrict : ∀ t ∈ C.carrier, StrictMono (fun i => f i t)) :
      ∃ U : SplitStack C f, ∀ c ∈ U.cells, IsCylindricalCell S c.core := by
    let U := SplitStack.ofCuts hC hf hCont hStrict
    exact ⟨U, fun _ hc => U.cylindrical hc⟩
  obtain ⟨D, B, k, f, U, hAdapt, _, _, _, hCells, hF, hCont, hStrict, _⟩ :=
    S.cellDecomposition_step_with_stack_data (fun _ => True) (IsCylindricalCell S) (IsCylindricalCell S)
      (fun C f => ContinuousOn f C.carrier) hStack hUF
      (fun sets maps hsets hmaps => by
        obtain ⟨B, hAdapt, hCyl, hCont⟩ :=
          S.cellDecomposition_refined hCD (fun hA hf => hPC hA hf) sets maps hsets hmaps
        exact ⟨B, hAdapt, hCyl, trivial, hCont⟩)
      sets hSets
  exact ⟨D, B, k, f, U, hAdapt, hCells, hF, hCont, hStrict⟩

end LeanOMIN
