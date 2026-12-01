import LeanOMIN.Chapter2.StackCells
import Mathlib.Data.List.OfFn

open Set

namespace LeanOMIN

/-- Graphs and gaps above one base cell, with their fiber descriptions. -/
structure SplitStack {S : OMinStructure} {m k : ℕ} (C : CellOf S.Definable m)
    (f : Fin k → Rn m → ℝ) where
  graph : Fin k → SplitCellOf S.Definable m 1
  gap : Fin (k + 1) → SplitCellOf S.Definable m 1
  graph_cylindrical : ∀ i, IsCylindricalCell S (graph i).core
  gap_cylindrical : ∀ i, IsCylindricalCell S (gap i).core
  mem_graph : ∀ i x t, Fin.append x (scalarToRn1 t) ∈ (graph i).core.carrier ↔
    x ∈ C.carrier ∧ t = f i x
  mem_gap : ∀ i x t, Fin.append x (scalarToRn1 t) ∈ (gap i).core.carrier ↔
    x ∈ C.carrier ∧ t ∈ cutGap (fun j => f j x) i

namespace SplitStack

variable {S : OMinStructure} {m k : ℕ} {C : CellOf S.Definable m} {f : Fin k → Rn m → ℝ}

noncomputable def ofCuts [DefinableRealField S] (hC : IsCylindricalCell S C)
    (hf : ∀ i, S.DefinableScalarMap C.carrier (f i)) (hcont : ∀ i, ContinuousOn (f i) C.carrier)
    (hmono : ∀ x ∈ C.carrier, StrictMono (fun j => f j x)) : SplitStack C f := by
  choose G hG hGmem using fun i => exists_splitGraphCell C hC (hf i) (hcont i)
  choose B hB hBmem using fun i => exists_splitGapCell C hC hf hcont hmono i
  exact ⟨G, B, hG, hB, hGmem, hBmem⟩

def cells (D : SplitStack C f) : List (SplitCellOf S.Definable m 1) :=
  List.ofFn D.graph ++ List.ofFn D.gap

theorem mem_cells_iff (D : SplitStack C f) {c : SplitCellOf S.Definable m 1} :
    c ∈ D.cells ↔ (∃ i, D.graph i = c) ∨ ∃ i, D.gap i = c := by
  simp only [cells, List.mem_append, List.mem_ofFn]

theorem cylindrical (D : SplitStack C f) {c : SplitCellOf S.Definable m 1} (hc : c ∈ D.cells) :
    IsCylindricalCell S c.core := by
  rcases D.mem_cells_iff.mp hc with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact D.graph_cylindrical i
  · exact D.gap_cylindrical i

theorem cover (D : SplitStack C f) {x : Rn m} (hx : x ∈ C.carrier)
    (hmono : StrictMono (fun j => f j x)) (t : ℝ) :
    ∃ c ∈ D.cells, Fin.append x (scalarToRn1 t) ∈ c.core.carrier := by
  rcases mem_range_or_exists_mem_cutGap hmono t with ⟨i, he⟩ | ⟨i, hi⟩
  · exact ⟨D.graph i, D.mem_cells_iff.mpr (Or.inl ⟨i, rfl⟩), (D.mem_graph i x t).mpr ⟨hx, he.symm⟩⟩
  · exact ⟨D.gap i, D.mem_cells_iff.mpr (Or.inr ⟨i, rfl⟩), (D.mem_gap i x t).mpr ⟨hx, hi⟩⟩

theorem base_mem (D : SplitStack C f) {x : Rn m} {t : ℝ} {c : SplitCellOf S.Definable m 1}
    (hc : c ∈ D.cells) (hz : Fin.append x (scalarToRn1 t) ∈ c.core.carrier) : x ∈ C.carrier := by
  rcases D.mem_cells_iff.mp hc with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ((D.mem_graph i x t).mp hz).1
  · exact ((D.mem_gap i x t).mp hz).1

end SplitStack

theorem disjoint_of_fin_append_scalar {m : ℕ} {A B : Set (Rn (m + 1))}
    (h : ∀ x t, Fin.append x (scalarToRn1 t) ∈ A → Fin.append x (scalarToRn1 t) ∈ B → False) :
    Disjoint A B := by
  refine disjoint_left.mpr fun z ha hb => ?_
  rw [← fin_append_scalar_split z] at ha hb
  exact h _ _ ha hb

theorem SplitStack.pairwise_disjoint {S : OMinStructure} {m k : ℕ} {C : CellOf S.Definable m}
    {f : Fin k → Rn m → ℝ} (D : SplitStack C f)
    (hmono : ∀ x ∈ C.carrier, StrictMono (fun j => f j x)) :
    D.cells.Pairwise (fun c d => Disjoint c.core.carrier d.core.carrier) := by
  rw [SplitStack.cells, List.pairwise_append, List.pairwise_ofFn, List.pairwise_ofFn]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    apply disjoint_of_fin_append_scalar
    intro x t hleft hright
    obtain ⟨hx, he⟩ := (D.mem_graph i x t).mp hleft
    exact (hmono x hx hij).ne (he.symm.trans ((D.mem_graph j x t).mp hright).2)
  · intro i j hij
    apply disjoint_of_fin_append_scalar
    intro x t hleft hright
    exact disjoint_left.mp (cutGap_disjoint (fun j => f j x) hij.ne)
      ((D.mem_gap i x t).mp hleft).2 ((D.mem_gap j x t).mp hright).2
  · intro c hc d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
    apply disjoint_of_fin_append_scalar
    intro x t hleft hright
    exact disjoint_left.mp (cutGap_disjoint_range (fun j => f j x) j)
      ((D.mem_gap j x t).mp hright).2 ⟨i, ((D.mem_graph i x t).mp hleft).2.symm⟩

end LeanOMIN
