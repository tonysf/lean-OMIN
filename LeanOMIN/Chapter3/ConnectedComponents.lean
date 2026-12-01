import LeanOMIN.Chapter2.Chapter2Induction
import Mathlib.Data.Set.Card

open Set

namespace LeanOMIN

namespace CdcdOf

private theorem exists_cell_subset_connectedComponentIn {S : OMinStructure} {n : ℕ}
    (D : CdcdOf S.Definable n) {A : Set (Rn n)} (hD : D.AdaptedTo [A])
    {x z : Rn n} (hz : z ∈ connectedComponentIn A x) :
    ∃ c ∈ D.cells, z ∈ c.carrier ∧ c.carrier ⊆ connectedComponentIn A x := by
  obtain ⟨c, hc, hzc⟩ := D.cover z
  have hzA : z ∈ A := connectedComponentIn_subset A x hz
  have hcA : c.carrier ⊆ A := (hD A (by simp) c hc).resolve_right
    (fun hdis => Set.disjoint_left.mp hdis hzc hzA)
  refine ⟨c, hc, hzc, ?_⟩
  rw [connectedComponentIn_eq hz]
  exact c.isConnected.isPreconnected.subset_connectedComponentIn hzc hcA

/-- In a decomposition adapted to `A`, each connected component of `A` is the union
of the cells it contains. -/
theorem connectedComponentIn_eq_union_cells {S : OMinStructure} {n : ℕ}
    (D : CdcdOf S.Definable n) {A : Set (Rn n)} (hD : D.AdaptedTo [A]) (x : Rn n) :
    connectedComponentIn A x =
      {z | ∃ c ∈ D.cells, c.carrier ⊆ connectedComponentIn A x ∧ z ∈ c.carrier} := by
  ext z
  constructor
  · intro hz
    obtain ⟨c, hc, hzc, hsub⟩ := D.exists_cell_subset_connectedComponentIn hD hz
    exact ⟨c, hc, hsub, hzc⟩
  · rintro ⟨c, _, hsub, hzc⟩
    exact hsub hzc

/-- A finite union of cell carriers is definable. -/
theorem definable_unionCellCarriers {S : OMinStructure} {n : ℕ}
    (cells : List (CellOf S.Definable n)) :
    S.Definable {z : Rn n | ∃ c ∈ cells, z ∈ c.carrier} := by
  induction cells with
  | nil => simpa using S.definable_empty (n := n)
  | cons c cs ih =>
    have heq : {z : Rn n | ∃ d ∈ c :: cs, z ∈ d.carrier} =
        c.carrier ∪ {z | ∃ d ∈ cs, z ∈ d.carrier} := by
      ext z
      constructor
      · rintro ⟨d, hd, hz⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact Or.inl hz
        · exact Or.inr ⟨d, hd, hz⟩
      · rintro (hz | ⟨d, hd, hz⟩)
        · exact ⟨c, List.mem_cons_self, hz⟩
        · exact ⟨d, List.mem_cons_of_mem _ hd, hz⟩
    rw [heq]
    exact S.definable_union c.definable ih

theorem definable_connectedComponentIn {S : OMinStructure} {n : ℕ}
    (D : CdcdOf S.Definable n) {A : Set (Rn n)} (hD : D.AdaptedTo [A]) (x : Rn n) :
    S.Definable (connectedComponentIn A x) := by
  classical
  let cells := D.cells.filter (fun c => decide (c.carrier ⊆ connectedComponentIn A x))
  have heq : connectedComponentIn A x = {z | ∃ c ∈ cells, z ∈ c.carrier} := by
    rw [D.connectedComponentIn_eq_union_cells hD]
    ext z
    simp only [cells, mem_setOf_eq, List.mem_filter, decide_eq_true_eq, and_assoc]
  rw [heq]
  exact definable_unionCellCarriers cells

private theorem connectedComponents_subset_image_cells {S : OMinStructure} {n : ℕ}
    (D : CdcdOf S.Definable n) {A : Set (Rn n)} (hD : D.AdaptedTo [A])
    (p : CellOf S.Definable n → Rn n) (hp : ∀ c ∈ D.cells, p c ∈ c.carrier) :
    ((fun x => connectedComponentIn A x) '' A) ⊆
      (fun c => connectedComponentIn A (p c)) '' {c | c ∈ D.cells} := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, hc, _, hsub⟩ :=
    D.exists_cell_subset_connectedComponentIn hD (mem_connectedComponentIn hx)
  exact ⟨c, hc, (connectedComponentIn_eq (hsub (hp c hc))).symm⟩

/-- A finite adapted decomposition yields finitely many connected components. -/
theorem finite_connectedComponents {S : OMinStructure} {n : ℕ}
    (D : CdcdOf S.Definable n) {A : Set (Rn n)} (hD : D.AdaptedTo [A]) :
    ((fun x => connectedComponentIn A x) '' A).Finite := by
  classical
  let p (c : CellOf S.Definable n) : Rn n := Classical.choose c.isConnected.1
  exact (D.cells.finite_toSet.image (fun c => connectedComponentIn A (p c))).subset
    (D.connectedComponents_subset_image_cells hD p (fun c _ => Classical.choose_spec c.isConnected.1))

/-- The number of connected components is bounded by the number of cells. -/
theorem ncard_connectedComponents_le_length {S : OMinStructure} {n : ℕ}
    (D : CdcdOf S.Definable n) {A : Set (Rn n)} (hD : D.AdaptedTo [A]) :
    ((fun x => connectedComponentIn A x) '' A).ncard ≤ D.cells.length := by
  classical
  let p (c : CellOf S.Definable n) : Rn n := Classical.choose c.isConnected.1
  let T : Set (CellOf S.Definable n) := {c | c ∈ D.cells}
  let g (c : CellOf S.Definable n) := connectedComponentIn A (p c)
  have hsub := D.connectedComponents_subset_image_cells hD p (fun c _ => Classical.choose_spec c.isConnected.1)
  have hT : T.Finite := D.cells.finite_toSet
  have hcount : T.ncard ≤ D.cells.length := by
    have heq : T = ↑D.cells.toFinset := by ext c; simp [T]
    rw [heq, Set.ncard_coe_finset]
    exact List.toFinset_card_le D.cells
  exact (Set.ncard_le_ncard hsub (hT.image g)).trans ((Set.ncard_image_le hT).trans hcount)

end CdcdOf

namespace OMinStructure

/-- The connected components of a definable set in an expansion of the real field
are definable. -/
theorem definableConnectedComponentIn (S : OMinStructure) [DefinableRealField S] {n : ℕ}
    {A : Set (Rn n)} (hA : S.Definable A) (x : Rn n) :
    S.Definable (connectedComponentIn A x) := by
  obtain ⟨D, hD, _⟩ := (S.chapter2 n).2.2.1 [A] (by simpa using hA)
  exact D.definable_connectedComponentIn hD x

/-- A definable set in an expansion of the real field has finitely many connected components. -/
theorem finiteConnectedComponents (S : OMinStructure) [DefinableRealField S] {n : ℕ}
    {A : Set (Rn n)} (hA : S.Definable A) : ((fun x => connectedComponentIn A x) '' A).Finite := by
  obtain ⟨D, hD, _⟩ := (S.chapter2 n).2.2.1 [A] (by simpa using hA)
  exact D.finite_connectedComponents hD

end OMinStructure

end LeanOMIN
