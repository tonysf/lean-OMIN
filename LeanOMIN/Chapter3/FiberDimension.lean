import LeanOMIN.Chapter3.FiberSupports

open Set

namespace LeanOMIN

private theorem dim_coordinateFiber_eq_of_cellFibers {S : OMinStructure} {m n : ℕ}
    (D : CdcdOf S.Definable (m + n)) {A : Set (Rn (m + n))} (hAdapt : D.AdaptedTo [A])
    {a b : Rn m}
    (hDim : ∀ c ∈ D.cells, S.dim (coordinateFiber a c.carrier) = S.dim (coordinateFiber b c.carrier)) :
    S.dim (coordinateFiber a A) = S.dim (coordinateFiber b A) := by
  classical
  let contained := D.cells.filter (fun c => decide (c.carrier ⊆ A))
  have hContained {c : CellOf S.Definable (m + n)} (hc : c ∈ contained) :
      c ∈ D.cells ∧ c.carrier ⊆ A := by
    have h := List.mem_filter.mp hc
    exact ⟨h.1, of_decide_eq_true h.2⟩
  let fibers (x : Rn m) := contained.map (fun c => coordinateFiber x c.carrier)
  have hDef (x : Rn m) : ∀ B ∈ fibers x, S.Definable B := by
    intro B hB
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hB
    exact S.definableCoordinateFiber c.definable x
  have hUnion (x : Rn m) : ⋃₀ {B | B ∈ fibers x} = coordinateFiber x A := by
    ext y
    constructor
    · rintro ⟨B, hB, hy⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hB
      exact (hContained hc).2 hy
    · intro hy
      obtain ⟨c, hc, hyc⟩ := D.cover (Fin.append x y)
      have hSub : c.carrier ⊆ A := (hAdapt A (by simp) c hc).resolve_right
        (fun hdis => disjoint_left.mp hdis hyc hy)
      exact ⟨coordinateFiber x c.carrier, List.mem_map.mpr
        ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true hSub⟩, rfl⟩, hyc⟩
  rw [← hUnion a, ← hUnion b, OMinStructure.dim_sUnion_list (hDef a), OMinStructure.dim_sUnion_list (hDef b)]
  apply congrArg (fun dims : List (WithBot ℕ) => dims.foldr max ⊥)
  simp only [fibers, List.map_map]
  apply List.map_congr_left
  intro c hc
  exact hDim c (hContained hc).1

/-- A definable family's fiber dimension is constant on the cells of a common
prefix decomposition. -/
theorem OMinStructure.exists_cellDecomposition_constantFiberDimension (S : OMinStructure)
    {m n : ℕ} {A : Set (Rn (m + n))} (hA : S.Definable A) :
    ∃ B : CdcdOf S.Definable m, B.HasSharedPrefixes ∧
      ∀ b ∈ B.cells, ∃ d : WithBot ℕ, ∀ x ∈ b.carrier, S.dim (coordinateFiber x A) = d := by
  obtain ⟨D, hAdapt, hCells, hShared⟩ := S.hasSharedPrefixCellDecomposition (m + n) [A] (by simpa using hA)
  obtain ⟨B, hB, hDim⟩ := hShared.exists_prefixDecomposition_with_constantFiberDim hCells
  refine ⟨B, hB, ?_⟩
  intro b hb
  obtain ⟨y, hy⟩ := b.isConnected.1
  refine ⟨S.dim (coordinateFiber y A), fun x hx => dim_coordinateFiber_eq_of_cellFibers D hAdapt ?_⟩
  intro c hc
  obtain ⟨d, hd⟩ := hDim b hb c hc
  rw [hd x hx, hd y hy]

/-- The parameter locus of any prescribed fiber dimension is definable. -/
theorem OMinStructure.definable_dim_coordinateFiber_eq (S : OMinStructure)
    {m n : ℕ} {A : Set (Rn (m + n))} (hA : S.Definable A) (d : WithBot ℕ) :
    S.Definable {x | S.dim (coordinateFiber x A) = d} := by
  classical
  obtain ⟨B, _, hDim⟩ := S.exists_cellDecomposition_constantFiberDimension hA
  let keep (b : CellOf S.Definable m) := decide (∀ x ∈ b.carrier, S.dim (coordinateFiber x A) = d)
  let cells := B.cells.filter keep
  have he : {x | S.dim (coordinateFiber x A) = d} = {x | ∃ c ∈ cells, x ∈ c.carrier} := by
    ext x
    constructor
    · intro hx
      obtain ⟨b, hb, hxb⟩ := B.cover x
      obtain ⟨k, hk⟩ := hDim b hb
      have hall (y : Rn m) (hy : y ∈ b.carrier) : S.dim (coordinateFiber y A) = d :=
        (hk y hy).trans ((hk x hxb).symm.trans hx)
      exact ⟨b, List.mem_filter.mpr ⟨hb, decide_eq_true hall⟩, hxb⟩
    · rintro ⟨b, hb, hxb⟩
      exact of_decide_eq_true (List.mem_filter.mp hb).2 x hxb
  rw [he]
  exact CdcdOf.definable_unionCellCarriers cells

end LeanOMIN
