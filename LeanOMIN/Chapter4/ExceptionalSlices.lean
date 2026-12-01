import LeanOMIN.Chapter4.ThinFiberClosure
import LeanOMIN.Chapter4.ParameterFrontier
import LeanOMIN.Chapter4.ShearedFrontiers

open Set Function

namespace LeanOMIN

private def fiberwiseFrontierUnion {m n : ℕ} : List (Set (Rn (m + n))) → Set (Rn (m + n))
  | [] => ∅
  | B :: sets => fiberwiseFrontier (m := m) (n := n) B ∪ fiberwiseFrontierUnion sets

private theorem fiberwiseFrontier_subset_union {m n : ℕ} {sets : List (Set (Rn (m + n)))}
    {B : Set (Rn (m + n))} (hB : B ∈ sets) :
    fiberwiseFrontier (m := m) (n := n) B ⊆ fiberwiseFrontierUnion sets := by
  induction sets with
  | nil => exact (List.not_mem_nil hB).elim
  | cons X sets ih =>
    rcases List.mem_cons.mp hB with rfl | hB
    · exact subset_union_left
    · exact (ih hB).trans subset_union_right

private theorem fiberwiseFrontierUnion_subset_ambient {m n : ℕ}
    (sets : List (Set (Rn (m + n)))) :
    fiberwiseFrontierUnion (m := m) (n := n) sets ⊆ ambientFrontierUnion sets := by
  induction sets with
  | nil => exact Subset.rfl
  | cons B sets ih => exact union_subset_union (fiberwiseFrontier_subset_frontier B) ih

private theorem OMinStructure.definable_fiberwiseFrontierUnion (S : OMinStructure) {m n : ℕ}
    (sets : List (Set (Rn (m + n)))) (hSets : ∀ B ∈ sets, S.Definable B) :
    S.Definable (fiberwiseFrontierUnion (m := m) (n := n) sets) := by
  induction sets with
  | nil => exact S.definable_empty
  | cons B sets ih =>
    exact S.definable_union (S.definableFiberwiseFrontier (m := m) (n := n) (hSets B List.mem_cons_self))
      (ih fun B hB => hSets B (List.mem_cons_of_mem _ hB))

private theorem coordinateFiber_union {m n : ℕ} (x : Rn m)
    (A B : Set (Rn (m + n))) :
    coordinateFiber x (A ∪ B) = coordinateFiber x A ∪ coordinateFiber x B := rfl

private theorem OMinStructure.dim_fiberwiseFrontierUnion_lt (S : OMinStructure) {m n : ℕ}
    (sets : List (Set (Rn (m + n)))) (hSets : ∀ B ∈ sets, S.Definable B) (x : Rn m) :
    S.dim (coordinateFiber x (fiberwiseFrontierUnion sets)) < (n : WithBot ℕ) := by
  induction sets with
  | nil =>
    have hE : coordinateFiber x (∅ : Set (Rn (m + n))) = ∅ := by ext y; simp [coordinateFiber]
    change S.dim (coordinateFiber x ∅) < _
    rw [hE, S.dim_empty]
    exact WithBot.bot_lt_coe n
  | cons B sets ih =>
    have hB := hSets B List.mem_cons_self
    have hT : ∀ X ∈ sets, S.Definable X := fun X hX => hSets X (List.mem_cons_of_mem _ hX)
    rw [fiberwiseFrontierUnion, coordinateFiber_union, S.dim_union
      (S.definableCoordinateFiber (S.definableFiberwiseFrontier hB) x)
      (S.definableCoordinateFiber (S.definable_fiberwiseFrontierUnion sets hT) x)]
    rw [coordinateFiber_fiberwiseFrontier]
    exact max_lt (S.dim_frontier_lt_ambient (S.definableCoordinateFiber hB x)) (ih hT)

private theorem isCompact_coordinateFiber_fiberwiseFrontierUnion {m n : ℕ}
    {A : Set (Rn (m + n))} (hA : IsCompact A) (sets : List (Set (Rn (m + n))))
    (hSub : ∀ B ∈ sets, B ⊆ A) (x : Rn m) :
    IsCompact (coordinateFiber x (fiberwiseFrontierUnion sets)) := by
  induction sets with
  | nil =>
    have hE : coordinateFiber x (∅ : Set (Rn (m + n))) = ∅ := by ext y; simp [coordinateFiber]
    change IsCompact (coordinateFiber x ∅)
    rw [hE]
    exact isCompact_empty
  | cons B sets ih =>
    rw [fiberwiseFrontierUnion, coordinateFiber_union, coordinateFiber_fiberwiseFrontier]
    have hX : coordinateFiber x B ⊆ coordinateFiber x A := fun _ hz => hSub B List.mem_cons_self hz
    exact ((isCompact_coordinateFiber hA x).of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (closure_minimal hX (isCompact_coordinateFiber hA x).isClosed))).union
        (ih fun X hX => hSub X (List.mem_cons_of_mem _ hX))

private theorem OMinStructure.dim_ambientFrontierUnion_le_of_succ (S : OMinStructure) {n : ℕ}
    (sets : List (Set (Rn (1 + n)))) (hSets : ∀ B ∈ sets, S.Definable B) :
    S.dim (ambientFrontierUnion sets) ≤ (n : WithBot ℕ) := by
  have hlt : S.dim (ambientFrontierUnion sets) < ((1 + n : ℕ) : WithBot ℕ) := by
    induction sets with
    | nil =>
      change S.dim (∅ : Set (Rn (1 + n))) < _
      rw [S.dim_empty]
      exact WithBot.bot_lt_coe _
    | cons B sets ih =>
      have hB := hSets B List.mem_cons_self
      have hT : ∀ X ∈ sets, S.Definable X := fun X hX => hSets X (List.mem_cons_of_mem _ hX)
      rw [ambientFrontierUnion, S.dim_union (S.definableFrontier hB)
        (S.definableAmbientFrontierUnion sets hT)]
      exact max_lt (S.dim_frontier_lt_ambient hB) (ih hT)
  rcases (ambientFrontierUnion sets).eq_empty_or_nonempty with hE | hNe
  · rw [hE, S.dim_empty]
    exact bot_le
  obtain ⟨d, hd, _⟩ := OMinStructure.exists_dim_eq (S := S) hNe
  rw [hd] at hlt ⊢
  have hNat : d < 1 + n := WithBot.coe_lt_coe.mp hlt
  have hLe : d ≤ n := by omega
  exact WithBot.coe_le_coe.mpr hLe

private theorem ambientFrontierUnion_subset_compact {n : ℕ} {A : Set (Rn n)}
    (hA : IsCompact A) (sets : List (Set (Rn n))) (hSub : ∀ B ∈ sets, B ⊆ A) :
    ambientFrontierUnion sets ⊆ A := by
  induction sets with
  | nil => exact empty_subset _
  | cons B sets ih =>
    exact union_subset (frontier_subset_closure.trans (closure_minimal (hSub B List.mem_cons_self) hA.isClosed))
      (ih fun X hX => hSub X (List.mem_cons_of_mem _ hX))

/-- The modified frontier arrangement for a compact definable family over
a real parameter. It contains the frontiers taken in each parameter slice
and every slice of the arrangement is lower-dimensional. -/
structure ParameterFrontierArrangement (S : OMinStructure) {n : ℕ}
    (A : Set (Rn (1 + n))) (sets : List (Set (Rn (1 + n)))) where
  exceptional : Set (Rn 1)
  exceptional_finite : exceptional.Finite
  exceptional_definable : S.Definable exceptional
  carrier : Set (Rn (1 + n))
  definable : S.Definable carrier
  compact : IsCompact carrier
  subset : carrier ⊆ A
  thin : ∀ t : Rn 1, S.dim (coordinateFiber t carrier) < (n : WithBot ℕ)
  contains_frontiers : ∀ B ∈ A :: sets, fiberwiseFrontier (m := 1) (n := n) B ⊆ carrier

/-- Replace full-dimensional exceptional slices of the ambient frontier
by their slice-wise frontiers. Closing the complement of the exceptional
slices preserves thinness by Coste 4.7. -/
theorem OMinStructure.exists_parameterFrontierArrangement (S : OMinStructure)
    {n : ℕ} {A : Set (Rn (1 + n))} (hA : S.Definable A) (hCompact : IsCompact A)
    (sets : List (Set (Rn (1 + n)))) (hSets : ∀ B ∈ sets, S.Definable B ∧ B ⊆ A) :
    Nonempty (ParameterFrontierArrangement S A sets) := by
  let L := A :: sets
  have hL : ∀ B ∈ L, S.Definable B ∧ B ⊆ A := by
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact ⟨hA, Subset.rfl⟩
    · exact hSets B hB
  let G := ambientFrontierUnion L
  have hG : S.Definable G := S.definableAmbientFrontierUnion L (fun B hB => (hL B hB).1)
  have hGA : G ⊆ A := ambientFrontierUnion_subset_compact hCompact L (fun B hB => (hL B hB).2)
  have hDim : S.dim G ≤ (n : WithBot ℕ) :=
    S.dim_ambientFrontierUnion_le_of_succ L (fun B hB => (hL B hB).1)
  let C := {t : Rn 1 | S.dim (coordinateFiber t G) = (n : WithBot ℕ)}
  have hC : S.Definable C := S.definable_dim_coordinateFiber_eq hG _
  have hCFin : C.Finite := S.finite_fullDimensional_lineFibers hG hDim
  let P := rawProdSet 1 n C univ
  let U := G \ P
  let W := fiberwiseFrontierUnion (m := 1) (n := n) L
  let V := W ∩ P
  have hP : S.Definable P := S.definable_prod hC S.definable_univ
  have hU : S.Definable U := S.definable_inter hG (S.definable_compl hP)
  have hW : S.Definable W := S.definable_fiberwiseFrontierUnion L (fun B hB => (hL B hB).1)
  have hV : S.Definable V := S.definable_inter hW hP
  have hUThin (t : Rn 1) : S.dim (coordinateFiber t U) < (n : WithBot ℕ) := by
    by_cases h : t ∈ C
    · have hEmpty : coordinateFiber t U = ∅ := by
        ext y
        change (Fin.append t y ∈ G ∧ Fin.append t y ∉ P) ↔ _
        simp [P, rawProdSet, h]
      rw [hEmpty, S.dim_empty]
      exact WithBot.bot_lt_coe _
    · have hDimG : S.dim (coordinateFiber t G) < (n : WithBot ℕ) :=
        OMinStructure.dim_le_ambient.lt_of_ne h
      exact (OMinStructure.dim_mono (fun _ hz => hz.1)).trans_lt hDimG
  have hVCompact : IsCompact V := by
    have hEq : V = ⋃ t ∈ C, (fun y : Rn n => Fin.append t y) '' coordinateFiber t W := by
      ext z
      obtain ⟨⟨t, y⟩, rfl⟩ := (splitAtEquiv 1 n).symm.surjective z
      rw [splitAtEquiv_symm_apply]
      constructor
      · intro hz
        exact mem_iUnion₂.mpr ⟨t, (by simpa [P, rawProdSet] using hz.2), y, hz.1, rfl⟩
      · intro hz
        obtain ⟨w, hw, y', hy', he⟩ := mem_iUnion₂.mp hz
        have hPair := congrArg (splitAtEquiv 1 n) he
        rw [splitAtEquiv_fin_append, splitAtEquiv_fin_append] at hPair
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hPair
        exact ⟨hy', by simp [P, rawProdSet, hw]⟩
    rw [hEq]
    exact hCFin.isCompact_biUnion (fun t _ => (isCompact_coordinateFiber_fiberwiseFrontierUnion hCompact L
      (fun B hB => (hL B hB).2) t).image ((Fin.appendHomeomorph 1 n).continuous.comp
        (continuous_const.prodMk continuous_id)))
  have hWV : W ⊆ G := fiberwiseFrontierUnion_subset_ambient L
  have hFSub : closure U ∪ V ⊆ A :=
    union_subset (closure_minimal (fun _ hz => hGA hz.1) hCompact.isClosed) (fun _ hz => hGA (hWV hz.1))
  have hFDef : S.Definable (closure U ∪ V) := S.definable_union (S.definableClosure hU) hV
  refine ⟨⟨C, hCFin, hC, closure U ∪ V, hFDef,
    hCompact.of_isClosed_subset (isClosed_closure.union hVCompact.isClosed) hFSub, hFSub, ?_, ?_⟩⟩
  · intro t
    rw [coordinateFiber_union, S.dim_union
      (S.definableCoordinateFiber (S.definableClosure hU) t) (S.definableCoordinateFiber hV t)]
    exact max_lt (S.dim_coordinateFiber_closure_lt hU hUThin t)
      ((OMinStructure.dim_mono (fun _ hz => hz.1)).trans_lt
        (S.dim_fiberwiseFrontierUnion_lt L (fun B hB => (hL B hB).1) t))
  · intro B hB z hz
    have hw : z ∈ W := fiberwiseFrontier_subset_union hB hz
    by_cases hp : z ∈ P
    · exact Or.inr ⟨hw, hp⟩
    · exact Or.inl (subset_closure ⟨hWV hw, hp⟩)

end LeanOMIN
