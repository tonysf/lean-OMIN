import Mathlib.Topology.Order.DenselyOrdered

open Set

namespace LeanOMIN

/-- A set presented as a finite union of points and open intervals with
endpoints in the underlying order. -/
def IsFiniteUnionOfBoundedIntervalsAndPoints {F : Type*} [Preorder F] (X : Set F) : Prop :=
  ∃ pieces : List (Set F), X = pieces.foldr (· ∪ ·) ∅ ∧
    ∀ P ∈ pieces, (∃ x, P = {x}) ∨ ∃ l r, l < r ∧ P = Ioo l r

/-- A nonempty finite union of points and bounded intervals has endpoints
in a densely ordered set, without an ambient completeness assumption. -/
theorem IsFiniteUnionOfBoundedIntervalsAndPoints.exists_endpoints {F : Type*}
    [LinearOrder F] [DenselyOrdered F] {X : Set F}
    (hX : IsFiniteUnionOfBoundedIntervalsAndPoints X) (hNonempty : X.Nonempty) :
    ∃ l r, IsGLB X l ∧ IsLUB X r := by
  obtain ⟨pieces, rfl, hPieces⟩ := hX
  induction pieces with
  | nil => exact (not_nonempty_empty hNonempty).elim
  | cons P L ih =>
    have hHead : ∃ l r, IsGLB P l ∧ IsLUB P r := by
      rcases hPieces P List.mem_cons_self with ⟨x, rfl⟩ | ⟨l, r, h, rfl⟩
      · exact ⟨x, x, isGLB_singleton, isLUB_singleton⟩
      · exact ⟨l, r, isGLB_Ioo h, isLUB_Ioo h⟩
    obtain ⟨l, r, hL, hR⟩ := hHead
    change ∃ a b, IsGLB (P ∪ L.foldr (· ∪ ·) ∅) a ∧ IsLUB (P ∪ L.foldr (· ∪ ·) ∅) b
    by_cases hTail : (L.foldr (· ∪ ·) ∅).Nonempty
    · obtain ⟨l', r', hL', hR'⟩ := ih (fun Q hQ => hPieces Q (List.mem_cons_of_mem _ hQ)) hTail
      exact ⟨l ⊓ l', r ⊔ r', hL.union hL', hR.union hR'⟩
    · rw [not_nonempty_iff_eq_empty.mp hTail, union_empty]
      exact ⟨l, r, hL, hR⟩

/-- A finite union of points, bounded open intervals, and open rays. -/
def IsFiniteUnionOfIntervalsAndPoints {F : Type*} [Preorder F] (X : Set F) : Prop :=
  ∃ pieces : List (Set F), X = pieces.foldr (· ∪ ·) ∅ ∧
    ∀ P ∈ pieces, (∃ x, P = {x}) ∨ (∃ l r, l < r ∧ P = Ioo l r) ∨
      (∃ r, P = Iio r) ∨ (∃ l, P = Ioi l) ∨ P = univ

/-- Coste, Exercise 1.8. A nonempty set given by finitely many open interval
and singleton pieces has a supremum in the underlying order or is
unbounded above. -/
theorem IsFiniteUnionOfIntervalsAndPoints.exists_isLUB_or_unbounded {F : Type*}
    [LinearOrder F] [DenselyOrdered F] [NoMaxOrder F] {X : Set F}
    (hX : IsFiniteUnionOfIntervalsAndPoints X) (hNonempty : X.Nonempty) :
    (∃ r, IsLUB X r) ∨ ¬ BddAbove X := by
  by_cases hBound : BddAbove X
  · left
    obtain ⟨pieces, rfl, hPieces⟩ := hX
    induction pieces with
    | nil => exact (not_nonempty_empty hNonempty).elim
    | cons P L ih =>
      let Tail := L.foldr (· ∪ ·) (∅ : Set F)
      have hAll : BddAbove (P ∪ Tail) := hBound
      have hHead : ∃ r, IsLUB P r := by
        rcases hPieces P List.mem_cons_self with ⟨x, rfl⟩ | ⟨l, r, h, rfl⟩ | ⟨r, rfl⟩ |
            ⟨l, rfl⟩ | rfl
        · exact ⟨x, isLUB_singleton⟩
        · exact ⟨r, isLUB_Ioo h⟩
        · exact ⟨r, isLUB_Iio⟩
        · exact (not_bddAbove_Ioi l (hAll.mono subset_union_left)).elim
        · exact (not_bddAbove_univ (hAll.mono subset_union_left)).elim
      obtain ⟨r, hR⟩ := hHead
      change ∃ r', IsLUB (P ∪ Tail) r'
      by_cases hTail : Tail.Nonempty
      · have hTailSup : ∃ r', IsLUB Tail r' := by
          apply ih
          · exact fun Q hQ => hPieces Q (List.mem_cons_of_mem _ hQ)
          · exact hTail
          · exact hAll.mono subset_union_right
        obtain ⟨r', hR'⟩ := hTailSup
        exact ⟨max r r', hR.union hR'⟩
      · rw [not_nonempty_iff_eq_empty.mp hTail, union_empty]
        exact ⟨r, hR⟩
  · exact Or.inr hBound

end LeanOMIN
