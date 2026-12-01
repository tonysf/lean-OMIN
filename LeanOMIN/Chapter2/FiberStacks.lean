import LeanOMIN.Chapter2.BandSelectors
import LeanOMIN.Chapter2.CylindricalCells
import LeanOMIN.Chapter2.GoodFibers

open Set

namespace LeanOMIN

/-- The gap at index `i` lies above cuts with index below `i` and below all other cuts.
The first and last gaps are unbounded when there is at least one cut. -/
def cutGap {α : Type*} [LT α] {k : ℕ} (cut : Fin k → α) (i : Fin (k + 1)) : Set α :=
  {t | (∀ j : Fin k, j.val < i.val → cut j < t) ∧
    ∀ j : Fin k, i.val ≤ j.val → t < cut j}

theorem isPreconnected_cutGap {k : ℕ} (cut : Fin k → ℝ) (i : Fin (k + 1)) :
    IsPreconnected (cutGap cut i) := by
  apply Set.OrdConnected.isPreconnected
  refine ⟨?_⟩
  intro a ha b hb t ht
  exact ⟨fun j hj => (ha.1 j hj).trans_le ht.1, fun j hj => ht.2.trans_lt (hb.2 j hj)⟩

theorem cutGap_disjoint_range {α : Type*} [Preorder α] {k : ℕ}
    (cut : Fin k → α) (i : Fin (k + 1)) :
    Disjoint (cutGap cut i) (range cut) := by
  apply disjoint_left.mpr
  rintro _ ht ⟨j, rfl⟩
  rcases lt_or_ge j.val i.val with hj | hj
  · exact (lt_irrefl _) (ht.1 j hj)
  · exact (lt_irrefl _) (ht.2 j hj)

theorem cutGap_disjoint {α : Type*} [Preorder α] {k : ℕ}
    (cut : Fin k → α) {i j : Fin (k + 1)} (hne : i ≠ j) :
    Disjoint (cutGap cut i) (cutGap cut j) := by
  have hlt : ∀ a b : Fin (k + 1), a < b → Disjoint (cutGap cut a) (cutGap cut b) := by
    intro a b hab
    let c : Fin k := ⟨a.val, lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩
    exact disjoint_left.mpr fun _ ha hb => lt_asymm (ha.2 c le_rfl) (hb.1 c hab)
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt _ _ h
  · exact (hlt _ _ h).symm

theorem mem_range_or_exists_mem_cutGap {α : Type*} [LinearOrder α] {k : ℕ} {cut : Fin k → α}
    (hcut : StrictMono cut) (t : α) : t ∈ range cut ∨ ∃ i, t ∈ cutGap cut i := by
  classical
  by_cases ht : t ∈ range cut
  · exact Or.inl ht
  right
  by_cases h : ∃ j : Fin k, t < cut j
  · let Q : Finset (Fin k) := Finset.univ.filter fun j => t < cut j
    have hQ : Q.Nonempty := by
      obtain ⟨j, hj⟩ := h
      exact ⟨j, by simp [Q, hj]⟩
    let a := Q.min' hQ
    have ha : a ∈ Q := Q.min'_mem hQ
    let i : Fin (k + 1) := a.castSucc
    refine ⟨i, ?_, ?_⟩
    · intro j hj
      apply lt_of_le_of_ne
      · apply le_of_not_gt
        intro hnear
        have hmin := Finset.min'_le Q j (by simpa [Q] using hnear)
        exact (not_le_of_gt hj) hmin
      · exact fun he => ht ⟨j, he⟩
    · intro j hj
      exact (show t < cut a from by simpa [Q] using ha).trans_le (hcut.monotone hj)
  · refine ⟨Fin.last k, ?_, ?_⟩
    · intro j _
      exact lt_of_le_of_ne (le_of_not_gt fun hj => h ⟨j, hj⟩) (fun he => ht ⟨j, he⟩)
    · intro j hj
      exact (not_le_of_gt j.isLt hj).elim

/-- Ordering a finite fiber by rank gives strictly increasing heights. -/
theorem strictMono_orderedFiberFunction {m : ℕ} {A : Set (Rn (m + 1))} {x : Rn m}
    (hfin : Finite {t : ℝ // Fin.append x (scalarToRn1 t) ∈ A}) :
    StrictMono (fun i : Fin (fiberCard A x) => orderedFiberFunction A i x) := by
  intro i j hij
  have hi := (mem_orderedFiberDomain_iff_card hfin (k := i)).mpr i.isLt
  have hj := (mem_orderedFiberDomain_iff_card hfin (k := j)).mpr j.isLt
  have hci := ((fin_append_mem_orderedFiberGraph_iff_card hfin).mp
    (orderedFiberFunction_mem_graph hi)).2
  have hcj := ((fin_append_mem_orderedFiberGraph_iff_card hfin).mp
    (orderedFiberFunction_mem_graph hj)).2
  apply lt_of_not_ge
  intro hle
  let F : Set ℝ := {t | Fin.append x (scalarToRn1 t) ∈ A}
  let Fi := {t ∈ F | t < orderedFiberFunction A i x}
  let Fj := {t ∈ F | t < orderedFiberFunction A j x}
  have hs : Fj ⊆ Fi := fun _ hz => ⟨hz.1, hz.2.trans_le hle⟩
  letI : Finite Fi := (show F.Finite from hfin).subset (fun _ hz => hz.1)
  have hcard := Nat.card_le_card_of_injective (Set.inclusion hs) (Set.inclusion_injective hs)
  change Nat.card {t : ℝ // Fin.append x (scalarToRn1 t) ∈ A ∧ t < orderedFiberFunction A j x} ≤
    Nat.card {t : ℝ // Fin.append x (scalarToRn1 t) ∈ A ∧ t < orderedFiberFunction A i x} at hcard
  rw [hci, hcj] at hcard
  exact (not_le_of_gt hij) hcard

/-- Every point has a unique base point and scalar height in the split coordinates. -/
theorem fin_append_scalar_split {m : ℕ} (z : Rn (m + 1)) :
    Fin.append (splitAtEquiv m 1 z).1 (scalarToRn1 (rn1ToScalar (splitAtEquiv m 1 z).2)) = z := by
  rw [scalarToRn1_rn1ToScalar, ← splitAtEquiv_symm_apply, Equiv.symm_apply_apply]

end LeanOMIN
