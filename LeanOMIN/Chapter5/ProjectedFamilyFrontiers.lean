import LeanOMIN.Chapter3.CoordinatewiseClosure
import LeanOMIN.Chapter4.ThinFiberClosure
import LeanOMIN.Chapter5.GenericFrontierArrangement

/-!
# Frontier arrangements preserving one coordinate in each family fiber

Take frontiers over the marked coordinate, then close only inside each
original parameter fiber. Coste 4.7 applies to that closure because the
marked coordinate is one-dimensional.
-/

open Set Function

namespace LeanOMIN

/-- Group a marked one-dimensional coordinate with the parameter block. -/
def markedCoordinateGrouping (m d : ℕ) : Fin (m + (1 + d)) ≃ Fin ((m + 1) + d) :=
  finCongr (Nat.add_assoc m 1 d).symm

@[simp] theorem reindexRn_markedCoordinateGrouping_append {m d : ℕ}
    (t : Rn m) (r : Rn 1) (u : Rn d) :
    reindexRn (markedCoordinateGrouping m d) (Fin.append t (Fin.append r u)) =
      Fin.append (Fin.append t r) u := by
  change Fin.append t (Fin.append r u) ∘ Fin.cast (Nat.add_assoc m 1 d) = _
  exact (Fin.append_assoc t r u).symm

@[simp] theorem coordinateFiber_reindex_markedCoordinateGrouping {m d : ℕ}
    (t : Rn m) (r : Rn 1) (A : Set (Rn (m + (1 + d)))) :
    coordinateFiber (Fin.append t r) (reindexSet (markedCoordinateGrouping m d) A) =
      coordinateFiber r (coordinateFiber t A) := by
  ext u
  change Fin.append (Fin.append t r) u ∈ reindexSet (markedCoordinateGrouping m d) A ↔
    Fin.append t (Fin.append r u) ∈ A
  rw [← reindexRn_markedCoordinateGrouping_append t r u, mem_reindexSet, Equiv.symm_apply_apply]

/-- The union of frontiers in slices at fixed base and marked coordinate. -/
def markedFiberFrontierUnion {m d : ℕ} (sets : List (Set (Rn (m + (1 + d))))) :
    Set (Rn (m + (1 + d))) :=
  let e := markedCoordinateGrouping m d
  reindexSet e.symm (fiberwiseFrontierUnion (m := m + 1) (d := d) (sets.map (reindexSet e)))

theorem OMinStructure.definable_markedFiberFrontierUnion (S : OMinStructure)
    {m d : ℕ} (sets : List (Set (Rn (m + (1 + d))))) (hSets : ∀ B ∈ sets, S.Definable B) :
    S.Definable (markedFiberFrontierUnion sets) := by
  unfold markedFiberFrontierUnion
  apply S.definable_reindex
  apply S.definableFiberwiseFrontierUnion
  intro W hW
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hW
  exact S.definable_reindex _ (hSets B hB)

theorem coordinateFiber_markedFiberFrontierUnion {m d : ℕ}
    (sets : List (Set (Rn (m + (1 + d))))) (t : Rn m) (r : Rn 1) :
    coordinateFiber r (coordinateFiber t (markedFiberFrontierUnion sets)) =
      ambientFrontierUnion (sets.map fun B => coordinateFiber r (coordinateFiber t B)) := by
  rw [← coordinateFiber_reindex_markedCoordinateGrouping t r]
  simp only [markedFiberFrontierUnion]
  have hCancel (Z : Set (Rn ((m + 1) + d))) :
      reindexSet (markedCoordinateGrouping m d) (reindexSet (markedCoordinateGrouping m d).symm Z) = Z := by
    simpa only [Equiv.symm_symm] using reindexSet_symm_reindexSet (markedCoordinateGrouping m d).symm Z
  rw [hCancel, coordinateFiber_fiberwiseFrontierUnion, List.map_map]
  congr 1
  apply List.map_congr_left
  intro B _
  exact coordinateFiber_reindex_markedCoordinateGrouping t r B

private theorem ambientFrontierUnion_subset_isClosed {E : Type*} [TopologicalSpace E]
    {A : Set E} (hA : IsClosed A) (sets : List (Set E)) (hSub : ∀ B ∈ sets, B ⊆ A) :
    ambientFrontierUnion sets ⊆ A := by
  induction sets with
  | nil => exact empty_subset _
  | cons B sets ih =>
    exact union_subset (frontier_subset_closure.trans (closure_minimal (hSub B List.mem_cons_self) hA))
      (ih fun X hX => hSub X (List.mem_cons_of_mem _ hX))

/-- For a definable family, take a fiberwise closed frontier arrangement
that keeps every marked slice thin, even over a higher-dimensional base. -/
theorem OMinStructure.exists_projectedFamilyFrontierArrangement (S : OMinStructure)
    {m d : ℕ} {A : Set (Rn (m + (1 + d)))} (hA : S.Definable A)
    (sets : List (Set (Rn (m + (1 + d))))) (hSets : ∀ B ∈ sets, S.Definable B ∧ B ⊆ A) :
    ∃ F : Set (Rn (m + (1 + d))), S.Definable F ∧
      (∀ t, IsCompact (coordinateFiber t A) →
        IsCompact (coordinateFiber t F) ∧ coordinateFiber t F ⊆ coordinateFiber t A) ∧
      (∀ (t : Rn m) (r : Rn 1), S.dim (coordinateFiber r (coordinateFiber t F)) < (d : WithBot ℕ)) ∧
      ∀ B ∈ A :: sets, ∀ (t : Rn m) (r : Rn 1),
        frontier (coordinateFiber r (coordinateFiber t B)) ⊆ coordinateFiber r (coordinateFiber t F) := by
  let L := A :: sets
  have hL (B : Set (Rn (m + (1 + d)))) (hB : B ∈ L) : S.Definable B ∧ B ⊆ A := by
    rcases List.mem_cons.mp hB with rfl | hB
    · exact ⟨hA, Subset.rfl⟩
    · exact hSets B hB
  let W := markedFiberFrontierUnion L
  have hW : S.Definable W := S.definable_markedFiberFrontierUnion L (fun B hB => (hL B hB).1)
  let F := fiberwiseClosure (m := m) (n := 1 + d) W
  have hF : S.Definable F := S.definableFiberwiseClosure hW
  have hThin (t : Rn m) (r : Rn 1) : S.dim (coordinateFiber r (coordinateFiber t W)) < (d : WithBot ℕ) := by
    dsimp only [W]
    rw [← coordinateFiber_reindex_markedCoordinateGrouping t r]
    simp only [markedFiberFrontierUnion]
    have hCancel (Z : Set (Rn ((m + 1) + d))) :
        reindexSet (markedCoordinateGrouping m d) (reindexSet (markedCoordinateGrouping m d).symm Z) = Z := by
      simpa only [Equiv.symm_symm] using reindexSet_symm_reindexSet (markedCoordinateGrouping m d).symm Z
    rw [hCancel]
    apply S.dim_coordinateFiber_fiberwiseFrontierUnion_lt
    intro Z hZ
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hZ
    exact S.definable_reindex _ (hL B hB).1
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · intro t ht
    have hWSub : coordinateFiber t W ⊆ coordinateFiber t A := by
      intro z hz
      obtain ⟨⟨r, u⟩, rfl⟩ := (splitAtEquiv 1 d).symm.surjective z
      rw [splitAtEquiv_symm_apply] at hz ⊢
      change u ∈ coordinateFiber r (coordinateFiber t W) at hz
      change u ∈ coordinateFiber r (coordinateFiber t A)
      rw [coordinateFiber_markedFiberFrontierUnion] at hz
      refine ambientFrontierUnion_subset_isClosed (isCompact_coordinateFiber ht r).isClosed _ ?_ hz
      intro Z hZ
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hZ
      exact fun _ hx => (hL B hB).2 hx
    have hSub : closure (coordinateFiber t W) ⊆ coordinateFiber t A :=
      closure_minimal hWSub ht.isClosed
    dsimp only [F]
    rw [coordinateFiber_fiberwiseClosure]
    exact ⟨ht.of_isClosed_subset isClosed_closure hSub, hSub⟩
  · intro t r
    dsimp only [F]
    rw [coordinateFiber_fiberwiseClosure]
    exact S.dim_coordinateFiber_closure_lt (S.definableCoordinateFiber hW t) (hThin t) r
  · intro B hB t r
    apply Subset.trans _ (show coordinateFiber r (coordinateFiber t W) ⊆ _ from fun _ hz => by
      change Fin.append r _ ∈ coordinateFiber t F
      dsimp only [F]
      rw [coordinateFiber_fiberwiseClosure]
      exact subset_closure hz)
    rw [coordinateFiber_markedFiberFrontierUnion]
    exact frontier_subset_ambientFrontierUnion (List.mem_map_of_mem hB)

end LeanOMIN
