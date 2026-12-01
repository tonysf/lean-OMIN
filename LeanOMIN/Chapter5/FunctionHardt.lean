import LeanOMIN.Chapter5.CompactProjectedFamilyTriviality
import LeanOMIN.Chapter5.FiberwiseFunctionTriviality
import LeanOMIN.Chapter5.SparsePolynomialTypes

/-!
# Compatible triviality of continuous scalar families

The compact projected induction and the graph reduction together give
Coste's Theorem 5.24 for functions continuous on each fiber.
-/

open Set Filter Function

namespace LeanOMIN

/-- Apply the compact projected induction and a finite cover of the type
space to a closed family with fibers in the unit cube. -/
theorem OMinStructure.hasClosedBoundedProjectedTrivializations (S : OMinStructure)
    [DefinableRealField S] (m n : ℕ) (ι : Type*) [Finite ι] :
    S.HasClosedBoundedProjectedTrivializations m n ι := by
  intro Z hZ W hW hSub hClosed hBound
  apply S.exists_functionTrivialization_partition_of_type_local
  intro p
  have hCompact (t : Rn m) : IsCompact (familySlice Z t) := by
    have hClosedSlice : IsClosed (familySlice Z t) :=
      hClosed.preimage (continuous_const.prodMk continuous_id)
    exact (isCompact_closedBall (0 : Rn (1 + n)) 1).of_isClosed_subset hClosedSlice
      (fun u hu => hBound (t, u) hu)
  obtain ⟨C, hC, T, _⟩ := S.hasCompactProjectedFamilyTriviality m n ι p hZ hW hSub
    (Eventually.of_forall hCompact)
  exact ⟨C, hC, ⟨T⟩⟩

/-- Coste 5.24 with fiberwise continuity. The trivialization is compatible
with every prescribed definable subfamily. -/
theorem OMinStructure.exists_fiberwiseFunctionTrivialization_partition (S : OMinStructure)
    [DefinableRealField S] {m n : ℕ} {ι : Type*} [Finite ι]
    {X : Set (Rn m × Rn n)} {f : DefinableFamilyMap S X (FullLineFamily m)}
    {Y : ι → Set (Rn m × Rn n)}
    (hf : ∀ t, ContinuousOn (fun x => f.toFun (t, x)) (familyFiber X t))
    (hY : ∀ i, DefinableSetOf S.Definable (Y i)) (hSub : ∀ i, Y i ⊆ X) :
    ∃ P : Set (Set (Rn m)), IsDefinablePartition S univ P ∧
      ∀ C ∈ P, Nonempty (DefinableFunctionTrivialization S f Y C) :=
  S.exists_fiberwiseFunctionTrivialization_partition_of_closedBounded_projection
    (S.hasClosedBoundedProjectedTrivializations m n (Option (ι ⊕ Bool))) hf hY hSub

/-- Coste 5.24 for a jointly continuous scalar family. -/
theorem OMinStructure.exists_functionTrivialization_partition (S : OMinStructure)
    [DefinableRealField S] {m n : ℕ} {ι : Type*} [Finite ι]
    {X : Set (Rn m × Rn n)} {f : DefinableFamilyMap S X (FullLineFamily m)}
    {Y : ι → Set (Rn m × Rn n)}
    (hf : ContinuousOn f.toFun X)
    (hY : ∀ i, DefinableSetOf S.Definable (Y i)) (hSub : ∀ i, Y i ⊆ X) :
    ∃ P : Set (Set (Rn m)), IsDefinablePartition S univ P ∧
      ∀ C ∈ P, Nonempty (DefinableFunctionTrivialization S f Y C) :=
  S.exists_functionTrivialization_partition_of_closedBounded_projection
    (S.hasClosedBoundedProjectedTrivializations m n (Option (ι ⊕ Bool))) hf hY hSub

/-- Coste 5.27 with fiberwise continuity. -/
theorem OMinStructure.hasFiniteFunctionTypes (S : OMinStructure) [DefinableRealField S]
    {m n : ℕ} {X : Set (Rn m × Rn n)} {f : DefinableFamilyMap S X (FullLineFamily m)}
    (hf : ∀ t, ContinuousOn (fun x => f.toFun (t, x)) (familyFiber X t)) :
    HasFiniteFunctionTypes f := by
  obtain ⟨P, hP, hTriv⟩ := S.exists_fiberwiseFunctionTrivialization_partition (f := f)
    (Y := fun _ : Empty => (∅ : Set (Rn m × Rn n))) hf (fun i => i.elim) (fun i => i.elim)
  exact hP.hasFiniteFunctionTypes hTriv

/-- Coste 5.28 in an o-minimal expansion defining the real exponential. -/
theorem OMinStructure.hasFiniteSparsePolynomialTypes (S : OMinStructure) [DefinableRealField S]
    (hExp : S.DefinableMap (univ : Set ℝ) Real.exp) (n k : ℕ) :
    HasFiniteSparsePolynomialTypes S n k :=
  S.hasFiniteSparsePolynomialTypes_of_functionTypes hExp n k
    (S.hasFiniteFunctionTypes fun _ =>
      (continuous_sparsePolynomialFamilyMap S hExp n k).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (mapsTo_univ _ _))

end LeanOMIN
