import LeanOMIN.Chapter5.GenericPointTriangulation
import LeanOMIN.Chapter5.GenericTriangulationStep

/-!
# Hardt's definable triviality theorem

The compatible generic triangulation premise follows by induction on the
fiber dimension. Descent, compactification, and compactness of the type
space then give the finite compatible partition.
-/

open Set

namespace LeanOMIN

private theorem closedBoundedGenericTriangulation_smallIndex (S : OMinStructure)
    [DefinableRealField S] (m n : ℕ) :
    ∀ (ι : Type) [Finite ι], S.HasClosedBoundedGenericTriangulation m n ι := by
  induction n with
  | zero => intro ι _; exact S.hasClosedBoundedGenericTriangulation_zero_fiber m ι
  | succ n ih => intro ι _; exact S.hasClosedBoundedGenericTriangulation_succ ih ι

/-- Every closed bounded generic fiber has a compatible triangulation by
the extension of a finite real simplicial complex. -/
theorem OMinStructure.hasClosedBoundedGenericTriangulation (S : OMinStructure)
    [DefinableRealField S] (m n : ℕ) (ι : Type*) [Finite ι] : S.HasClosedBoundedGenericTriangulation m n ι := by
  cases n with
  | zero => exact S.hasClosedBoundedGenericTriangulation_zero_fiber m ι
  | succ n => exact S.hasClosedBoundedGenericTriangulation_succ (closedBoundedGenericTriangulation_smallIndex S m n) ι

/-- Coste, Theorem 5.22. A definable family has a finite definable partition
of its parameter space with compatible, parameter-preserving trivializations
for the family and all the selected definable subfamilies. -/
theorem OMinStructure.exists_hardt_partition (S : OMinStructure) [DefinableRealField S]
    {m n : ℕ} {ι : Type*} [Finite ι] {X : Set (Rn m × Rn n)}
    {Y : ι → Set (Rn m × Rn n)} (hX : DefinableSetOf S.Definable X)
    (hY : ∀ i, DefinableSetOf S.Definable (Y i)) (hSub : ∀ i, Y i ⊆ X) :
    ∃ P : Set (Set (Rn m)), IsDefinablePartition S univ P ∧
      ∀ C ∈ P, Nonempty (DefinableFamilyTrivialization S X Y C) :=
  S.exists_hardt_partition_of_generic_triangulation
    (S.hasClosedBoundedGenericTriangulation m n (Option ι)) hX hY hSub

end LeanOMIN
