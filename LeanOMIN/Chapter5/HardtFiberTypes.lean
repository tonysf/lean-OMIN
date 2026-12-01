import LeanOMIN.Chapter5.FiniteFiberTypes
import LeanOMIN.Chapter5.Hardt

open Set

namespace LeanOMIN

/-- Coste, Corollary 5.25. Only finitely many compatible definable topological
types occur in a definable family with designated subfamilies. -/
theorem OMinStructure.hasFiniteCompatibleFiberTypes (S : OMinStructure)
    {m n : ℕ} {ι : Type*} [Finite ι] {X : Set (Rn m × Rn n)} {Y : ι → Set (Rn m × Rn n)}
    (hX : DefinableSetOf S.Definable X) (hY : ∀ i, DefinableSetOf S.Definable (Y i))
    (hSub : ∀ i, Y i ⊆ X) : HasFiniteCompatibleFiberTypes S univ X Y := by
  obtain ⟨_, hP, hTriv⟩ := S.exists_hardt_partition hX hY hSub
  exact hP.hasFiniteCompatibleFiberTypes hTriv

end LeanOMIN
