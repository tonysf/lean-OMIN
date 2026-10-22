import LeanOMIN.Chapter2.CoordinateEval
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.ContinuousOn

open Set

namespace LeanOMIN

/-! ### Coordinatewise eventual continuity -/

/-- Finitely many coordinatewise right-hand continuity intervals have one common interval.
The empty product is handled separately with the arbitrary positive radius `1`. -/
theorem exists_common_Ioo_continuousOn_of_coordinatewise
    {n : ℕ} {a : ℝ} {f : ℝ → Rn n}
    (hcoord : ∀ i : Fin n,
      ∃ ε > 0, ContinuousOn (fun x => f x i) (Set.Ioo a (a + ε))) :
    ∃ ε > 0, ContinuousOn f (Set.Ioo a (a + ε)) := by
  cases n with
  | zero =>
      refine ⟨1, zero_lt_one, continuousOn_pi.mpr ?_⟩
      exact fun i => Fin.elim0 i
  | succ n =>
      choose radius hradiusPos hradiusCont using hcoord
      have huniv : (Finset.univ : Finset (Fin (n + 1))).Nonempty :=
        Finset.univ_nonempty
      let ε : ℝ := Finset.univ.inf' huniv radius
      have hεpos : 0 < ε := by
        dsimp [ε]
        rw [Finset.lt_inf'_iff]
        intro i hi
        exact hradiusPos i
      refine ⟨ε, hεpos, continuousOn_pi.mpr ?_⟩
      intro i
      apply (hradiusCont i).mono
      intro x hx
      have hεle : ε ≤ radius i := by
        dsimp [ε]
        exact Finset.inf'_le radius (Finset.mem_univ i)
      have hadd : a + ε ≤ a + radius i := by
        simpa [add_comm] using add_le_add_left hεle a
      exact ⟨hx.1, hx.2.trans_le hadd⟩

namespace OMinStructure

/-- Scalar eventual continuity implies its finite-dimensional vector-valued version by applying
the scalar statement to every definable coordinate and taking a common radius. -/
theorem vectorEventuallyContinuous_of_scalar
    (S : OMinStructure)
    (scalarEventuallyContinuous :
      ∀ {a : ℝ} {g : ℝ → ℝ},
        S.DefinableMap (Set.Ioi a) g →
        ∃ ε > 0, ContinuousOn g (Set.Ioo a (a + ε)))
    {n : ℕ} {a : ℝ} {f : ℝ → Rn n}
    (hf : S.DefinableMap (Set.Ioi a) f) :
    ∃ ε > 0, ContinuousOn f (Set.Ioo a (a + ε)) := by
  apply exists_common_Ioo_continuousOn_of_coordinatewise
  intro i
  exact scalarEventuallyContinuous (S.definableMap_coordinate hf i)

end OMinStructure

end LeanOMIN
