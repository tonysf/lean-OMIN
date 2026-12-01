import LeanOMIN.Chapter2.CoordinateEval
import LeanOMIN.Ominimal.RealField
import Mathlib.Data.Real.Sqrt

open Set

namespace LeanOMIN.OMinStructure

/-- The square-root function on the nonnegative half-line is definable. -/
theorem definableMap_sqrtOn_nonnegative (S : OMinStructure) :
    S.DefinableMap (Ici (0 : ℝ)) Real.sqrt := by
  let D := (univ : Set (ℝ × ℝ))
  have hD : DefinableSetOf S.Definable D := S.definable_univ
  have hx : S.DefinableMap D Prod.fst := S.definableCoordinateEval (0 : Fin 2)
  have hy : S.DefinableMap D Prod.snd := S.definableCoordinateEval (1 : Fin 2)
  have h0 := S.definable_const D (0 : ℝ) hD
  have hxNonnegative := S.definable_compl (S.definable_lt_of_definableMaps hx h0)
  have hyNonnegative := S.definable_compl (S.definable_lt_of_definableMaps hy h0)
  have hEquality := S.definable_eq_of_definableMaps hx (definableMap_mul hy hy)
  change S.Definable (encodeSet (ℝ × ℝ) (rawGraph (Ici 0) Real.sqrt))
  convert S.definable_inter hxNonnegative (S.definable_inter hyNonnegative hEquality) using 1
  ext z
  let p := (RnEncoding.equiv (α := ℝ × ℝ)).symm z
  change (0 ≤ p.1 ∧ p.2 = Real.sqrt p.1) ↔
    (¬ (True ∧ p.1 < 0)) ∧ (¬ (True ∧ p.2 < 0)) ∧ (True ∧ p.1 = p.2 * p.2)
  simp only [true_and, not_lt]
  refine and_congr_right fun h => ⟨?_, ?_⟩
  · intro he
    rw [he]
    exact ⟨Real.sqrt_nonneg _, (Real.mul_self_sqrt h).symm⟩
  · rintro ⟨h₂, he⟩
    exact ((Real.sqrt_eq_iff_mul_self_eq h h₂).mpr he).symm

end LeanOMIN.OMinStructure
