import LeanOMIN.Ominimal.RealField
import Lean.Elab.Tactic.Omega

/-!
# Quantifying over the natural numbers

The example after Coste 1.13 is the relation whose second coordinate is a
natural-number multiple of its first coordinate. Its slice at one is an
infinite discrete subset of the line.
-/

open Set Function

namespace LeanOMIN

/-- The natural-number cast range is not definable in an o-minimal expansion. -/
theorem OMinStructure.not_definable_natCastRange (S : OMinStructure) :
    ¬ DefinableSetOf S.Definable (range ((↑) : ℕ → ℝ)) := by
  intro hDef
  rcases S.definableSubsetRealFiniteOrContainsIoo hDef with hFinite | ⟨a, b, hab, hSub⟩
  · exact (infinite_range_of_injective (Nat.cast_injective (R := ℝ))).not_finite hFinite
  · obtain ⟨t, hat, htb⟩ := exists_between hab
    obtain ⟨n, rfl⟩ := hSub ⟨hat, htb⟩
    obtain ⟨u, hnu, hu⟩ := exists_between (lt_min htb (lt_add_one (n : ℝ)))
    obtain ⟨m, rfl⟩ := hSub ⟨hat.trans hnu, hu.trans_le (min_le_left _ _)⟩
    have h₁ : n < m := Nat.cast_lt.mp hnu
    have h₂ : (m : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      exact (by simpa only [Nat.cast_add, Nat.cast_one] using hu.trans_le (min_le_right b ((n : ℝ) + 1)))
    have h₃ : m < n + 1 := Nat.cast_lt.mp h₂
    omega

/-- The relation in Coste's example after the first-order definability theorem. -/
theorem OMinStructure.not_definable_naturalMultipleRelation (S : OMinStructure) :
    ¬ DefinableSetOf S.Definable {p : ℝ × ℝ | ∃ n : ℕ, p.2 = n * p.1} := by
  intro hDef
  have hid : S.DefinableMap (univ : Set ℝ) (id : ℝ → ℝ) := by
    simpa only [id, one_mul, add_zero] using S.definableRealAffine 1 0
  have hMap : S.DefinableMap (univ : Set ℝ) (fun y => ((1 : ℝ), y)) :=
    S.definableMap_prodMk (S.definable_const univ (1 : ℝ) S.definable_univ) hid
  have hPre := S.definable_preimageOn hMap hDef
  apply S.not_definable_natCastRange
  have he : {y ∈ (univ : Set ℝ) | (1, y) ∈ {p : ℝ × ℝ | ∃ n : ℕ, p.2 = n * p.1}} =
      range ((↑) : ℕ → ℝ) := by
    ext y
    simp only [mem_setOf_eq, mem_univ, true_and, mul_one, mem_range]
    exact exists_congr fun _ => eq_comm
  exact he ▸ hPre

end LeanOMIN
