import LeanOMIN.Ominimal.RealField

open Set

namespace LeanOMIN.OMinStructure

/-- Taking the pointwise maximum of definable scalar maps preserves definability. -/
theorem definableMap_max (S : OMinStructure) {α : Type} [RnEncoding α] {A : Set α} {p q : α → ℝ}
    (hA : DefinableSetOf S.Definable A) (hp : S.DefinableMap A p) (hq : S.DefinableMap A q) :
    S.DefinableMap A (fun x => max (p x) (q x)) := by
  have hDist : S.DefinableMap A (fun x => |p x - q x|) :=
    S.definable_comp (definableMap_sub hp hq) S.definableAbs (mapsTo_univ _ _)
  have hHalf : S.DefinableMap A (fun _ => (1 / 2 : ℝ)) := S.definable_const _ _ hA
  have hFormula : S.DefinableMap A (fun x => (1 / 2 : ℝ) * (p x + q x + |p x - q x|)) :=
    definableMap_mul hHalf (definableMap_add (definableMap_add hp hq) hDist)
  convert hFormula using 1
  funext x
  rcases le_total (p x) (q x) with hLe | hLe
  · rw [max_eq_right hLe, abs_of_nonpos (sub_nonpos.mpr hLe)]
    ring
  · rw [max_eq_left hLe, abs_of_nonneg (sub_nonneg.mpr hLe)]
    ring

theorem definableMap_min (S : OMinStructure) {α : Type} [RnEncoding α] {A : Set α} {p q : α → ℝ}
    (hA : DefinableSetOf S.Definable A) (hp : S.DefinableMap A p) (hq : S.DefinableMap A q) :
    S.DefinableMap A (fun x => min (p x) (q x)) := by
  have h := definableMap_sub (definableMap_add hp hq) (S.definableMap_max hA hp hq)
  convert h using 1
  funext x
  linarith [min_add_max (p x) (q x)]

end LeanOMIN.OMinStructure
