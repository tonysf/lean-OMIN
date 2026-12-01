import LeanOMIN.Chapter2.BandCell
import LeanOMIN.Chapter2.CoordinateEval
import LeanOMIN.Chapter2.GraphCell
import LeanOMIN.Ominimal.RealField

open Set

namespace LeanOMIN.OMinStructure

/-- In the ambient coordinates `(x,t)`, the affine change of height
`(x,t) ↦ (x,a(x)+b(x)t)` and its inverse are definable on definable domains
over the base, provided the width is nonzero there. -/
theorem definableAffineFiberCharts (S : OMinStructure) [DefinableRealField S] {m : ℕ}
    {A : Set (Rn m)} {D : Set (Rn (m + 1))} {a b : Rn m → ℝ}
    (hD : S.Definable D) (ha : S.DefinableMap A a) (hb : S.DefinableMap A b)
    (hproj : MapsTo (fun z => (splitAtEquiv m 1 z).1) D A)
    (hb0 : ∀ x ∈ A, b x ≠ 0) :
    S.DefinableMap D (fun z =>
      let x := (splitAtEquiv m 1 z).1
      (x, a x + b x * z (Fin.last m))) ∧
    S.DefinableMap D (fun z =>
      let x := (splitAtEquiv m 1 z).1
      (x, (z (Fin.last m) - a x) / b x)) := by
  let base : Rn (m + 1) → Rn m := fun z => (splitAtEquiv m 1 z).1
  have hbase : S.DefinableMap D base :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb 1) hD
  have hheight : S.DefinableMap D (fun z => z (Fin.last m)) :=
    S.definable_restrict (Set.subset_univ D) hD (S.definableCoordinateEval (Fin.last m))
  have haD : S.DefinableMap D (a ∘ base) := S.definable_comp hbase ha hproj
  have hbD : S.DefinableMap D (b ∘ base) := S.definable_comp hbase hb hproj
  exact ⟨S.definableMap_prodMk hbase (definableMap_add haD (definableMap_mul hbD hheight)),
    S.definableMap_prodMk hbase (definableMap_div (definableMap_sub hheight haD) hbD
      (fun z hz => hb0 (base z) (hproj hz)))⟩

/-- The bounded band's normal form records its base point and its height rescaled to `(0,1)`. -/
theorem definableBoundedBandChart (S : OMinStructure) [DefinableRealField S] {m : ℕ}
    {A : Set (Rn m)} {a b : Rn m → ℝ} (ha : S.DefinableMap A a) (hb : S.DefinableMap A b)
    (hab : ∀ x ∈ A, a x < b x) :
    S.DefinableMap (boundedBand A a b) (fun z =>
      let x := (splitAtEquiv m 1 z).1
      (x, (z (Fin.last m) - a x) / (b x - a x))) := by
  have hD := S.definableBoundedBand ha hb
  have hproj : MapsTo (fun z => (splitAtEquiv m 1 z).1) (boundedBand A a b) A := by
    intro z hz
    change (splitAtEquiv m 1 z).1 ∈ A ∧ _ at hz
    exact hz.1
  exact (S.definableAffineFiberCharts hD ha (definableMap_sub hb ha) hproj
    (fun x hx => (sub_pos.mpr (hab x hx)).ne')).2

end LeanOMIN.OMinStructure
