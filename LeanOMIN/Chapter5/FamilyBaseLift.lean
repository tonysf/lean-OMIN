import LeanOMIN.Chapter5.LiftedStackPrisms

/-!
# Transport from pulled-back fiber coordinates

A map of the projected coordinates lifts to the family by retaining the
parameter and the final height. Its action on each real fiber is the
ordinary base lift from the triangulation proof.
-/

open Set Function Geometry

namespace LeanOMIN

private def horizontalCylinder {n : ℕ} (K : Set (Rn n)) : Set (Rn (n + 1)) :=
  {z | (splitAtEquiv n 1 z).1 ∈ K}

private theorem definable_horizontalCylinder {S : OMinStructure} {n : ℕ} {K : Set (Rn n)}
    (hK : S.Definable K) : S.Definable (horizontalCylinder K) :=
  S.definable_preimage_coordinateEmbedding (Fin.castAddEmb 1) hK

private theorem definableMap_familyLiftBaseMap {S : OMinStructure} {m n : ℕ}
    {B : Set (Rn m)} {K : Set (Rn n)} {φ : Rn m × Rn n → Rn n}
    (hB : S.Definable B) (hK : S.Definable K) (hφ : S.DefinableMap (B ×ˢ K) φ) :
    S.DefinableMap (B ×ˢ horizontalCylinder K) (familyLiftBaseMap φ) := by
  let P := B ×ˢ horizontalCylinder K
  have hP : DefinableSetOf S.Definable P := S.definable_prod hB (definable_horizontalCylinder hK)
  have ht := S.definable_restrict (B := P) (subset_univ P) hP (S.definableMap_prod_fst (Rn m) (Rn (n + 1)))
  have hz := S.definable_restrict (B := P) (subset_univ P) hP (S.definableMap_prod_snd (Rn m) (Rn (n + 1)))
  have hFirst : S.DefinableMap (univ : Set (Rn (n + 1))) (fun z => (splitAtEquiv n 1 z).1) :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb 1) S.definable_univ
  have hSecond : S.DefinableMap (univ : Set (Rn (n + 1))) (fun z => (splitAtEquiv n 1 z).2) :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb n) S.definable_univ
  have hx := S.definable_comp hz hFirst (mapsTo_univ _ _)
  have hy := S.definable_comp hz hSecond (mapsTo_univ _ _)
  have hQ : MapsTo (fun q : Rn m × Rn (n + 1) => (q.1, (splitAtEquiv n 1 q.2).1)) P (B ×ˢ K) :=
    fun _ h => ⟨h.1, h.2⟩
  have hF := S.definable_comp (S.definableMap_prodMk ht hx) hφ hQ
  have hAppend := DefinableGerm.definableMap_append_encoded (S.definableMap_prod_fst (Rn n) (Rn 1))
    (S.definableMap_prod_snd (Rn n) (Rn 1))
  exact S.definable_comp (S.definableMap_prodMk hF hy) hAppend (mapsTo_univ _ _)

/-- The pullback along a definable family base chart is definable. -/
theorem OMinStructure.definable_familyBaseFiberPreimage (S : OMinStructure) {m n : ℕ}
    {B : Set (Rn m)} {K : Set (Rn n)} {φ : Rn m × Rn n → Rn n} {A : Set (Rn (m + (n + 1)))}
    (hB : S.Definable B) (hK : S.Definable K) (hφ : S.DefinableMap (B ×ˢ K) φ) (hA : S.Definable A) :
    DefinableSetOf S.Definable (familyBaseFiberPreimage B K φ A) := by
  let P := B ×ˢ horizontalCylinder K
  have hP : DefinableSetOf S.Definable P := S.definable_prod hB (definable_horizontalCylinder hK)
  have ht := S.definable_restrict (B := P) (subset_univ P) hP (S.definableMap_prod_fst (Rn m) (Rn (n + 1)))
  have hM := S.definableMap_prodMk ht (definableMap_familyLiftBaseMap hB hK hφ)
  have h := S.definable_preimageOn hM (definable_coordinateFamily hA)
  have he : familyBaseFiberPreimage B K φ A = {x | x ∈ P ∧ (x.1, familyLiftBaseMap φ x) ∈ coordinateFamily A} := by
    ext x
    exact mem_familyBaseFiberPreimage_iff.trans and_assoc.symm
  rw [he]
  exact h

/-- On the pullback of a definable target, lifting the base map gives a map
to the original family restricted to the same parameters. -/
def OMinStructure.familyBaseLift (S : OMinStructure) {m n : ℕ}
    {B : Set (Rn m)} {K : Set (Rn n)} {φ : Rn m × Rn n → Rn n} {A : Set (Rn (m + (n + 1)))}
    (hB : S.Definable B) (hK : S.Definable K) (hφ : S.DefinableMap (B ×ˢ K) φ) (hA : S.Definable A) :
    DefinableFamilyMap S (familyBaseFiberPreimage B K φ A) (restrictFamily (coordinateFamily A) B) where
  toFun := familyLiftBaseMap φ
  definable_domain := S.definable_familyBaseFiberPreimage hB hK hφ hA
  definable_toFun := by
    have hSub : familyBaseFiberPreimage B K φ A ⊆ B ×ˢ horizontalCylinder K := fun _ h => ⟨h.1, h.2.1⟩
    exact S.definable_restrict hSub (S.definable_familyBaseFiberPreimage hB hK hφ hA)
      (definableMap_familyLiftBaseMap hB hK hφ)
  mapsInto := fun _ h => ⟨h.1, h.2.2⟩

end LeanOMIN
