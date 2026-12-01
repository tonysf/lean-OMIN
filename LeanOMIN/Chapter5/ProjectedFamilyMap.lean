import LeanOMIN.Chapter5.FunctionFamilyTriviality

open Set Function

namespace LeanOMIN

/-- The first coordinate block, treated as a scalar family map. -/
def OMinStructure.firstCoordinateFamilyMap (S : OMinStructure) {m n : ℕ}
    {Z : Set (Rn m × Rn (1 + n))} (hZ : DefinableSetOf S.Definable Z) :
    DefinableFamilyMap S Z (FullLineFamily m) where
  toFun p := (splitAtEquiv 1 n p.2).1
  definable_domain := hZ
  definable_toFun := S.definable_comp (f := Prod.snd) (g := fun w : Rn (1 + n) => w ∘ Fin.castAddEmb n)
    (S.definable_restrict (subset_univ Z) hZ (S.definableMap_prod_snd (Rn m) (Rn (1 + n))))
    (S.definableMap_coordinateEmbedding (Fin.castAddEmb n) S.definable_univ) (mapsTo_univ _ _)
  mapsInto := fun _ _ => mem_univ _

end LeanOMIN
