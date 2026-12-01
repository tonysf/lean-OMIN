import LeanOMIN.Chapter2.GraphCell

open Set Function

namespace LeanOMIN.OMinStructure

/-- Definability of a function is equivalent to definability in its
chosen Euclidean coordinates. -/
theorem definableMap_iff_encoded (S : OMinStructure) {α β : Type} [RnEncoding α] [RnEncoding β]
    {A : Set α} {f : α → β} :
    S.DefinableMap A f ↔
      S.DefinableMap (encodeSet α A) (RnEncoding.equiv ∘ f ∘ (RnEncoding.equiv (α := α)).symm) := by
  let m := RnEncoding.dim α
  let n := RnEncoding.dim β
  let e := RnEncoding.equiv (α := α)
  let h := RnEncoding.equiv (α := β)
  change S.Definable (encodeSet (α × β) (rawGraph A f)) ↔
    S.Definable (encodeSet (Rn m × Rn n) (rawGraph (encodeSet α A) (h ∘ f ∘ e.symm)))
  suffices he : encodeSet (α × β) (rawGraph A f) =
      encodeSet (Rn m × Rn n) (rawGraph (encodeSet α A) (h ∘ f ∘ e.symm)) by rw [he]
  ext z
  let p := splitAtEquiv m n z
  change (e.symm p.1 ∈ A ∧ h.symm p.2 = f (e.symm p.1)) ↔
    e.symm p.1 ∈ A ∧ p.2 = h (f (e.symm p.1))
  exact and_congr_right (fun _ => h.symm_apply_eq)

/-- The first coordinate block projection is definable on the product. -/
theorem definableMap_prod_fst (S : OMinStructure) (α β : Type) [RnEncoding α] [RnEncoding β] :
    S.DefinableMap (univ : Set (α × β)) Prod.fst := by
  apply (S.definableMap_iff_encoded).mpr
  have h : encodeSet (α × β) (univ : Set (α × β)) = univ := by simp [encodeSet]
  rw [h]
  convert S.definableMap_coordinateEmbedding (Fin.castAddEmb (RnEncoding.dim β)) S.definable_univ using 1
  ext z j
  change (RnEncoding.equiv (α := α) ((RnEncoding.equiv (α := α)).symm
    ((splitAtEquiv (RnEncoding.dim α) (RnEncoding.dim β) z).1))) j = z (Fin.castAdd (RnEncoding.dim β) j)
  rw [Equiv.apply_symm_apply]
  rfl

/-- The second coordinate block projection is definable on the product. -/
theorem definableMap_prod_snd (S : OMinStructure) (α β : Type) [RnEncoding α] [RnEncoding β] :
    S.DefinableMap (univ : Set (α × β)) Prod.snd := by
  apply (S.definableMap_iff_encoded).mpr
  have h : encodeSet (α × β) (univ : Set (α × β)) = univ := by simp [encodeSet]
  rw [h]
  convert S.definableMap_coordinateEmbedding (Fin.natAddEmb (RnEncoding.dim α)) S.definable_univ using 1
  ext z j
  change (RnEncoding.equiv (α := β) ((RnEncoding.equiv (α := β)).symm
    ((splitAtEquiv (RnEncoding.dim α) (RnEncoding.dim β) z).2))) j = z (Fin.natAdd (RnEncoding.dim α) j)
  rw [Equiv.apply_symm_apply]
  rfl

end LeanOMIN.OMinStructure
