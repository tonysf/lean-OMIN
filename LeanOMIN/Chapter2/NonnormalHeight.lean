import LeanOMIN.Chapter2.NormalDefinable

open Set

namespace LeanOMIN

private def nonnormalHeights {m : ℕ} (A : Set (Rn (m + 1))) (x : Rn m) : Set ℝ :=
  Icc (-1) 1 ∩ {t | normalFiberPoint A x t}ᶜ

private theorem isCompact_nonnormalHeights {m : ℕ} (A : Set (Rn (m + 1))) (x : Rn m) :
    IsCompact (nonnormalHeights A x) := by
  have hopen : IsOpen {t | normalFiberPoint A x t} :=
    (isOpen_normalFiberPoints A).preimage (continuous_const.prodMk continuous_id)
  exact isCompact_Icc.inter_right hopen.isClosed_compl

/-- Select a nonnormal height over every bad point by taking the minimum
of its nonempty compact set of nonnormal heights in `[-1,1]`. -/
theorem OMinStructure.definableNonnormalHeight (S : OMinStructure) [DefinableRealField S]
    {m : ℕ} {A : Set (Rn (m + 1))} (hA : S.Definable A)
    (hfin : ∀ y : Rn m, Finite {t : ℝ // Fin.append y (scalarToRn1 t) ∈ A})
    (hbounded : ∀ ⦃y : Rn m⦄ ⦃t : ℝ⦄, Fin.append y (scalarToRn1 t) ∈ A → t ∈ Icc (-1 : ℝ) 1) :
    ∃ β : Rn m → ℝ, S.DefinableMap (goodFiberLocus A)ᶜ β ∧
      ∀ x ∈ (goodFiberLocus A)ᶜ, β x ∈ Icc (-1 : ℝ) 1 ∧ ¬ normalFiberPoint A x (β x) := by
  classical
  let bad := (goodFiberLocus A)ᶜ
  let β (x : Rn m) := sInf (nonnormalHeights A x)
  have hleast {x : Rn m} (hx : x ∈ bad) : IsLeast (nonnormalHeights A x) (β x) := by
    apply (isCompact_nonnormalHeights A x).isLeast_sInf
    by_contra hnone
    apply hx
    refine mem_goodFiberLocus_of_normal hfin isCompact_Icc hbounded ?_
    intro t ht
    by_contra hn
    exact hnone ⟨t, ht, hn⟩
  have hrange : DefinableSetOf S.Definable {p : Rn m × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} :=
    S.definable_preimage_coordinateEmbedding (Fin.natAddEmb m) (S.definableIcc (-1) 1)
  have hheight : DefinableSetOf S.Definable {p : Rn m × ℝ | p.2 ∈ nonnormalHeights A p.1} :=
    S.definable_inter hrange (S.definable_compl (S.definableNormalFiberPoints hA))
  let T := (Rn m × ℝ) × ℝ
  have hx : S.DefinableMap (Set.univ : Set T) (fun p => p.1.1) :=
    S.definableMap_coordinateEmbedding ((Fin.castAddEmb 1).trans (Fin.castAddEmb 1))
      S.definable_univ
  have hs : S.DefinableMap (Set.univ : Set T) (fun p => p.2) :=
    S.definableCoordinateEval (Fin.last (m + 1))
  have hw : DefinableSetOf S.Definable {p : T | p.2 ∈ nonnormalHeights A p.1.1} := by
    simpa only [Set.mem_univ, true_and] using
      S.definable_preimageOn (S.definableMap_prodMk hx hs) hheight
  have hlt : DefinableSetOf S.Definable {p : T | p.2 < p.1.2} :=
    S.definable_lt_coordinates (Fin.last (m + 1)) (Fin.castAdd 1 (Fin.last m))
  have hsmaller : DefinableSetOf S.Definable
      {p : Rn m × ℝ | ∃ u ∈ nonnormalHeights A p.1, u < p.2} :=
    S.definable_existsLast (S.definable_inter hw hlt)
  refine ⟨β, ?_, fun _ hx => (hleast hx).1⟩
  change S.Definable (encodeSet (Rn m × ℝ) (rawGraph bad β))
  convert S.definable_inter hheight (S.definable_compl hsmaller) using 1
  ext z
  let p := (RnEncoding.equiv (α := Rn m × ℝ)).symm z
  change (p.1 ∈ bad ∧ p.2 = β p.1) ↔
    p.2 ∈ nonnormalHeights A p.1 ∧ ¬ ∃ u ∈ nonnormalHeights A p.1, u < p.2
  constructor
  · rintro ⟨hx, heq⟩
    rw [heq]
    exact ⟨(hleast hx).1, fun ⟨u, hu, hlt⟩ => (not_lt_of_ge ((hleast hx).2 hu)) hlt⟩
  · rintro ⟨ht, hmin⟩
    have hx : p.1 ∈ bad := fun hgood => ht.2 (normalFiberPoint_of_good hfin hgood p.2)
    have h : IsLeast (nonnormalHeights A p.1) p.2 :=
      ⟨ht, fun u hu => le_of_not_gt fun hlt => hmin ⟨u, hu, hlt⟩⟩
    exact ⟨hx, h.unique (hleast hx)⟩

end LeanOMIN
