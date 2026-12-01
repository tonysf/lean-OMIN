import LeanOMIN.Chapter5.LineParameterTriviality

open Set Function

namespace LeanOMIN

/-- The usual encoding of a scalar parameter followed by fiber coordinates. -/
abbrev lineParameterEncoding (n : ℕ) : ℝ × Rn n ≃ Rn (1 + n) :=
  RnEncoding.equiv (α := ℝ × Rn n)

@[simp] theorem lineParameterEncoding_apply {n : ℕ} (p : ℝ × Rn n) :
    lineParameterEncoding n p = Fin.append (scalarToRn1 p.1) p.2 :=
  splitAtEquiv_symm_apply _ _

@[simp] theorem lineParameterEncoding_first {n : ℕ} (p : ℝ × Rn n) :
    lineParameterEncoding n p 0 = p.1 := by
  rw [lineParameterEncoding_apply]
  change Fin.append (scalarToRn1 p.1) p.2 (Fin.castAdd n (0 : Fin 1)) = p.1
  rw [Fin.append_left]
  rfl

@[simp] theorem withLineParameter_encoding {n : ℕ} (t : ℝ) (p : ℝ × Rn n) :
    withLineParameter t (lineParameterEncoding n p) = Fin.append (scalarToRn1 t) p.2 := by
  ext i
  refine Fin.addCases (m := 1) (n := n) ?_ ?_ i
  · intro j
    have hj : Fin.castAdd n j = 0 := Fin.eq_zero j ▸ rfl
    rw [hj, withLineParameter_first]
    exact (lineParameterEncoding_first (t, p.2)).symm.trans
      (congrArg (fun z : Rn (1 + n) => z 0) (lineParameterEncoding_apply (t, p.2)))
  · intro j
    have hj : Fin.natAdd 1 j ≠ 0 := by
      intro he
      have h := congrArg Fin.val he
      simp at h
    rw [withLineParameter_of_ne _ _ hj, lineParameterEncoding_apply, Fin.append_right, Fin.append_right]

/-- The scalar-first encoding is a definable homeomorphism of the two
coordinate representations of the same ambient space. -/
def OMinStructure.lineParameterPairHomeomorph (S : OMinStructure) (n : ℕ) :
    DefinableHomeomorph S (univ : Set (ℝ × Rn n)) (univ : Set (Rn (1 + n))) := by
  refine DefinableHomeomorph.ofEncoding S (ℝ × Rn n) ?_ ?_
  ·
    change Continuous (fun p : ℝ × Rn n => lineParameterEncoding n p)
    simp only [lineParameterEncoding_apply]
    have hScalar : Continuous scalarToRn1 := continuous_pi fun _ => continuous_id
    exact (Fin.continuous_append 1 n).comp ((hScalar.comp continuous_fst).prodMk continuous_snd)
  ·
    change Continuous (fun z => (rn1ToScalar (splitAtEquiv 1 n z).1, (splitAtEquiv 1 n z).2))
    have hHead : Continuous (fun z => rn1ToScalar (splitAtEquiv 1 n z).1) := continuous_apply 0
    have hTail : Continuous (fun z => (splitAtEquiv 1 n z).2) := continuous_pi fun i => by
      change Continuous (fun z : Rn (1 + n) => z (Fin.natAdd 1 i))
      exact continuous_apply _
    exact hHead.prodMk hTail

/-- Hardt triviality over one real parameter, in product form. The fiber over
one reference parameter gives the product model, with any listed definable
subfamilies trivialized by the same homeomorphism. -/
theorem OMinStructure.exists_lineHardtTrivialization (S : OMinStructure) {n : ℕ}
    {X : Set (Rn (1 + n))} (hX : S.Definable X)
    (sets : List (Set (Rn (1 + n)))) (hSets : ∀ Y ∈ sets, S.Definable Y) :
    ∃ P : Set (Set ℝ), IsDefinableLinePartition S univ P ∧ ∀ C ∈ P,
      ∃ c ∈ C, let F := coordinateFiber (scalarToRn1 c) X
        ∃ e : DefinableHomeomorph S (C ×ˢ F) (lineParameterRestriction X C),
          (∀ p ∈ C ×ˢ F, e.forward p 0 = p.1) ∧
          ∀ Y ∈ sets, ∀ p ∈ C ×ˢ F, e.forward p ∈ Y ↔ Fin.append (scalarToRn1 c) p.2 ∈ Y := by
  have hAll (Y : Set (Rn (1 + n))) (hY : Y ∈ X :: sets) : S.Definable Y := by
    rcases List.mem_cons.mp hY with rfl | hY
    · exact hX
    · exact hSets Y hY
  obtain ⟨P, hP, hPieces⟩ := S.exists_lineParameterTrivialization (X :: sets) hAll
  refine ⟨P, hP, ?_⟩
  intro C hC
  obtain ⟨c, hc, e, hHeight, hMatch⟩ := hPieces C hC
  let F := coordinateFiber (scalarToRn1 c) X
  let M := lineParameterCylinder n C
  let P₀ := S.lineParameterPairHomeomorph n
  let D : Set (ℝ × Rn n) := C ×ˢ univ
  have hCdef := hP.definable C hC
  have hDdef : DefinableSetOf S.Definable D := S.definable_prod hCdef S.definable_univ
  have hMdef : S.Definable M := S.definable_lineParameterRestriction S.definable_univ hCdef
  let P₁ : DefinableHomeomorph S D M := P₀.restrict (subset_univ _) (subset_univ _) hDdef hMdef
    (fun p _ => by
      change (lineParameterEncoding n p ∈ univ ∧ lineParameterEncoding n p 0 ∈ C) ↔ p.1 ∈ C ∧ p.2 ∈ univ
      simp only [lineParameterEncoding_first, mem_univ, true_and, and_true])
  let E := P₁.trans e
  have hFdef : S.Definable F := S.definableCoordinateFiber hX (scalarToRn1 c)
  have hSource : DefinableSetOf S.Definable (C ×ˢ F) := S.definable_prod hCdef hFdef
  have hTarget := S.definable_lineParameterRestriction hX hCdef
  have hCompare (Y : Set (Rn (1 + n))) (hY : Y ∈ X :: sets) (p : ℝ × Rn n) (hp : p ∈ D) :
      E.forward p ∈ Y ↔ Fin.append (scalarToRn1 c) p.2 ∈ Y := by
    have he := hMatch Y hY _ (P₁.maps_forward hp)
    change E.forward p ∈ Y ↔ withLineParameter c (lineParameterEncoding n p) ∈ Y at he
    simpa only [withLineParameter_encoding] using he
  let E' : DefinableHomeomorph S (C ×ˢ F) (lineParameterRestriction X C) :=
    E.restrict (fun _ hp => ⟨hp.1, mem_univ _⟩) (fun _ hx => ⟨mem_univ _, hx.2⟩)
      hSource hTarget (fun p hp => by
        have he := hCompare X List.mem_cons_self p hp
        exact ⟨fun h => ⟨hp.1, he.mp h.1⟩,
          fun h => ⟨he.mpr h.2, (E.maps_forward hp).2⟩⟩)
  refine ⟨c, hc, E', ?_, ?_⟩
  · intro p hp
    have h := hHeight _ (P₁.maps_forward (show p ∈ D from ⟨hp.1, mem_univ _⟩))
    change E'.forward p 0 = lineParameterEncoding n p 0 at h
    simpa only [lineParameterEncoding_first] using h
  · intro Y hY p hp
    exact hCompare Y (List.mem_cons_of_mem _ hY) p ⟨hp.1, mem_univ _⟩

end LeanOMIN
