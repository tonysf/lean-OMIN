import LeanOMIN.Chapter4.StackPrisms
import LeanOMIN.Chapter4.VerticalCoordinates

open Set Function Geometry

namespace LeanOMIN

namespace StackPrism

variable {S : OMinStructure} {n : ℕ} {K : SimplicialComplex ℝ (Rn n)} {F : Set (Rn (n + 1))}
  {D : SimplexSectionFamily S K F}

noncomputable def center (i : StackPrism D) : Rn n × ℝ :=
  (i.face.centroid, ((i.lower.val : ℝ) + (i.upper.val : ℝ)) / 2)

theorem center_eq_centroid_rat (i : StackPrism D) :
    ∃ q : ℚ, i.center = (i.face.centroid, (q : ℝ)) := by
  refine ⟨((i.lower.val : ℚ) + (i.upper.val : ℚ)) / 2, ?_⟩
  simp [center]

theorem center_rational (i : StackPrism D)
    (hRat : ∀ x ∈ K.vertices, ∀ j, ∃ q : ℚ, (q : ℝ) = x j) :
    ∀ j, ∃ q : ℚ, (q : ℝ) = appendRealLinearEquiv n i.center j := by
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro j
    rw [center, appendRealLinearEquiv_apply, Fin.append_left]
    exact i.face.centroid_rational hRat j
  · intro j
    refine ⟨((i.lower.val : ℚ) + (i.upper.val : ℚ)) / 2, ?_⟩
    rw [center, appendRealLinearEquiv_apply, Fin.append_right]
    push_cast
    rfl

theorem center_mem_modelOpen (hFinite : K.faces.Finite) (i : StackPrism D) :
    i.center ∈ i.openPart (D.modelHeights hFinite) := by
  let a := (i.lower.val : ℝ)
  let b := (i.upper.val : ℝ)
  have hle : a ≤ b := by
    change (i.lower.val : ℝ) ≤ (i.upper.val : ℝ)
    exact_mod_cast i.lower_le_upper
  have he (h : i.lower ≠ i.upper) : a < b := by
    change (i.lower.val : ℝ) < (i.upper.val : ℝ)
    exact_mod_cast i.lower_le_upper.lt_of_ne h
  change i.face.centroid ∈ i.face.interior ∧
    (a + b) / 2 ∈ Icc (D.modelCut i.face i.lower i.face.centroid) (D.modelCut i.face i.upper i.face.centroid) ∧
    (i.lower ≠ i.upper → (a + b) / 2 ∈ Ioo (D.modelCut i.face i.lower i.face.centroid)
      (D.modelCut i.face i.upper i.face.centroid))
  simp only [D.modelCut_centroid]
  refine ⟨i.face.centroid_mem_interior, ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;> change a ≤ b at hle
  · change a ≤ (a + b) / 2; linarith
  · change (a + b) / 2 ≤ b; linarith
  · have := he h; change a < (a + b) / 2; linarith
  · have := he h; change (a + b) / 2 < b; linarith

theorem modelPrism_radial (hFinite : K.faces.Finite) (i : StackPrism D) :
    let Q := i.closedPart (D.modelHeights hFinite)
    let B := Q \ i.openPart (D.modelHeights hFinite)
    Q = insert i.center (coneOver i.center B) ∧ HasUniqueRays i.center B := by
  let H := D.modelHeights hFinite
  let l := H.height i.face i.lower
  let u := H.height i.face i.upper
  let Q := i.closedPart H
  let O := i.openPart H
  change Q = insert i.center (coneOver i.center (Q \ O)) ∧ HasUniqueRays i.center (Q \ O)
  by_cases h : i.lower = i.upper
  · have hEq : u = l := congrArg (H.height i.face) h.symm
    have hQ : Q = rawGraph i.face.hull l := by
      ext ⟨x, t⟩
      change (x ∈ i.face.hull ∧ t ∈ Icc (l x) (u x)) ↔ x ∈ i.face.hull ∧ t = l x
      simp only [hEq, Icc_self, mem_singleton_iff]
    have hO : O = rawGraph i.face.interior l := by
      ext ⟨x, t⟩
      change (x ∈ i.face.interior ∧ t ∈ Icc (l x) (u x) ∧
        (i.lower ≠ i.upper → t ∈ Ioo (l x) (u x))) ↔ x ∈ i.face.interior ∧ t = l x
      simp [hEq, h]
    have hB : Q \ O = rawGraph i.face.boundary l := by
      rw [hQ, hO]
      ext ⟨x, t⟩
      change ((x ∈ i.face.hull ∧ t = l x) ∧ ¬ (x ∈ i.face.interior ∧ t = l x)) ↔
        (x ∈ i.face.hull ∧ x ∉ i.face.interior) ∧ t = l x
      tauto
    have hc : i.center = (i.face.centroid, l i.face.centroid) := by
      change (i.face.centroid, ((i.lower.val : ℝ) + (i.upper.val : ℝ)) / 2) =
        (i.face.centroid, D.modelCut i.face i.lower i.face.centroid)
      rw [D.modelCut_centroid, ← h]
      congr 1
      ring
    rw [hB, hQ, hc]
    exact exists_coneRepresentation_rawGraph i.face.radial.1 i.face.radial.2
      (fun x hx r hr => D.modelCut_along_ray _ _ hx hr)
  · have hB : Q \ O = verticalBandBoundary i.face.hull i.face.boundary l u := by
      ext ⟨x, t⟩
      change (x ∈ i.face.hull ∧ t ∈ Icc (l x) (u x)) ∧ ¬
        (x ∈ i.face.interior ∧ t ∈ Icc (l x) (u x) ∧
          (i.lower ≠ i.upper → t ∈ Ioo (l x) (u x))) ↔
        (x ∈ i.face.hull ∧ t ∈ Icc (l x) (u x)) ∧
          ((x ∈ i.face.hull ∧ x ∉ i.face.interior) ∨ t = l x ∨ t = u x)
      constructor
      · rintro ⟨hQ, hNot⟩
        refine ⟨hQ, ?_⟩
        by_cases hI : x ∈ i.face.interior
        · by_cases hL : t = l x
          · exact Or.inr (Or.inl hL)
          · by_cases hU : t = u x
            · exact Or.inr (Or.inr hU)
            · exact (hNot ⟨hI, hQ.2, fun _ =>
                ⟨hQ.2.1.lt_of_ne (fun he => hL he.symm), hQ.2.2.lt_of_ne hU⟩⟩).elim
        · exact Or.inl ⟨hQ.1, hI⟩
      · rintro ⟨hQ, hbd⟩
        refine ⟨hQ, fun hO => ?_⟩
        rcases hbd with hb | he | he
        · exact hb.2 hO.1
        · exact (hO.2.2 h).1.ne he.symm
        · exact (hO.2.2 h).2.ne he
    rw [hB]
    have hRank : (i.lower.val : ℝ) < (i.upper.val : ℝ) := by
      exact_mod_cast i.lower_le_upper.lt_of_ne h
    let a := (i.lower.val : ℝ)
    let b := (i.upper.val : ℝ)
    have hLo : l i.face.centroid < (a + b) / 2 := by
      change D.modelCut i.face i.lower i.face.centroid < (a + b) / 2
      rw [D.modelCut_centroid]
      dsimp [a, b]
      linarith
    have hUp : (a + b) / 2 < u i.face.centroid := by
      change (a + b) / 2 < D.modelCut i.face i.upper i.face.centroid
      rw [D.modelCut_centroid]
      dsimp [a, b]
      linarith
    exact exists_coneRepresentation_closedVerticalBand i.face.compact_hull i.face.radial.1
      i.face.centroid_notMem_boundary i.face.radial.2 (H.continuous _ _) (H.continuous _ _)
      (fun x hx r hr => D.modelCut_along_ray _ _ hx hr)
      (fun x hx r hr => D.modelCut_along_ray _ _ hx hr) hLo hUp

/-- The canonical affine-on-fibers comparison of the model prism and the
actual prism preserves its open part and the first coordinate block. -/
theorem exists_modelPrism_chart (hFinite : K.faces.Finite) (i : StackPrism D) :
    let M := D.modelHeights hFinite
    let A := D.actualHeights
    ∃ g : Rn n × ℝ → Rn n × ℝ,
      S.DefinableMap (i.closedPart M) g ∧ ContinuousOn g (i.closedPart M) ∧
      BijOn g (i.closedPart M) (i.closedPart A) ∧ BijOn g (i.openPart M) (i.openPart A) ∧
      EqOn (Prod.fst ∘ g) Prod.fst (i.closedPart M) := by
  let M := D.modelHeights hFinite
  let A := D.actualHeights
  let l := M.height i.face i.lower
  let u := M.height i.face i.upper
  let l' := A.height i.face i.lower
  let u' := A.height i.face i.upper
  obtain ⟨g, hDef, hCont, hBij, hProj, hEnd⟩ := S.exists_definable_equiv_closedVerticalBands
    (i.face.definable_hull S) i.face.compact_hull
    (M.definable i.face i.lower) (M.definable i.face i.upper)
    (A.definable i.face i.lower) (A.definable i.face i.upper)
    (M.continuous i.face i.lower) (M.continuous i.face i.upper)
    (A.continuous i.face i.lower) (A.continuous i.face i.upper)
    (fun x hx => M.monotone _ x hx i.lower_le_upper)
    (fun x hx => A.monotone _ x hx i.lower_le_upper)
    (fun x hx => D.modelCut_eq_iff_cut_eq hFinite i.face hx i.lower i.upper)
  have hOpen (p : Rn n × ℝ) (hp : p ∈ i.closedPart M) :
      g p ∈ i.openPart A ↔ p ∈ i.openPart M := by
    have hg : g p ∈ i.closedPart A := hBij.mapsTo hp
    have hx : (g p).1 = p.1 := hProj p hp
    have hLo : (g p).2 = l' p.1 ↔ p.2 = l p.1 := by
      constructor
      · intro he
        have hLow : (p.1, l p.1) ∈ i.closedPart M :=
          ⟨hp.1, left_mem_Icc.mpr (M.monotone _ _ hp.1 i.lower_le_upper)⟩
        have hEq : g p = g (p.1, l p.1) := by
          rw [(hEnd _ hp.1).1]
          exact Prod.ext hx he
        exact congrArg Prod.snd (hBij.injOn hp hLow hEq)
      · intro he
        have hEq : p = (p.1, l p.1) := Prod.ext rfl he
        exact congrArg Prod.snd ((congrArg g hEq).trans (hEnd _ hp.1).1)
    have hUp : (g p).2 = u' p.1 ↔ p.2 = u p.1 := by
      constructor
      · intro he
        have hHigh : (p.1, u p.1) ∈ i.closedPart M :=
          ⟨hp.1, right_mem_Icc.mpr (M.monotone _ _ hp.1 i.lower_le_upper)⟩
        have hEq : g p = g (p.1, u p.1) := by
          rw [(hEnd _ hp.1).2]
          exact Prod.ext hx he
        exact congrArg Prod.snd (hBij.injOn hp hHigh hEq)
      · intro he
        have hEq : p = (p.1, u p.1) := Prod.ext rfl he
        exact congrArg Prod.snd ((congrArg g hEq).trans (hEnd _ hp.1).2)
    change (g p).1 ∈ i.face.interior ∧ (g p).2 ∈ Icc (l' (g p).1) (u' (g p).1) ∧
        (i.lower ≠ i.upper → (g p).2 ∈ Ioo (l' (g p).1) (u' (g p).1)) ↔
      p.1 ∈ i.face.interior ∧ p.2 ∈ Icc (l p.1) (u p.1) ∧
        (i.lower ≠ i.upper → p.2 ∈ Ioo (l p.1) (u p.1))
    have hgIcc : (g p).2 ∈ Icc (l' p.1) (u' p.1) := by
      rw [← hx]
      exact hg.2
    rw [hx]
    constructor
    · rintro ⟨hBase, _, hStrict⟩
      refine ⟨hBase, hp.2, fun hn => ⟨?_, ?_⟩⟩
      · exact hp.2.1.lt_of_ne (fun he => (hStrict hn).1.ne (hLo.mpr he.symm).symm)
      · exact hp.2.2.lt_of_ne (fun he => (hStrict hn).2.ne (hUp.mpr he))
    · rintro ⟨hBase, _, hStrict⟩
      refine ⟨hBase, hgIcc, fun hn => ⟨?_, ?_⟩⟩
      · exact hgIcc.1.lt_of_ne (fun he => (hStrict hn).1.ne (hLo.mp he.symm).symm)
      · exact hgIcc.2.lt_of_ne (fun he => (hStrict hn).2.ne (hUp.mp he))
  refine ⟨g, hDef, hCont, hBij, ⟨?_, hBij.injOn.mono (i.openPart_subset_closedPart M), ?_⟩, hProj⟩
  · intro p hp
    exact (hOpen p (i.openPart_subset_closedPart M hp)).mpr hp
  · intro p hp
    obtain ⟨q, hq, he⟩ := hBij.surjOn (i.openPart_subset_closedPart A hp)
    exact ⟨q, (hOpen q hq).mp (he.symm ▸ hp), he⟩

end StackPrism

end LeanOMIN
