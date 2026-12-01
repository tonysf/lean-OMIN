import LeanOMIN.Chapter5.FamilyPrismCharts

/-!
# Compatible models of unions of prisms

A closed family covered by open prisms selects a family of cells closed under
taking faces. Their fixed model is compact and retains selected subfamilies.
-/

open Set Function

namespace LeanOMIN.FamilyConicCells

variable {S : OMinStructure} {m n k : ℕ} {B : Set (Rn m)}
  {L : Rn n →ₗ[ℝ] Rn k} {ι : Type*} [Finite ι] (D : FamilyConicCells S B L ι)

/-- A closed union of open prisms admits a single compatible compact real
model and a fiberwise continuous definable family of bijections. -/
theorem exists_compatibleFamilyModel_with_model_subset (hB : S.Definable B) {A : Set (Rn m × Rn n)}
    {κ : Type*} {Y : κ → Set (Rn m × Rn n)}
    (hClosed : ∀ t ∈ B, IsClosed (familySlice A t))
    (hClosure : ∀ i t, t ∈ B → closure (familySlice (D.targetOpen i) t) = familySlice (D.target i) t)
    (hSub : ∀ j, Y j ⊆ A)
    (hCoverA : ∀ q ∈ A, ∃ i, q ∈ D.targetOpen i ∧ D.targetOpen i ⊆ A)
    (hCoverY : ∀ j q, q ∈ Y j → ∃ i, q ∈ D.targetOpen i ∧ D.targetOpen i ⊆ Y j) :
    ∃ (M : Set (Rn n)) (G : κ → Set (Rn n)), S.Definable M ∧ IsCompact M ∧
      M ⊆ (⋃ i, D.model i) ∧ (∀ j, S.Definable (G j) ∧ G j ⊆ M) ∧
      ∃ f : DefinableFamilyMap S (B ×ˢ M) A,
        (∀ t ∈ B, ContinuousOn (fun u => f.toFun (t, u)) M) ∧
        (∀ t ∈ B, BijOn (fun u => f.toFun (t, u)) M (familySlice A t)) ∧
        (∀ q ∈ B ×ˢ M, L (f.toFun q) = L q.2) ∧
        ∀ j q, q ∈ B ×ˢ M → ((q.1, f.toFun q) ∈ Y j ↔ q.2 ∈ G j) := by
  let P := {i | D.targetOpen i ⊆ A}
  have hClosedSub (i : P) : D.target i.val ⊆ A := by
    intro q hq
    have ht := D.target_base i.val q hq
    have h : familySlice (D.targetOpen i.val) q.1 ⊆ familySlice A q.1 := fun _ h => i.property h
    have hCl := closure_minimal h (hClosed q.1 ht)
    rw [hClosure i.val q.1 ht] at hCl
    exact hCl hq
  have hFaces {i j : ι} (hi : i ∈ P) (hFace : D.face j i) : j ∈ P := by
    intro q hq
    exact hClosedSub ⟨i, hi⟩ ((D.target_mem_iff_face hq).mpr hFace)
  let E := D.restrict P (fun {_ _} hi h => hFaces hi h)
  obtain ⟨f, hf, hfc, hfb, hProj, hMap⟩ := E.exists_familyChart hB
  let M := ⋃ i, E.model i
  have hM : S.Definable M := S.definable_iUnion_finite E.model_definable
  have hMSub : M ⊆ ⋃ i, D.model i := by
    intro u hu
    obtain ⟨i, hi⟩ := mem_iUnion.mp hu
    exact mem_iUnion.mpr ⟨i.val, hi⟩
  let I (j : κ) := {i : P | E.targetOpen i ⊆ Y j}
  let G (j : κ) := ⋃ i : I j, E.modelOpen i.val
  have hG (j : κ) : S.Definable (G j) ∧ G j ⊆ M := by
    refine ⟨S.definable_iUnion_finite (fun i : I j => E.modelOpen_definable i.val), ?_⟩
    intro u hu
    obtain ⟨i, hi⟩ := mem_iUnion.mp hu
    exact mem_iUnion.mpr ⟨i.val, E.modelOpen_subset i.val hi⟩
  have hUnion (t : Rn m) : (⋃ i, familySlice (E.target i) t) = familySlice A t := by
    ext z
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact hClosedSub i hi
    · intro h
      obtain ⟨i, hi, hSub⟩ := hCoverA (t, z) h
      exact mem_iUnion.mpr ⟨⟨i, hSub⟩, D.targetOpen_subset i hi⟩
  have hBij (t : Rn m) (ht : t ∈ B) : BijOn (fun u => f (t, u)) M (familySlice A t) := hUnion t ▸ hfb t ht
  let T : DefinableFamilyMap S (B ×ˢ M) A := {
    toFun := f
    definable_domain := S.definable_prod hB hM
    definable_toFun := hf
    mapsInto := fun q hq => (hBij q.1 hq.1).mapsTo hq.2 }
  refine ⟨M, G, hM, isCompact_iUnion E.model_compact, hMSub, hG, T, hfc, hBij, hProj, ?_⟩
  intro j q hq
  change (q.1, f q) ∈ Y j ↔ q.2 ∈ G j
  constructor
  · intro hY
    obtain ⟨i, hi, hPart⟩ := hCoverY j (q.1, f q) hY
    let i' : P := ⟨i, hPart.trans (hSub j)⟩
    have hTarget : f q ∈ familySlice (E.targetOpen i') q.1 := hi
    obtain ⟨u, hu, he⟩ := (hMap i' q.1 hq.1).surjOn hTarget
    have huM : u ∈ M := mem_iUnion.mpr ⟨i', E.modelOpen_subset i' hu⟩
    have heq : u = q.2 := (hBij q.1 hq.1).injOn huM hq.2 he
    exact mem_iUnion.mpr ⟨⟨i', hPart⟩, heq ▸ hu⟩
  · intro hu
    obtain ⟨i, hi⟩ := mem_iUnion.mp hu
    exact i.property ((hMap i.val q.1 hq.1).mapsTo hi)

/-- A closed union of open prisms admits a single compatible compact real
model and a fiberwise continuous definable family of bijections. -/
theorem exists_compatibleFamilyModel (hB : S.Definable B) {A : Set (Rn m × Rn n)}
    {κ : Type*} {Y : κ → Set (Rn m × Rn n)}
    (hClosed : ∀ t ∈ B, IsClosed (familySlice A t))
    (hClosure : ∀ i t, t ∈ B → closure (familySlice (D.targetOpen i) t) = familySlice (D.target i) t)
    (hSub : ∀ j, Y j ⊆ A)
    (hCoverA : ∀ q ∈ A, ∃ i, q ∈ D.targetOpen i ∧ D.targetOpen i ⊆ A)
    (hCoverY : ∀ j q, q ∈ Y j → ∃ i, q ∈ D.targetOpen i ∧ D.targetOpen i ⊆ Y j) :
    ∃ (M : Set (Rn n)) (G : κ → Set (Rn n)), S.Definable M ∧ IsCompact M ∧
      (∀ j, S.Definable (G j) ∧ G j ⊆ M) ∧
      ∃ f : DefinableFamilyMap S (B ×ˢ M) A,
        (∀ t ∈ B, ContinuousOn (fun u => f.toFun (t, u)) M) ∧
        (∀ t ∈ B, BijOn (fun u => f.toFun (t, u)) M (familySlice A t)) ∧
        (∀ q ∈ B ×ˢ M, L (f.toFun q) = L q.2) ∧
        ∀ j q, q ∈ B ×ˢ M → ((q.1, f.toFun q) ∈ Y j ↔ q.2 ∈ G j) := by
  obtain ⟨M, G, hM, hCompact, _, hParts, f, hCont, hBij, hProj, hComp⟩ :=
    D.exists_compatibleFamilyModel_with_model_subset hB hClosed hClosure hSub hCoverA hCoverY
  exact ⟨M, G, hM, hCompact, hParts, f, hCont, hBij, hProj, hComp⟩

end LeanOMIN.FamilyConicCells
