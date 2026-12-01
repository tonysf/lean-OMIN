import LeanOMIN.Chapter4.CompactRelation
import LeanOMIN.Chapter4.TriangulationGluing
import LeanOMIN.Chapter3.FiniteDimensionUnion
import LeanOMIN.Chapter5.FamilyHomeomorphism

/-!
# Inversion and gluing of fiberwise continuous families

These operations keep the real parameter as part of the definable graph.
Compactness and continuity are used within each fiber.
-/

open Set Function

namespace LeanOMIN

/-- The real fiber of a typed parameter family. -/
def familySlice {m n : ℕ} (X : Set (Rn m × Rn n)) (t : Rn m) : Set (Rn n) :=
  {u | (t, u) ∈ X}

namespace DefinableFamilyMap

open DefinableGerm

variable {S : OMinStructure} {m n k : ℕ} {X : Set (Rn m × Rn n)} {Y : Set (Rn m × Rn k)}

/-- A definable family of continuous bijections with compact domain fibers
has a definable family of continuous inverses. -/
theorem exists_inverse_of_bijOn_slices (f : DefinableFamilyMap S X Y)
    (hY : DefinableSetOf S.Definable Y) (hCompact : ∀ t, IsCompact (familySlice X t))
    (hCont : ∀ t, ContinuousOn (fun u => f.toFun (t, u)) (familySlice X t))
    (hBij : ∀ t, BijOn (fun u => f.toFun (t, u)) (familySlice X t) (familySlice Y t)) :
    ∃ g : DefinableFamilyMap S Y X,
      (∀ t, ContinuousOn (fun v => g.toFun (t, v)) (familySlice Y t)) ∧
      ∀ t, InvOn (fun v => g.toFun (t, v)) (fun u => f.toFun (t, u)) (familySlice X t) (familySlice Y t) := by
  let R := graphRelation (swapFamilyGraph f.graph)
  have hR : DefinableSetOf S.Definable R := definable_graphRelation (definable_swapFamilyGraph f.definable_graph)
  have hMem (t : Rn m) (v : Rn k) (u : Rn n) :
      ((t, v), u) ∈ R ↔ (t, u) ∈ X ∧ v = f.toFun (t, u) := by
    change (t, Fin.append v u) ∈ swapFamilyGraph f.graph ↔ _
    rw [mem_swapFamilyGraph_append, f.mem_graph_append_iff]
  have hExists (q : Rn m × Rn k) (hq : q ∈ Y) : ∃ u, (q, u) ∈ R := by
    obtain ⟨u, hu, he⟩ := (hBij q.1).surjOn (show q.2 ∈ familySlice Y q.1 from hq)
    exact ⟨u, (hMem q.1 q.2 u).mpr ⟨hu, he.symm⟩⟩
  obtain ⟨g, hg, hRel⟩ := S.definableChoiceOn hY hR hExists
  have hRv (t : Rn m) (v : Rn k) (hv : v ∈ familySlice Y t) :
      g (t, v) ∈ familySlice X t ∧ f.toFun (t, g (t, v)) = v := by
    obtain ⟨h, he⟩ := (hMem t v _).mp (hRel (t, v) hv)
    exact ⟨h, he.symm⟩
  refine ⟨⟨g, hY, hg, fun q hq => (hRv q.1 q.2 hq).1⟩, ?_, ?_⟩
  · intro t
    have h := continuousOn_invFunOn_of_compact_bijOn (hCompact t) (hCont t) (hBij t)
    refine h.congr fun v hv => ?_
    have he := hRv t v hv
    exact (hBij t).injOn he.1 ((hBij t).surjOn.mapsTo_invFunOn hv)
      (he.2.trans ((hBij t).surjOn.rightInvOn_invFunOn hv).symm)
  · intro t
    refine ⟨fun u hu => ?_, fun v hv => (hRv t v hv).2⟩
    have h := hRv t (f.toFun (t, u)) ((hBij t).mapsTo hu)
    exact (hBij t).injOn h.1 hu h.2

end DefinableFamilyMap

/-- Definable maps on finitely many parameterized pieces glue along the
common restrictions. Fiberwise closedness supplies fiberwise continuity. -/
theorem OMinStructure.exists_familyMap_glue_finite_slices (S : OMinStructure)
    {m n k : ℕ} {ι : Type*} [Finite ι] {X : ι → Set (Rn m × Rn n)}
    {f : ι → Rn m × Rn n → Rn k} (hDef : ∀ i, S.DefinableMap (X i) (f i))
    (hClosed : ∀ i t, IsClosed (familySlice (X i) t))
    (hCont : ∀ i t, ContinuousOn (fun u => f i (t, u)) (familySlice (X i) t))
    (hAgree : ∀ i j, EqOn (f i) (f j) (X i ∩ X j)) :
    ∃ g : Rn m × Rn n → Rn k, S.DefinableMap (⋃ i, X i) g ∧
      (∀ t, ContinuousOn (fun u => g (t, u)) (familySlice (⋃ i, X i) t)) ∧
      ∀ i, EqOn g (f i) (X i) := by
  classical
  let g (q : Rn m × Rn n) := if h : ∃ i, q ∈ X i then f h.choose q else 0
  have hOn (i : ι) : EqOn g (f i) (X i) := by
    intro q hq
    have h : ∃ j, q ∈ X j := ⟨i, hq⟩
    simp only [g, dif_pos h]
    exact hAgree _ _ ⟨h.choose_spec, hq⟩
  have hGraph : rawGraph (⋃ i, X i) g = ⋃ i, rawGraph (X i) (f i) := by
    ext ⟨q, v⟩
    change (q ∈ ⋃ i, X i) ∧ v = g q ↔ (q, v) ∈ ⋃ i, rawGraph (X i) (f i)
    simp only [mem_iUnion]
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact ⟨i, hi, hOn i hi⟩
    · rintro ⟨i, hi, he⟩
      exact ⟨⟨i, hi⟩, he.trans (hOn i hi).symm⟩
  refine ⟨g, ?_, ?_, hOn⟩
  · change DefinableSetOf S.Definable (rawGraph (⋃ i, X i) g)
    rw [hGraph]
    change S.Definable ((RnEncoding.equiv (α := (Rn m × Rn n) × Rn k)).symm ⁻¹' (⋃ i, rawGraph (X i) (f i)))
    rw [preimage_iUnion]
    exact S.definable_iUnion_finite hDef
  · intro t
    have hSlice : familySlice (⋃ i, X i) t = ⋃ i, familySlice (X i) t := by
      ext u
      change (t, u) ∈ ⋃ i, X i ↔ _
      simp only [familySlice, mem_iUnion, mem_setOf_eq]
    rw [hSlice]
    exact continuousOn_iUnion_of_finite_closed (fun i => hClosed i t)
      (fun i => (hCont i t).congr (fun _ hu => hOn i hu))

end LeanOMIN
