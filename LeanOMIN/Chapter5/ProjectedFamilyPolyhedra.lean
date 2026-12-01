import LeanOMIN.Chapter5.GenericFrontierStacks
import LeanOMIN.Chapter5.HardtCompactification
import LeanOMIN.Chapter5.TriangulatedTrivializations

/-!
# Fixed projected polyhedra near a type

A lower-dimensional generic triangulation premise gives a single real
projected polyhedron near the parameter type. Every open simplex maps into
one fixed frontier stack for all parameters in the chosen large set.
-/

open Set Filter Function Geometry

namespace LeanOMIN.FrontierStackDecomposition

variable {S : OMinStructure} {m n : ℕ}
  {F : Set (Rn (m + (n + 1)))} {sets : List (Set (Rn ((m + n) + 1)))}

/-- The family given by a frontier stack's base cell, restricted to the
projection of the frontier arrangement. -/
def baseCellFamily (D : FrontierStackDecomposition S (m := m + n) F sets)
    (b : {b // b ∈ D.base.cells}) : Set (Rn m × Rn n) :=
  coordinateFamily (b.val.carrier ∩ prefixProjection (m + n) 1 F)

/-- A triangulation compatible with the projected stack cells carries a
fixed stack label on each open face. -/
theorem exists_stackLabels (D : FrontierStackDecomposition S (m := m + n) F sets)
    {C : Set (Rn m)} {t₀ : Rn m} (ht₀ : t₀ ∈ C)
    {K : SimplicialComplex ℝ (Rn n)} (hK : K.faces.Finite)
    (E : DefinableFamilyTrivialization S (coordinateFamily (prefixProjection (m + n) 1 F))
      D.baseCellFamily C) (hSpace : E.model = K.space)
    (I : {b // b ∈ D.base.cells} → Finset (SimplexFace K))
    (hParts : ∀ b, E.modelParts b = ⋃ s ∈ I b, s.interior) :
    ∃ b : SimplexFace K → {b // b ∈ D.base.cells},
      (∀ s, 0 < D.size (b s)) ∧ ∀ s t, t ∈ C →
        MapsTo (fun x => Fin.append t (E.homeomorph.forward (t, x)).2) s.interior (b s).val.carrier := by
  let B := {b // b ∈ D.base.cells}
  let P := prefixProjection (m + n) 1 F
  have hSpec (s : SimplexFace K) : ∃ b : B, 0 < D.size b ∧ ∀ t, t ∈ C →
      MapsTo (fun x => Fin.append t (E.homeomorph.forward (t, x)).2) s.interior b.val.carrier := by
    let q := (t₀, s.centroid)
    have hq : q ∈ C ×ˢ E.model := ⟨ht₀,
      hSpace.symm ▸ s.hull_subset_space (s.interior_subset_hull s.centroid_mem_interior)⟩
    let y := E.homeomorph.forward q
    have hy := E.homeomorph.maps_forward hq
    have hyP : Fin.append y.1 y.2 ∈ P := hy.2
    obtain ⟨b, hb, hyb⟩ := D.base.cover (Fin.append y.1 y.2)
    let b' : B := ⟨b, hb⟩
    have hPos : 0 < D.size b' := (D.mem_prefixProjection_iff b' hyb).mp hyP
    have hCentroid : s.centroid ∈ E.modelParts b' := (E.compatible b' q hq).mp ⟨hyb, hyP⟩
    rw [hParts b'] at hCentroid
    obtain ⟨r, hrI, hr⟩ := mem_iUnion₂.mp hCentroid
    have hsI : s ∈ I b' := by
      obtain ⟨u, _, hu⟩ := existsUnique_face_of_mem_space K hK
        (s.hull_subset_space (s.interior_subset_hull s.centroid_mem_interior))
      have he := (hu r.val ⟨r.property, hr⟩).trans (hu s.val ⟨s.property, s.centroid_mem_interior⟩).symm
      exact Subtype.ext he ▸ hrI
    refine ⟨b', hPos, fun t ht x hx => ?_⟩
    have hxE : (t, x) ∈ C ×ˢ E.model := ⟨ht, hSpace.symm ▸ s.hull_subset_space (s.interior_subset_hull hx)⟩
    have hxPart : x ∈ E.modelParts b' := by
      rw [hParts b']
      exact mem_iUnion₂.mpr ⟨s, hsI, hx⟩
    have hTarget := (E.compatible b' (t, x) hxE).mpr hxPart
    change Fin.append (E.homeomorph.forward (t, x)).1 (E.homeomorph.forward (t, x)).2 ∈ b.carrier ∩ P at hTarget
    rw [E.preserves_base (t, x) hxE] at hTarget
    exact hTarget.1
  choose b hPos hMap using hSpec
  exact ⟨b, hPos, hMap⟩

variable [DefinableRealField S]

/-- Triangulate the projection using a compatible real local trivialization
provided by the lower-dimensional generic triangulation premise. -/
theorem exists_projectedPolyhedronTrivialization_of_genericTriangulation
    (D : FrontierStackDecomposition S (m := m + n) F sets) (p : DefinableType S m)
    (hF : S.Definable F) (hCompact : ∀ᶠ t in p.toFilter, IsCompact (coordinateFiber t F))
    (hInd : S.HasClosedBoundedGenericTriangulation m n (Option {b // b ∈ D.base.cells})) :
    ∃ C, p.large C ∧ (∀ t ∈ C, IsCompact (coordinateFiber t F)) ∧
      ∃ (K : SimplicialComplex ℝ (Rn n)) (_hK : K.faces.Finite)
        (T : DefinableFamilyTrivialization S (coordinateFamily (prefixProjection (m + n) 1 F))
          D.baseCellFamily C), T.model = K.space ∧
        ∃ b : SimplexFace K → {b // b ∈ D.base.cells},
          (∀ s, 0 < D.size (b s)) ∧ ∀ s t, t ∈ C →
            MapsTo (fun x => Fin.append t (T.homeomorph.forward (t, x)).2) s.interior (b s).val.carrier := by
  classical
  let B := {b // b ∈ D.base.cells}
  have hB : {b | b ∈ D.base.cells}.Finite := by
    have he : {b | b ∈ D.base.cells} = (D.base.cells.toFinset : Set _) := by
      ext b
      exact List.mem_toFinset.symm
    rw [he]
    exact D.base.cells.toFinset.finite_toSet
  letI : Finite B := hB.to_subtype
  let P := prefixProjection (m + n) 1 F
  have hP : S.Definable P := S.definable_projection hF
  have hCellDef (b : B) : DefinableSetOf S.Definable (D.baseCellFamily b) :=
    definable_coordinateFamily (S.definable_inter b.val.definable hP)
  have hCellSub (b : B) : D.baseCellFamily b ⊆ coordinateFamily P := fun _ h => h.2
  obtain ⟨Q, hQ, hTriv⟩ := S.exists_hardt_partition_of_generic_triangulation hInd
    (definable_coordinateFamily hP) hCellDef hCellSub
  obtain ⟨C₀, hC₀Q, hC₀⟩ := p.exists_large_of_finite_cover hQ.finite hQ.cover hQ.definable
  obtain ⟨T₀⟩ := hTriv C₀ hC₀Q
  obtain ⟨U, hU, hUGood⟩ := p.mem_toFilter_iff.mp hCompact
  let C := C₀ ∩ U
  have hC : p.large C := p.large_inter hC₀ hU
  have hCDef := p.large_definable hC
  have hFCompact (t : Rn m) (ht : t ∈ C) : IsCompact (coordinateFiber t F) := hUGood ht.2
  let T := T₀.restrict (definable_coordinateFamily hP) hCDef inter_subset_left
  obtain ⟨t₀, ht₀⟩ := p.large_nonempty hC
  have hPSlice : IsCompact {u | (t₀, u) ∈ coordinateFamily P} := by
    change IsCompact (coordinateFiber t₀ P)
    rw [coordinateFiber_prefixProjection_last]
    exact isCompact_prefixProjection (hFCompact t₀ ht₀)
  obtain ⟨K, I, hK, E, hSpace, hParts⟩ :=
    T.exists_triangulatedModel hCDef (T.isCompact_model_of_isCompact_fiber ht₀ hPSlice)
  obtain ⟨b, hPos, hMap⟩ := D.exists_stackLabels ht₀ hK E hSpace I hParts
  exact ⟨C, hC, hFCompact, K, hK, E, hSpace, b, hPos, hMap⟩

end LeanOMIN.FrontierStackDecomposition
