import LeanOMIN.Chapter4.RadialSimplex
import LeanOMIN.Chapter4.TriangulationGluing

open Set Geometry

namespace LeanOMIN

/-- A nonempty face of a simplicial complex. -/
abbrev SimplexFace {n : ℕ} (K : SimplicialComplex ℝ (Rn n)) := {s // s ∈ K.faces}

namespace SimplexFace

variable {n : ℕ} {K : SimplicialComplex ℝ (Rn n)}

def hull (s : SimplexFace K) : Set (Rn n) := convexHull ℝ (s.val : Set (Rn n))

def interior (s : SimplexFace K) : Set (Rn n) := intrinsicInterior ℝ s.hull

def boundary (s : SimplexFace K) : Set (Rn n) := s.hull \ s.interior

noncomputable def centroid (s : SimplexFace K) : Rn n := s.val.centroid ℝ id

theorem interior_subset_hull (s : SimplexFace K) : s.interior ⊆ s.hull := intrinsicInterior_subset

theorem hull_subset_space (s : SimplexFace K) : s.hull ⊆ K.space :=
  K.convexHull_subset_space s.property

theorem hull_mono {s t : SimplexFace K} (h : s.val ⊆ t.val) : s.hull ⊆ t.hull :=
  convexHull_mono h

theorem centroid_mem_interior (s : SimplexFace K) : s.centroid ∈ s.interior :=
  centroid_mem_intrinsicInterior_simplex (K.nonempty_of_mem_faces s.property) (K.indep s.property)

theorem centroid_notMem_boundary (s : SimplexFace K) : s.centroid ∉ s.boundary :=
  fun h => h.2 s.centroid_mem_interior

theorem centroid_rational (s : SimplexFace K)
    (hRat : ∀ x ∈ K.vertices, ∀ i, ∃ q : ℚ, (q : ℝ) = x i) :
    ∀ i, ∃ q : ℚ, (q : ℝ) = s.centroid i :=
  LeanOMIN.centroid_rational (K.nonempty_of_mem_faces s.property)
    (fun x hx => hRat x (K.down_closed s.property (Finset.singleton_subset_iff.mpr hx)
      (Finset.singleton_nonempty _)))

theorem centroid_rational_coord (s : SimplexFace K) (i : Fin n)
    (hRat : ∀ x ∈ K.vertices, ∃ q : ℚ, (q : ℝ) = x i) :
    ∃ q : ℚ, (q : ℝ) = s.centroid i :=
  LeanOMIN.centroid_rational_coord (K.nonempty_of_mem_faces s.property) i
    (fun x hx => hRat x (K.down_closed s.property (Finset.singleton_subset_iff.mpr hx)
      (Finset.singleton_nonempty _)))

theorem radial (s : SimplexFace K) :
    s.hull = insert s.centroid (coneOver s.centroid s.boundary) ∧
      HasUniqueRays s.centroid s.boundary :=
  exists_coneRepresentation_simplex s.centroid_mem_interior

theorem compact_hull (s : SimplexFace K) : IsCompact s.hull :=
  s.val.finite_toSet.isCompact_convexHull ℝ

theorem definable_hull (s : SimplexFace K) (S : OMinStructure) : S.Definable s.hull :=
  S.definableConvexHull_finset s.val

theorem definable_interior (s : SimplexFace K) (S : OMinStructure) : S.Definable s.interior :=
  S.definableIntrinsicInterior_simplex (K.nonempty_of_mem_faces s.property) (K.indep s.property)

theorem definable_boundary (s : SimplexFace K) (S : OMinStructure) : S.Definable s.boundary :=
  S.definable_inter (s.definable_hull S) (S.definable_compl (s.definable_interior S))

theorem closure_interior (s : SimplexFace K) : closure s.interior = s.hull :=
  closure_intrinsicInterior_simplex (K.nonempty_of_mem_faces s.property) (K.indep s.property)

theorem hull_subset_boundary_of_ssubset {s t : SimplexFace K} (h : t.val ⊂ s.val) :
    t.hull ⊆ s.boundary := by
  intro x hx
  refine ⟨hull_mono h.subset hx, ?_⟩
  exact fun hs => disjoint_left.mp (disjoint_intrinsicInterior_simplex_proper_face
    (K.nonempty_of_mem_faces s.property) (K.indep s.property) h) hs hx

/-- If an open face meets a closed face, the former is a face of the latter. -/
theorem subset_of_mem_interior_of_mem_hull {s t : SimplexFace K} {x : Rn n}
    (hs : x ∈ s.interior) (ht : x ∈ t.hull) : s.val ⊆ t.val := by
  classical
  have hCommon : x ∈ convexHull ℝ (↑(s.val ∩ t.val : Finset (Rn n)) : Set (Rn n)) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull s.property t.property]
    exact ⟨intrinsicInterior_subset hs, ht⟩
  by_contra hn
  have hNe : s.val ∩ t.val ≠ s.val := fun he => hn (he ▸ Finset.inter_subset_right)
  have hDis := disjoint_intrinsicInterior_simplex_proper_face (K.nonempty_of_mem_faces s.property)
    (K.indep s.property) (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hNe⟩)
  exact disjoint_left.mp hDis hs hCommon

theorem existsUnique_of_mem_space (hFinite : K.faces.Finite) {x : Rn n}
    (hx : x ∈ K.space) : ∃! s : SimplexFace K, x ∈ s.interior := by
  obtain ⟨s, ⟨hs, hxs⟩, hUnique⟩ := existsUnique_face_of_mem_space K hFinite hx
  exact ⟨⟨s, hs⟩, hxs, fun t ht => Subtype.ext (hUnique t.val ⟨t.property, ht⟩)⟩

theorem boundary_eq_iUnion_hull (s : SimplexFace K) :
    s.boundary = ⋃ t : {t : SimplexFace K // t.val ⊂ s.val}, t.val.hull := by
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := exists_proper_face_of_not_mem_intrinsicInterior
      (K.nonempty_of_mem_faces s.property) (K.indep s.property) hx.1 hx.2
    have hNe : t.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxt⟩)
    exact mem_iUnion.mpr ⟨⟨⟨t, K.down_closed s.property ht.subset hNe⟩, ht⟩, hxt⟩
  · intro hx
    obtain ⟨t, ht⟩ := mem_iUnion.mp hx
    exact hull_subset_boundary_of_ssubset t.property ht

theorem compact_boundary (s : SimplexFace K) (hFinite : K.faces.Finite) : IsCompact s.boundary := by
  letI : Finite (SimplexFace K) := hFinite
  rw [s.boundary_eq_iUnion_hull]
  exact isCompact_iUnion (fun t => t.val.compact_hull)

end SimplexFace

end LeanOMIN
