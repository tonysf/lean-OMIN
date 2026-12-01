import LeanOMIN.Chapter3.ConnectedComponents
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.SimplicialComplex.Basic

open Set Function Geometry

namespace LeanOMIN

/-- A finite simplicial complex with a definable homeomorphism onto a set,
compatible with the specified subsets. By default all vertices are rational.
The map is represented by its continuous bijection on the compact space. -/
structure DefinableTriangulation (S : OMinStructure) {n : ℕ}
    (A : Set (Rn n)) (sets : List (Set (Rn n)))
    (vertexCondition : Rn n → Prop := fun x => ∀ i, ∃ q : ℚ, (q : ℝ) = x i) where
  complex : SimplicialComplex ℝ (Rn n)
  finite_faces : complex.faces.Finite
  rational_vertices : ∀ x ∈ complex.vertices, vertexCondition x
  map : Rn n → Rn n
  map_definable : S.DefinableMap complex.space map
  map_continuous : ContinuousOn map complex.space
  map_bijective : BijOn map complex.space A
  adapted : ∀ B ∈ sets, ∃ faces ⊆ complex.faces,
    B = ⋃ s ∈ faces, map '' intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn n)))

namespace DefinableTriangulation

variable {S : OMinStructure} {n : ℕ} {A : Set (Rn n)} {sets : List (Set (Rn n))}
  {vertexCondition : Rn n → Prop}

theorem vertices_satisfy (T : DefinableTriangulation S A sets vertexCondition) :
    ∀ x ∈ T.complex.vertices, vertexCondition x :=
  T.rational_vertices

theorem isCompact_space (T : DefinableTriangulation S A sets vertexCondition) : IsCompact T.complex.space :=
  T.finite_faces.isCompact_biUnion (fun s _ => s.finite_toSet.isCompact_convexHull ℝ)

/-- The continuous bijection of a triangulation induces a homeomorphism. -/
noncomputable def homeomorph (T : DefinableTriangulation S A sets vertexCondition) :
    T.complex.space ≃ₜ A := by
  let f := T.map_bijective.mapsTo.restrict T.map T.complex.space A
  letI : CompactSpace T.complex.space := isCompact_iff_compactSpace.mp T.isCompact_space
  exact IsHomeomorph.homeomorph f
    (isHomeomorph_iff_continuous_bijective.mpr
      ⟨T.map_continuous.mapsToRestrict T.map_bijective.mapsTo, T.map_bijective.bijective⟩)

end DefinableTriangulation

private noncomputable def zeroSimplex : SimplicialComplex ℝ (Rn 0) := by
  classical
  refine ⟨⟨{{0}}, ?_⟩, ?_, ?_⟩
  · intro s hs
    have hs' : s = {0} := mem_singleton_iff.mp hs
    subst s
    refine ⟨Finset.singleton_nonempty _, fun t ht hne => ?_⟩
    obtain ⟨x, hx⟩ := hne
    have hx0 : x = 0 := Finset.mem_singleton.mp (ht hx)
    subst x
    exact mem_singleton_iff.mpr
      (Finset.Subset.antisymm ht (Finset.singleton_subset_iff.mpr hx))
  · intro s hs
    haveI : Subsingleton ↑s := inferInstance
    exact affineIndependent_of_subsingleton ℝ _
  · intro s t hs ht
    have he : s = t := (mem_singleton_iff.mp hs).trans (mem_singleton_iff.mp ht).symm
    rw [← he, inter_self, inter_self]

private theorem zeroSimplex_space_eq_univ : zeroSimplex.space = univ := by
  apply eq_univ_of_forall
  intro x
  rw [SimplicialComplex.mem_space_iff]
  refine ⟨{0}, rfl, ?_⟩
  have hx : x = 0 := Subsingleton.elim _ _
  rw [Finset.coe_singleton, convexHull_singleton, hx]
  exact mem_singleton _

/-- Coste 4.4 in ambient dimension zero. -/
theorem OMinStructure.exists_definableTriangulation_zero (S : OMinStructure)
    {A : Set (Rn 0)} (sets : List (Set (Rn 0))) (hSub : ∀ B ∈ sets, B ⊆ A) :
    Nonempty (DefinableTriangulation S A sets) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · let K : SimplicialComplex ℝ (Rn 0) := ⊥
    have hK : K.space = ∅ := SimplicialComplex.space_bot
    have hf : S.DefinableMap K.space (id : Rn 0 → Rn 0) := by
      exact S.definableMap_coordinateEmbedding (Function.Embedding.refl (Fin 0))
        (by rw [hK]; exact S.definable_empty)
    refine ⟨⟨K, finite_empty, ?_, id, hf, continuous_id.continuousOn, ?_, ?_⟩⟩
    · intro _ _ i
      exact i.elim0
    · rw [hK]
      exact ⟨mapsTo_empty _ _, injOn_empty _, surjOn_empty _ _⟩
    · intro B hB
      exact ⟨∅, empty_subset _, by simpa using eq_empty_of_subset_empty (hSub B hB)⟩
  · have hA : A = univ := eq_univ_of_forall (fun x => (Subsingleton.elim a x) ▸ ha)
    have hf : S.DefinableMap zeroSimplex.space (id : Rn 0 → Rn 0) :=
      S.definableMap_coordinateEmbedding (Function.Embedding.refl (Fin 0))
        (by rw [zeroSimplex_space_eq_univ]; exact S.definable_univ)
    refine ⟨⟨zeroSimplex, finite_singleton _, ?_, id, hf, continuous_id.continuousOn, ?_, ?_⟩⟩
    · intro _ _ i
      exact i.elim0
    · rw [zeroSimplex_space_eq_univ, hA]
      exact bijOn_id _
    · intro B _
      rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
      · exact ⟨∅, empty_subset _, by simp⟩
      · have hB : B = univ := eq_univ_of_forall (fun x => (Subsingleton.elim b x) ▸ hb)
        refine ⟨zeroSimplex.faces, subset_refl _, ?_⟩
        change B = ⋃ s ∈ ({({0} : Finset (Rn 0))} : Set (Finset (Rn 0))),
          id '' intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn 0)))
        rw [hB]
        simp only [biUnion_singleton, Finset.coe_singleton, convexHull_singleton,
          intrinsicInterior_singleton, image_id]
        exact eq_univ_of_forall (fun x : Rn 0 => mem_singleton_iff.mpr (Subsingleton.elim x 0)) |>.symm

end LeanOMIN
