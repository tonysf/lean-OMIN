import LeanOMIN.Chapter4.SimplexSectionFamily
import LeanOMIN.Chapter5.FamilySectionExtension
import LeanOMIN.Chapter5.ProjectedFamilyPolyhedra

/-!
# Families of sections over closed simplices

Once the projection has a fixed compatible polyhedron, ordered frontier
sections extend definably over every closed simplex. The family of cuts
restricts to the Chapter 4 section data on each real parameter fiber.
-/

open Set Filter Function Geometry

namespace LeanOMIN

/-- Ordered frontier cuts over the faces of a fixed projected complex. -/
structure FamilySimplexSections (S : OMinStructure) {m n : ℕ} (C : Set (Rn m))
    (K : SimplicialComplex ℝ (Rn n)) (F : Set (Rn m × Rn (n + 1))) where
  size : SimplexFace K → ℕ
  cut : ∀ s : SimplexFace K, Fin (size s) → Rn m × Rn n → ℝ
  size_pos : ∀ s, 0 < size s
  cut_definable : ∀ s i, S.DefinableMap (C ×ˢ s.hull) (cut s i)
  cut_continuous : ∀ t ∈ C, ∀ s i, ContinuousOn (fun x => cut s i (t, x)) s.hull
  cut_strictMono : ∀ t ∈ C, ∀ s x, x ∈ s.interior → StrictMono (fun i => cut s i (t, x))
  graph_in_frontier : ∀ t ∈ C, ∀ s i x, x ∈ s.hull →
    (t, Fin.append x (scalarToRn1 (cut s i (t, x)))) ∈ F
  frontier_mem : ∀ t ∈ C, ∀ s x, x ∈ s.interior → ∀ r,
    (t, Fin.append x (scalarToRn1 r)) ∈ F ↔ ∃ i, r = cut s i (t, x)

namespace FamilySimplexSections

variable {S : OMinStructure} {m n : ℕ} {C : Set (Rn m)}
  {K : SimplicialComplex ℝ (Rn n)} {F : Set (Rn m × Rn (n + 1))}

/-- The cuts restrict to ordinary extended frontier sections in every fiber. -/
def fiber (D : FamilySimplexSections S C K F) {t : Rn m} (ht : t ∈ C) :
    SimplexSectionFamily S K {z | (t, z) ∈ F} where
  size := D.size
  size_pos := D.size_pos
  sections s := {
    cut := fun i x => D.cut s i (t, x)
    cut_definable := fun i => by
      have hs := s.definable_hull S
      have hp := S.definableMap_prodMk (S.definable_const s.hull t hs)
        (S.definableMap_coordinateEmbedding (Embedding.refl _) hs)
      exact S.definable_comp hp (D.cut_definable s i) (fun _ hx => ⟨ht, hx⟩)
    cut_continuous := D.cut_continuous t ht s
    cut_strictMono := D.cut_strictMono t ht s
    graph_in_frontier := D.graph_in_frontier t ht s
    frontier_mem := D.frontier_mem t ht s }

end FamilySimplexSections

/-- Pull a family in the final fiber coordinate back along a parameterwise
map of the projected coordinates. -/
def familyBaseFiberPreimage {m n : ℕ} (C : Set (Rn m)) (P : Set (Rn n))
    (φ : Rn m × Rn n → Rn n) (F : Set (Rn (m + (n + 1)))) : Set (Rn m × Rn (n + 1)) :=
  {q | q.1 ∈ C ∧ q.2 ∈ baseFiberPreimage P (fun x => φ (q.1, x)) (coordinateFiber q.1 F)}

/-- Pull the ordered frontier stacks back along a fixed projected complex
and extend their sections fiberwise to the closed faces. -/
theorem FrontierStackDecomposition.exists_familySections_on_projectedPolyhedron
    {S : OMinStructure} [DefinableRealField S] {m n : ℕ}
    {F : Set (Rn (m + (n + 1)))} {sets : List (Set (Rn ((m + n) + 1)))}
    (D : FrontierStackDecomposition S (m := m + n) F sets)
    {C : Set (Rn m)} (hC : S.Definable C) {K : SimplicialComplex ℝ (Rn n)}
    (hKCompact : IsCompact K.space)
    {φ : Rn m × Rn n → Rn n} (hφ : S.DefinableMap (C ×ˢ K.space) φ)
    (hCont : ∀ t ∈ C, ContinuousOn (fun x => φ (t, x)) K.space)
    (hCompact : ∀ t ∈ C, IsCompact (coordinateFiber t F))
    (hFinite : ∀ t u, (coordinateFiber u (coordinateFiber t F)).Finite)
    (b : SimplexFace K → {b // b ∈ D.base.cells}) (hPos : ∀ s, 0 < D.size (b s))
    (hMap : ∀ s t, t ∈ C → MapsTo (fun x => Fin.append t (φ (t, x))) s.interior (b s).val.carrier) :
    ∃ (E : FamilySimplexSections S C K (familyBaseFiberPreimage C K.space φ F))
      (hSize : E.size = fun s => D.size (b s)), ∀ s i,
        EqOn (E.cut s (Fin.cast (congrFun hSize s).symm i))
          (fun q => D.cut (b s) i (Fin.append q.1 (φ q))) (C ×ˢ s.interior) := by
  let P := familyBaseFiberPreimage C K.space φ F
  have hSlice (t : Rn m) (ht : t ∈ C) :
      {z | (t, z) ∈ P} = baseFiberPreimage K.space (fun x => φ (t, x)) (coordinateFiber t F) := by
    ext z
    simp only [P, familyBaseFiberPreimage, mem_setOf_eq, ht, true_and]
  have hSliceCompact (t : Rn m) (ht : t ∈ C) : IsCompact {z | (t, z) ∈ P} := by
    rw [hSlice t ht]
    exact isCompact_baseFiberPreimage hKCompact (hCompact t ht) (hCont t ht)
  have hSliceFinite (t : Rn m) (ht : t ∈ C) (x : Rn n) :
      (coordinateFiber x {z | (t, z) ∈ P}).Finite := by
    rw [hSlice t ht]
    exact finite_coordinateFiber_baseFiberPreimage (hFinite t) x
  have hRel (t : Rn m) (ht : t ∈ C) (x : Rn n) (r : ℝ) :
      (t, Fin.append x (scalarToRn1 r)) ∈ P ↔
        x ∈ K.space ∧ Fin.append (Fin.append t (φ (t, x))) (scalarToRn1 r) ∈ F := by
    have he : (t, Fin.append x (scalarToRn1 r)) ∈ P ↔
        Fin.append x (scalarToRn1 r) ∈ {z | (t, z) ∈ P} := Iff.rfl
    rw [he, hSlice t ht, fin_append_mem_baseFiberPreimage]
    change (x ∈ K.space ∧ Fin.append t (Fin.append (φ (t, x)) (scalarToRn1 r)) ∈ F) ↔ _
    have he' : Fin.append (Fin.append t (φ (t, x))) (scalarToRn1 r) =
        Fin.append t (Fin.append (φ (t, x)) (scalarToRn1 r)) := by
      simpa using Fin.append_assoc t (φ (t, x)) (scalarToRn1 r)
    rw [he']
  have hExtend (s : SimplexFace K) (i : Fin (D.size (b s))) :
      ∃ g : Rn m × Rn n → ℝ, S.DefinableMap (C ×ˢ s.hull) g ∧
        (∀ t ∈ C, ContinuousOn (fun x => g (t, x)) s.hull) ∧
        EqOn g (fun q => D.cut (b s) i (Fin.append q.1 (φ q))) (C ×ˢ s.interior) ∧
        ∀ t ∈ C, ∀ x ∈ s.hull, (t, Fin.append x (scalarToRn1 (g (t, x)))) ∈ P := by
    let f (q : Rn m × Rn n) := D.cut (b s) i (Fin.append q.1 (φ q))
    have hConv := convex_intrinsicInterior_simplex (K.nonempty_of_mem_faces s.property) (K.indep s.property)
    have hClosure : closure s.interior = s.hull :=
      closure_intrinsicInterior_simplex (K.nonempty_of_mem_faces s.property) (K.indep s.property)
    have hISpace := s.interior_subset_hull.trans s.hull_subset_space
    let A := C ×ˢ s.interior
    have hADef : DefinableSetOf S.Definable A := S.definable_prod hC (s.definable_interior S)
    have hSub : A ⊆ C ×ˢ K.space := fun q hq => ⟨hq.1, hISpace hq.2⟩
    have hφ' := S.definable_restrict hSub hADef hφ
    have hFirst := S.definable_restrict (B := A) (subset_univ A) hADef (S.definableMap_prod_fst (Rn m) (Rn n))
    have hAppend := DefinableGerm.definableMap_append_encoded
      (S.definableMap_prod_fst (Rn m) (Rn n)) (S.definableMap_prod_snd (Rn m) (Rn n))
    have hComposed := S.definable_comp (S.definableMap_prodMk hFirst hφ') hAppend (mapsTo_univ _ _)
    have hf : S.DefinableMap A f :=
      S.definable_comp hComposed (D.cut_definable (b s) i)
        (fun q hq => hMap s q.1 hq.1 hq.2)
    have hfCont (t : Rn m) (ht : t ∈ C) : ContinuousOn (fun x => f (t, x)) s.interior := by
      apply (D.cut_continuous (b s) i).comp _ (hMap s t ht)
      exact (Fin.appendHomeomorph (X := ℝ) m n).continuous.comp_continuousOn
        (continuous_const.continuousOn.prodMk ((hCont t ht).mono hISpace))
    have hGraph (t : Rn m) (ht : t ∈ C) (x : Rn n) (hx : x ∈ s.interior) :
        (t, Fin.append x (scalarToRn1 (f (t, x)))) ∈ P :=
      (hRel t ht x _).mpr ⟨hISpace hx, (D.frontier_mem (b s) _ (hMap s t ht hx) _).mpr ⟨i, rfl⟩⟩
    rw [← hClosure]
    exact S.exists_familySectionExtension_of_finiteFibers_of_convex hC (s.definable_interior S)
      hConv hSliceCompact hSliceFinite hf hfCont hGraph
  choose g hG hGCont hEq hGraph using hExtend
  let E : FamilySimplexSections S C K P := {
    size := fun s => D.size (b s)
    cut := g
    size_pos := hPos
    cut_definable := hG
    cut_continuous := fun t ht s i => hGCont s i t ht
    cut_strictMono := fun t ht s x hx i j hij => by
      change g s i (t, x) < g s j (t, x)
      rw [hEq s i (show (t, x) ∈ C ×ˢ s.interior from ⟨ht, hx⟩), hEq s j (show (t, x) ∈ C ×ˢ s.interior from ⟨ht, hx⟩)]
      exact D.cut_strictMono (b s) _ (hMap s t ht hx) hij
    graph_in_frontier := fun t ht s i x hx => hGraph s i t ht x hx
    frontier_mem := fun t ht s x hx r => by
      rw [hRel t ht x r, and_iff_right (s.hull_subset_space (s.interior_subset_hull hx)), D.frontier_mem (b s) _ (hMap s t ht hx)]
      exact exists_congr fun i => by rw [hEq s i (show (t, x) ∈ C ×ˢ s.interior from ⟨ht, hx⟩)] }
  exact ⟨E, rfl, hEq⟩

end LeanOMIN
