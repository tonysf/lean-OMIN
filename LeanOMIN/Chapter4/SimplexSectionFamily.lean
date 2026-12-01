import LeanOMIN.Chapter4.SimplexFaces
import LeanOMIN.Chapter4.TriangulationSections

open Set Geometry

namespace LeanOMIN

/-- The ordered frontier sections on the faces of one base triangulation. -/
structure SimplexSectionFamily (S : OMinStructure) {n : ℕ}
    (K : SimplicialComplex ℝ (Rn n)) (F : Set (Rn (n + 1))) where
  size : SimplexFace K → ℕ
  sections : ∀ s : SimplexFace K, ExtendedFrontierSections S F s.val (size s)
  size_pos : ∀ s, 0 < size s

namespace SimplexSectionFamily

variable {S : OMinStructure} {n : ℕ} {K : SimplicialComplex ℝ (Rn n)} {F : Set (Rn (n + 1))}
  (D : SimplexSectionFamily S K F)

abbrev cut (s : SimplexFace K) : Fin (D.size s) → Rn n → ℝ := (D.sections s).cut

theorem cut_continuous (s : SimplexFace K) (i : Fin (D.size s)) :
    ContinuousOn (D.cut s i) s.hull :=
  (D.sections s).cut_continuous i

theorem cut_definable (s : SimplexFace K) (i : Fin (D.size s)) :
    S.DefinableMap s.hull (D.cut s i) :=
  (D.sections s).cut_definable i

theorem cut_strictMono (s : SimplexFace K) {x : Rn n} (hx : x ∈ s.interior) :
    StrictMono (fun i => D.cut s i x) :=
  (D.sections s).cut_strictMono x hx

theorem cut_monotone (s : SimplexFace K) {x : Rn n} (hx : x ∈ s.hull) :
    Monotone (fun i => D.cut s i x) :=
  (D.sections s).cut_monotone_on_closed (K.nonempty_of_mem_faces s.property) (K.indep s.property) hx

/-- The section on the smaller face that equals the given section there. -/
noncomputable def restrictionIndex {s t : SimplexFace K} (h : t.val ⊆ s.val)
    (i : Fin (D.size s)) : Fin (D.size t) :=
  Classical.choose ((D.sections s).exists_eqOn_child h (K.nonempty_of_mem_faces t.property)
    (K.indep t.property) (D.sections t) i)

theorem cut_eqOn_restrictionIndex {s t : SimplexFace K} (h : t.val ⊆ s.val) (i : Fin (D.size s)) :
    EqOn (D.cut s i) (D.cut t (D.restrictionIndex h i)) t.hull :=
  Classical.choose_spec ((D.sections s).exists_eqOn_child h (K.nonempty_of_mem_faces t.property)
    (K.indep t.property) (D.sections t) i)

theorem restrictionIndex_eq_of_eqOn {s t : SimplexFace K} (h : t.val ⊆ s.val)
    {i : Fin (D.size s)} {j : Fin (D.size t)} (hj : EqOn (D.cut s i) (D.cut t j) t.hull) :
    D.restrictionIndex h i = j := by
  let x := t.centroid
  have hx : x ∈ t.interior := t.centroid_mem_interior
  have hHull := t.interior_subset_hull hx
  exact (D.cut_strictMono t hx).injective ((D.cut_eqOn_restrictionIndex h i hHull).symm.trans (hj hHull))

@[simp] theorem restrictionIndex_refl (s : SimplexFace K) (i : Fin (D.size s)) :
    D.restrictionIndex (s := s) (t := s) (Finset.Subset.refl s.val) i = i :=
  D.restrictionIndex_eq_of_eqOn _ (fun _ _ => rfl)

theorem restrictionIndex_comp {s t u : SimplexFace K}
    (hst : t.val ⊆ s.val) (htu : u.val ⊆ t.val) (i : Fin (D.size s)) :
    D.restrictionIndex (htu.trans hst) i = D.restrictionIndex htu (D.restrictionIndex hst i) :=
  D.restrictionIndex_eq_of_eqOn _ (fun _ hx =>
    (D.cut_eqOn_restrictionIndex hst i (SimplexFace.hull_mono htu hx)).trans
      (D.cut_eqOn_restrictionIndex htu (D.restrictionIndex hst i) hx))

theorem restrictionIndex_monotone {s t : SimplexFace K} (h : t.val ⊆ s.val) :
    Monotone (D.restrictionIndex h) := by
  intro i j hij
  let x := t.centroid
  have hx : x ∈ t.interior := t.centroid_mem_interior
  have ht := t.interior_subset_hull hx
  apply (D.cut_strictMono t hx).le_iff_le.mp
  rw [← D.cut_eqOn_restrictionIndex h i ht, ← D.cut_eqOn_restrictionIndex h j ht]
  exact D.cut_monotone s (SimplexFace.hull_mono h ht) hij

end SimplexSectionFamily

/-- Pull all stacks back along the base triangulation simultaneously, retaining
the original stack index of each simplex and the identities on open faces. -/
theorem FrontierStackDecomposition.exists_sections_on_triangulation {S : OMinStructure} {n : ℕ}
    {F : Set (Rn (n + 1))} {sets : List (Set (Rn (n + 1)))}
    {vertexCondition : Rn n → Prop}
    (D : FrontierStackDecomposition S F sets)
    (T : DefinableTriangulation S (prefixProjection n 1 F) D.supportedBaseCarriers vertexCondition)
    (hF : IsCompact F) (hFinite : ∀ x, (coordinateFiber x F).Finite) :
    ∃ b : SimplexFace T.complex → {b // b ∈ D.base.cells},
      (∀ s, MapsTo T.map s.interior (b s).val.carrier) ∧
      ∃ (_hPos : ∀ s, 0 < D.size (b s))
        (E : ∀ s : SimplexFace T.complex,
          ExtendedFrontierSections S (baseFiberPreimage T.complex.space T.map F) s.val (D.size (b s))),
        ∀ s i, EqOn ((E s).cut i) (D.cut (b s) i ∘ T.map) s.interior := by
  classical
  choose b hPos hMap E hEq using fun s : SimplexFace T.complex =>
    D.exists_extendedFrontierSections T hF hFinite s.property
  exact ⟨b, hMap, hPos, E, hEq⟩

end LeanOMIN
