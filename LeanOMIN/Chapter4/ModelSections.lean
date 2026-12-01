import LeanOMIN.Chapter4.RadialScalar
import LeanOMIN.Chapter4.SimplexSectionFamily

open Set Geometry

namespace LeanOMIN

namespace SimplexSectionFamily

variable {S : OMinStructure} {n : ℕ} {K : SimplicialComplex ℝ (Rn n)} {F : Set (Rn (n + 1))}
  (D : SimplexSectionFamily S K F)

private abbrev ProperFace (s : SimplexFace K) := {t : SimplexFace K // t.val ⊂ s.val}

private noncomputable def boundaryHeight (s : SimplexFace K) (i : Fin (D.size s))
    (g : ∀ t : ProperFace s, Fin (D.size t.val) → Rn n → ℝ) (x : Rn n) : ℝ := by
  classical
  exact if h : ∃ t : ProperFace s, x ∈ t.val.hull then
    g h.choose (D.restrictionIndex h.choose.property.subset i) x
  else 0

/-- Coste's model section above a face has integer height at its centroid.
It interpolates radially to the model sections for the proper faces. -/
noncomputable def modelCut (s : SimplexFace K) : Fin (D.size s) → Rn n → ℝ :=
  fun i => radialScalarValue s.centroid s.boundary (i.val : ℝ)
    (D.boundaryHeight s i (fun t => modelCut t.val))
termination_by s.val.card
decreasing_by exact Finset.card_lt_card t.property

private theorem modelCut_eq (s : SimplexFace K) (i : Fin (D.size s)) :
    D.modelCut s i = radialScalarValue s.centroid s.boundary (i.val : ℝ)
      (D.boundaryHeight s i (fun t => D.modelCut t.val)) := by
  rw [modelCut]

@[simp] theorem modelCut_centroid (s : SimplexFace K) (i : Fin (D.size s)) :
    D.modelCut s i s.centroid = (i.val : ℝ) := by
  rw [D.modelCut_eq, radialScalarValue_at_vertex s.centroid_notMem_boundary]

theorem modelCut_along_ray (s : SimplexFace K) (i : Fin (D.size s))
    {x : Rn n} (hx : x ∈ s.boundary) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    D.modelCut s i (conePoint s.centroid r x) =
      conePoint (D.modelCut s i s.centroid) r (D.modelCut s i x) := by
  have he := radialScalarValue_at_conePoint s.centroid_notMem_boundary s.radial.2
    (v := (i.val : ℝ)) (g := D.boundaryHeight s i (fun t => D.modelCut t.val)) hr hx
  have hb := radialScalarValue_eqOn_base s.centroid_notMem_boundary s.radial.2 (i.val : ℝ)
    (D.boundaryHeight s i (fun t => D.modelCut t.val)) hx
  rw [D.modelCut_centroid, D.modelCut_eq]
  rw [he, hb]

private theorem boundaryHeight_eqOn {s : SimplexFace K} {i : Fin (D.size s)}
    {g : ∀ t : ProperFace s, Fin (D.size t.val) → Rn n → ℝ}
    (hAgree : ∀ t u, EqOn (g t (D.restrictionIndex t.property.subset i))
      (g u (D.restrictionIndex u.property.subset i)) (t.val.hull ∩ u.val.hull))
    (t : ProperFace s) :
    EqOn (D.boundaryHeight s i g) (g t (D.restrictionIndex t.property.subset i)) t.val.hull := by
  classical
  intro x hx
  have h : ∃ t : ProperFace s, x ∈ t.val.hull := ⟨t, hx⟩
  rw [boundaryHeight, dif_pos h]
  exact hAgree h.choose t ⟨h.choose_spec, hx⟩

private structure ModelCutProperties (s : SimplexFace K) where
  continuous : ∀ i, ContinuousOn (D.modelCut s i) s.hull
  definable : ∀ i, S.DefinableMap s.hull (D.modelCut s i)
  restrict : ∀ (t : SimplexFace K) (hst : t.val ⊆ s.val) (i : Fin (D.size s)),
    EqOn (D.modelCut s i) (D.modelCut t (D.restrictionIndex hst i)) t.hull

private theorem modelCut_properties (hFinite : K.faces.Finite) (s : SimplexFace K) :
    D.ModelCutProperties s := by
  classical
  letI : Finite (SimplexFace K) := hFinite
  induction s using (measure (fun s : SimplexFace K => s.val.card)).wf.induction with
  | h s ih =>
    have hLow (t : ProperFace s) : D.ModelCutProperties t.val :=
      ih t.val (Finset.card_lt_card t.property)
    have hAgree (i : Fin (D.size s)) (t u : ProperFace s) :
        EqOn (D.modelCut t.val (D.restrictionIndex t.property.subset i))
          (D.modelCut u.val (D.restrictionIndex u.property.subset i)) (t.val.hull ∩ u.val.hull) := by
      intro x hx
      obtain ⟨v, hvi, _⟩ := SimplexFace.existsUnique_of_mem_space hFinite (t.val.hull_subset_space hx.1)
      have hvt : v.val ⊆ t.val := SimplexFace.subset_of_mem_interior_of_mem_hull hvi hx.1
      have hvu : v.val ⊆ u.val := SimplexFace.subset_of_mem_interior_of_mem_hull hvi hx.2
      have hv := v.interior_subset_hull hvi
      have h₁ := (hLow t).restrict v hvt (D.restrictionIndex t.property.subset i) hv
      have h₂ := (hLow u).restrict v hvu (D.restrictionIndex u.property.subset i) hv
      rw [← D.restrictionIndex_comp] at h₁ h₂
      exact h₁.trans h₂.symm
    have hOn (i : Fin (D.size s)) (t : ProperFace s) :
        EqOn (D.boundaryHeight s i (fun t => D.modelCut t.val))
          (D.modelCut t.val (D.restrictionIndex t.property.subset i)) t.val.hull :=
      D.boundaryHeight_eqOn (hAgree i) t
    have hBoundary (i : Fin (D.size s)) :
        S.DefinableMap s.boundary (D.boundaryHeight s i (fun t => D.modelCut t.val)) ∧
          ContinuousOn (D.boundaryHeight s i (fun t => D.modelCut t.val)) s.boundary := by
      rw [s.boundary_eq_iUnion_hull]
      obtain ⟨g, hg, hgCont, hEq⟩ := S.exists_definableMap_glue_finite_closed
        (D := fun t : ProperFace s => t.val.hull)
        (fun t => t.val.compact_hull.isClosed)
        (fun t => (hLow t).definable (D.restrictionIndex t.property.subset i))
        (fun t => (hLow t).continuous (D.restrictionIndex t.property.subset i)) (hAgree i)
      have he : EqOn (D.boundaryHeight s i (fun t => D.modelCut t.val)) g
          (⋃ t : ProperFace s, t.val.hull) := by
        intro x hx
        obtain ⟨t, ht⟩ := mem_iUnion.mp hx
        exact (hOn i t ht).trans (hEq t ht).symm
      refine ⟨?_, hgCont.congr he⟩
      have hGraph : rawGraph (⋃ t : ProperFace s, t.val.hull)
          (D.boundaryHeight s i (fun t => D.modelCut t.val)) =
          rawGraph (⋃ t : ProperFace s, t.val.hull) g := by
        ext p
        change (p.1 ∈ ⋃ t : ProperFace s, t.val.hull) ∧
          p.2 = D.boundaryHeight s i (fun t => D.modelCut t.val) p.1 ↔
          (p.1 ∈ ⋃ t : ProperFace s, t.val.hull) ∧ p.2 = g p.1
        exact and_congr_right (fun hp => by rw [he hp])
      change DefinableSetOf S.Definable (rawGraph _ _)
      rw [hGraph]
      exact hg
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [D.modelCut_eq, s.radial.1]
      exact continuousOn_radialScalarValue (s.compact_boundary hFinite)
        s.centroid_notMem_boundary s.radial.2 (hBoundary i).2
    · intro i
      rw [D.modelCut_eq, s.radial.1]
      exact S.definableMap_radialScalarValue (s.definable_boundary S)
        s.centroid_notMem_boundary s.radial.2 (hBoundary i).1
    · intro t hst i
      by_cases he : t = s
      · subst t
        rw [D.restrictionIndex_refl]
        exact fun _ _ => rfl
      have hss : t.val ⊂ s.val :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hst, fun h => he (Subtype.ext h)⟩
      intro x hx
      rw [D.modelCut_eq]
      exact (radialScalarValue_eqOn_base s.centroid_notMem_boundary s.radial.2 _
        _ (SimplexFace.hull_subset_boundary_of_ssubset hss hx)).trans (hOn i ⟨t, hss⟩ hx)

theorem modelCut_continuous (hFinite : K.faces.Finite) (s : SimplexFace K) (i : Fin (D.size s)) :
    ContinuousOn (D.modelCut s i) s.hull :=
  (D.modelCut_properties hFinite s).continuous i

theorem modelCut_definable (hFinite : K.faces.Finite) (s : SimplexFace K) (i : Fin (D.size s)) :
    S.DefinableMap s.hull (D.modelCut s i) :=
  (D.modelCut_properties hFinite s).definable i

theorem modelCut_eqOn_restrictionIndex (hFinite : K.faces.Finite) {s t : SimplexFace K}
    (hst : t.val ⊆ s.val) (i : Fin (D.size s)) :
    EqOn (D.modelCut s i) (D.modelCut t (D.restrictionIndex hst i)) t.hull :=
  (D.modelCut_properties hFinite s).restrict t hst i

theorem modelCut_monotone (hFinite : K.faces.Finite) (s : SimplexFace K) :
    ∀ x ∈ s.hull, Monotone (fun i => D.modelCut s i x) := by
  induction s using (measure (fun s : SimplexFace K => s.val.card)).wf.induction with
  | h s ih =>
    intro x hx i j hij
    rw [s.radial.1] at hx
    rcases mem_insert_iff.mp hx with he | ⟨⟨r, y⟩, ⟨hr, hy⟩, he⟩
    · subst x
      simp only [D.modelCut_centroid]
      exact_mod_cast hij
    change conePoint s.centroid r y = x at he
    have hrI : r ∈ Icc (0 : ℝ) 1 := hr
    have hyB : y ∈ s.boundary := hy
    rw [s.boundary_eq_iUnion_hull] at hyB
    obtain ⟨t, ht⟩ := mem_iUnion.mp hyB
    have hAdapt (k : Fin (D.size s)) :=
      D.modelCut_eqOn_restrictionIndex hFinite t.property.subset k ht
    have hLower := ih t.val (Finset.card_lt_card t.property) y ht
      (D.restrictionIndex_monotone t.property.subset hij)
    change D.modelCut t.val (D.restrictionIndex t.property.subset i) y ≤
      D.modelCut t.val (D.restrictionIndex t.property.subset j) y at hLower
    rw [← hAdapt i, ← hAdapt j] at hLower
    change D.modelCut s i x ≤ D.modelCut s j x
    have hy' : y ∈ s.boundary := hy
    rw [← he, D.modelCut_along_ray s i hy' hrI, D.modelCut_along_ray s j hy' hrI,
      D.modelCut_centroid, D.modelCut_centroid, conePoint_eq_combo, conePoint_eq_combo]
    have hRank : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hij
    exact add_le_add (mul_le_mul_of_nonneg_left hRank (sub_nonneg.mpr hrI.2))
      (mul_le_mul_of_nonneg_left hLower hrI.1)

theorem modelCut_strictMono (hFinite : K.faces.Finite) (s : SimplexFace K) {x : Rn n}
    (hx : x ∈ s.interior) : StrictMono (fun i => D.modelCut s i x) := by
  intro i j hij
  have hRank : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
  have hxHull := s.interior_subset_hull hx
  rw [s.radial.1] at hxHull
  rcases mem_insert_iff.mp hxHull with he | ⟨⟨r, y⟩, ⟨hr, hy⟩, he⟩
  · subst x
    simpa only [D.modelCut_centroid] using hRank
  change conePoint s.centroid r y = x at he
  have hrI : r ∈ Icc (0 : ℝ) 1 := hr
  have hyB : y ∈ s.boundary := hy
  have hLt : r < 1 := hrI.2.lt_of_ne (fun h => by
    have he' : y = x := by rw [h, conePoint_one] at he; exact he
    exact hyB.2 (he'.symm ▸ hx))
  have hLower := D.modelCut_monotone hFinite s y hyB.1 hij.le
  change D.modelCut s i x < D.modelCut s j x
  rw [← he, D.modelCut_along_ray s i hyB hrI, D.modelCut_along_ray s j hyB hrI,
    D.modelCut_centroid, D.modelCut_centroid, conePoint_eq_combo, conePoint_eq_combo]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hRank (sub_pos.mpr hLt))
    (mul_le_mul_of_nonneg_left hLower hrI.1)

/-- In the model precisely the same sections coincide over each boundary face. -/
theorem modelCut_eq_iff_cut_eq (hFinite : K.faces.Finite) (s : SimplexFace K) {x : Rn n}
    (hx : x ∈ s.hull) (i j : Fin (D.size s)) :
    D.modelCut s i x = D.modelCut s j x ↔ D.cut s i x = D.cut s j x := by
  obtain ⟨t, ht, _⟩ := SimplexFace.existsUnique_of_mem_space hFinite (s.hull_subset_space hx)
  have hst := SimplexFace.subset_of_mem_interior_of_mem_hull ht hx
  have hHull := t.interior_subset_hull ht
  rw [D.modelCut_eqOn_restrictionIndex hFinite hst i hHull,
    D.modelCut_eqOn_restrictionIndex hFinite hst j hHull,
    D.cut_eqOn_restrictionIndex hst i hHull, D.cut_eqOn_restrictionIndex hst j hHull]
  exact ((D.modelCut_strictMono hFinite t ht).injective.eq_iff).trans
    ((D.cut_strictMono t ht).injective.eq_iff).symm

end SimplexSectionFamily

end LeanOMIN
