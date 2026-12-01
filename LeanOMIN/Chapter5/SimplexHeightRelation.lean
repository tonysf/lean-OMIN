import LeanOMIN.Chapter5.SimplexHeightCoordinates
import LeanOMIN.Chapter3.FiniteDimensionUnion
import LeanOMIN.Ominimal.ProductMaps

open Set Function Geometry

namespace LeanOMIN

variable {n : ℕ} (K : SimplicialComplex ℝ (Rn n)) (L : Rn n →ₗ[ℝ] ℝ)

/-- The part of a finite complex whose heights lie in a given set. -/
def simplexHeightBand (J : Set ℝ) : Set (Rn n) := {z ∈ K.space | L z ∈ J}

/-- One height slice of a finite complex. -/
def simplexHeightSlice (c : ℝ) : Set (Rn n) := {z ∈ K.space | L z = c}

/-- The matching between a reference level and any other level in a vertex gap. -/
def simplexHeightRelation (a c : ℝ) (J : Set ℝ) : Set ((Rn n × ℝ) × Rn n) :=
  ⋃ s : SimplexFace K,
    (fun p : (Rn n × Rn n) × ℝ =>
      ((pointAtHeight L c p.1.1 p.1.2, p.2), pointAtHeight L p.2 p.1.1 p.1.2)) ''
      ((s.lowHull L a ×ˢ s.highHull L a) ×ˢ J)

variable {K L} {a b c : ℝ} {J : Set ℝ}

theorem mem_simplexHeightRelation_iff {w z : Rn n} {t : ℝ} :
    ((w, t), z) ∈ simplexHeightRelation K L a c J ↔ t ∈ J ∧
      ∃ (s : SimplexFace K) (x : Rn n), x ∈ s.lowHull L a ∧ ∃ y, y ∈ s.highHull L a ∧
        pointAtHeight L c x y = w ∧ pointAtHeight L t x y = z := by
  constructor
  · intro h
    obtain ⟨s, ⟨⟨⟨x, y⟩, r⟩, ⟨⟨hx, hy⟩, hr⟩, he⟩⟩ := mem_iUnion.mp h
    have ht : r = t := congrArg (Prod.snd ∘ Prod.fst) he
    subst r
    exact ⟨hr, s, x, hx, y, hy, congrArg (Prod.fst ∘ Prod.fst) he, congrArg Prod.snd he⟩
  · rintro ⟨ht, s, x, hx, y, hy, rfl, rfl⟩
    exact mem_iUnion.mpr ⟨s, ((x, y), t), ⟨⟨hx, hy⟩, ht⟩, rfl⟩

variable (hc : c ∈ Ioo a b) (hGap : ∀ v ∈ K.vertices, L v ≤ a ∨ b ≤ L v)

include hc hGap in
theorem simplexHeightRelation_data (hJ : J ⊆ Icc a b) {p : (Rn n × ℝ) × Rn n}
    (hp : p ∈ simplexHeightRelation K L a c J) :
    p.1 ∈ simplexHeightSlice K L c ×ˢ J ∧ p.2 ∈ simplexHeightBand K L J ∧ L p.2 = p.1.2 := by
  obtain ⟨⟨w, t⟩, z⟩ := p
  obtain ⟨ht, s, x, hx, y, hy, rfl, rfl⟩ := mem_simplexHeightRelation_iff.mp hp
  have hxy := (s.lowHull_height_le L hx).trans_lt
    ((hc.1.trans hc.2).trans_le (s.highHull_le_height L hGap hy))
  have he := linearMap_pointAtHeight L t hxy
  exact ⟨⟨⟨s.hull_subset_space (s.pointAtHeight_mem_hull L hGap hc hx hy),
    linearMap_pointAtHeight L c hxy⟩, ht⟩,
    ⟨s.hull_subset_space (s.pointAtHeight_mem_hull_closed L (hc.1.trans hc.2) hGap (hJ ht) hx hy),
      he.symm ▸ ht⟩, he⟩

include hc hGap in
theorem simplexHeightRelation_height_eq {p : (Rn n × ℝ) × Rn n} (hJ : J ⊆ Ioo a b)
    (hp : p ∈ simplexHeightRelation K L a c J) : L p.2 = p.1.2 :=
  (simplexHeightRelation_data hc hGap (hJ.trans Ioo_subset_Icc_self) hp).2.2

include hc hGap in
/-- The first projection of the matching stays bijective at the gap endpoints. -/
theorem simplexHeightRelation_bijOn_fst (hJ : J ⊆ Icc a b) :
    BijOn Prod.fst (simplexHeightRelation K L a c J) (simplexHeightSlice K L c ×ˢ J) := by
  refine ⟨fun _ hp => (simplexHeightRelation_data hc hGap hJ hp).1, ?_, ?_⟩
  · rintro ⟨⟨w, t⟩, z⟩ hp ⟨⟨w', t'⟩, z'⟩ hp' he
    have hw : w = w' := congrArg Prod.fst he
    have ht : t = t' := congrArg Prod.snd he
    subst w'
    subst t'
    obtain ⟨_, s, x, hx, y, hy, hw, rfl⟩ := mem_simplexHeightRelation_iff.mp hp
    obtain ⟨_, s', x', hx', y', hy', hw', rfl⟩ := mem_simplexHeightRelation_iff.mp hp'
    obtain ⟨rfl, rfl⟩ := s.heightRepresentation_unique_across_faces s' L hGap hc hx hx' hy hy'
      (hw.trans hw'.symm)
    rfl
  · rintro ⟨w, t⟩ ⟨⟨hw, hwd⟩, ht⟩
    change L w = c at hwd
    obtain ⟨s, hs, hws⟩ := SimplicialComplex.mem_space_iff.mp hw
    let F : SimplexFace K := ⟨s, hs⟩
    obtain ⟨x, hx, y, hy, he⟩ := F.exists_heightRepresentation L hGap hws (hwd.symm ▸ hc)
    have he' : pointAtHeight L c x y = w := by simpa only [hwd] using he
    exact ⟨((w, t), pointAtHeight L t x y),
      mem_simplexHeightRelation_iff.mpr ⟨ht, F, x, hx, y, hy, he', rfl⟩, rfl⟩

include hc hGap in
/-- Both coordinate projections of the matching are bijections inside the gap. -/
theorem simplexHeightRelation_bijective_projections (hJ : J ⊆ Ioo a b) :
    BijOn Prod.fst (simplexHeightRelation K L a c J) (simplexHeightSlice K L c ×ˢ J) ∧
      BijOn Prod.snd (simplexHeightRelation K L a c J) (simplexHeightBand K L J) := by
  have hClosed := hJ.trans Ioo_subset_Icc_self
  refine ⟨simplexHeightRelation_bijOn_fst hc hGap hClosed,
    fun _ hp => (simplexHeightRelation_data hc hGap hClosed hp).2.1, ?_, ?_⟩
  · rintro ⟨⟨w, t⟩, z⟩ hp ⟨⟨w', t'⟩, z'⟩ hp' he
    change z = z' at he
    subst z'
    have ht : L z = t := simplexHeightRelation_height_eq hc hGap hJ hp
    have ht' : L z = t' := simplexHeightRelation_height_eq hc hGap hJ hp'
    have he := ht.symm.trans ht'
    clear ht ht'
    subst t'
    obtain ⟨hJt, s, x, hx, y, hy, rfl, hz⟩ := mem_simplexHeightRelation_iff.mp hp
    obtain ⟨_, s', x', hx', y', hy', rfl, hz'⟩ := mem_simplexHeightRelation_iff.mp hp'
    obtain ⟨rfl, rfl⟩ := s.heightRepresentation_unique_across_faces s' L hGap (hJ hJt) hx hx' hy hy'
      (hz.trans hz'.symm)
    rfl
  · rintro z ⟨hz, hJz⟩
    obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.mp hz
    let F : SimplexFace K := ⟨s, hs⟩
    obtain ⟨x, hx, y, hy, he⟩ := F.exists_heightRepresentation L hGap hzs (hJ hJz)
    exact ⟨((pointAtHeight L c x y, L z), z),
      mem_simplexHeightRelation_iff.mpr ⟨hJz, F, x, hx, y, hy, rfl, he⟩, rfl⟩

include hc hGap in
private theorem simplexHeightRelation_hull_iff {p : (Rn n × ℝ) × Rn n} (hJ : J ⊆ Ioo a b)
    (hp : p ∈ simplexHeightRelation K L a c J) (s : SimplexFace K) :
    p.2 ∈ s.hull ↔ p.1.1 ∈ s.hull := by
  obtain ⟨⟨w, t⟩, z⟩ := p
  obtain ⟨hJt, s', x, hx, y, hy, rfl, rfl⟩ := mem_simplexHeightRelation_iff.mp hp
  have ht := hJ hJt
  have hxy := (s'.lowHull_height_le L hx).trans_lt
    ((hc.1.trans hc.2).trans_le (s'.highHull_le_height L hGap hy))
  have transport (r r' : ℝ) (hr : r ∈ Ioo a b) (hr' : r' ∈ Ioo a b)
      (h : pointAtHeight L r x y ∈ s.hull) : pointAtHeight L r' x y ∈ s.hull := by
    have he := linearMap_pointAtHeight L r hxy
    obtain ⟨x', hx', y', hy', hE⟩ := s.exists_heightRepresentation L hGap h (he.symm ▸ hr)
    rw [he] at hE
    obtain ⟨rfl, rfl⟩ := s.heightRepresentation_unique_across_faces s' L hGap hr hx' hx hy' hy hE
    exact s.pointAtHeight_mem_hull L hGap hr' hx' hy'
  exact ⟨transport t c ht hc, transport c t hc ht⟩

include hc hGap in
/-- Matching levels preserves membership in every open face. -/
theorem simplexHeightRelation_interior_iff (hFinite : K.faces.Finite)
    {p : (Rn n × ℝ) × Rn n} (hJ : J ⊆ Ioo a b)
    (hp : p ∈ simplexHeightRelation K L a c J) (s : SimplexFace K) :
    p.2 ∈ s.interior ↔ p.1.1 ∈ s.interior := by
  have hData := simplexHeightRelation_data hc hGap (hJ.trans Ioo_subset_Icc_self) hp
  obtain ⟨u, hu, hUniqueU⟩ := SimplexFace.existsUnique_of_mem_space hFinite hData.2.1.1
  obtain ⟨v, hv, hUniqueV⟩ := SimplexFace.existsUnique_of_mem_space hFinite hData.1.1.1
  have hEq : u = v := Subtype.ext (Finset.Subset.antisymm
    (SimplexFace.subset_of_mem_interior_of_mem_hull hu
      ((simplexHeightRelation_hull_iff hc hGap hJ hp v).mpr (v.interior_subset_hull hv)))
    (SimplexFace.subset_of_mem_interior_of_mem_hull hv
      ((simplexHeightRelation_hull_iff hc hGap hJ hp u).mp (u.interior_subset_hull hu))))
  have hv' : p.1.1 ∈ u.interior := hEq.symm ▸ hv
  exact ⟨fun hs => (hUniqueU s hs).symm ▸ hv', fun hs =>
    ((hUniqueV s hs).trans hEq.symm).symm ▸ hu⟩

end LeanOMIN
