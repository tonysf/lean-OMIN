import LeanOMIN.Chapter5.SimplexJoins

open Set Geometry

namespace LeanOMIN

/-- The point at a prescribed height on the line through two points. -/
noncomputable def pointAtHeight {n : ℕ} (L : Rn n →ₗ[ℝ] ℝ) (t : ℝ) (x y : Rn n) : Rn n :=
  conePoint x ((t - L x) / (L y - L x)) y

theorem linearMap_conePoint {n : ℕ} (L : Rn n →ₗ[ℝ] ℝ) (x y : Rn n) (r : ℝ) :
    L (conePoint x r y) = L x + r * (L y - L x) := by
  simp [conePoint]

theorem linearMap_pointAtHeight {n : ℕ} (L : Rn n →ₗ[ℝ] ℝ) (t : ℝ) {x y : Rn n}
    (hxy : L x < L y) : L (pointAtHeight L t x y) = t := by
  rw [pointAtHeight, linearMap_conePoint, div_mul_cancel₀ _ (sub_pos.mpr hxy).ne']
  abel

private theorem heightParam_mem_Ioo {a b t : ℝ} (ha : a < t) (hb : t < b) :
    (t - a) / (b - a) ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (sub_pos.mpr ha) (sub_pos.mpr (ha.trans hb)),
    (div_lt_one (sub_pos.mpr (ha.trans hb))).mpr (sub_lt_sub_right hb _)⟩

namespace SimplexFace

variable {n : ℕ} {K : SimplicialComplex ℝ (Rn n)}

noncomputable def lowVertices (s : SimplexFace K) (L : Rn n →ₗ[ℝ] ℝ) (a : ℝ) : Finset (Rn n) :=
  s.val.filter (fun x => L x ≤ a)

noncomputable def highVertices (s : SimplexFace K) (L : Rn n →ₗ[ℝ] ℝ) (a : ℝ) : Finset (Rn n) :=
  s.val.filter (fun x => ¬L x ≤ a)

def lowHull (s : SimplexFace K) (L : Rn n →ₗ[ℝ] ℝ) (a : ℝ) : Set (Rn n) :=
  convexHull ℝ (s.lowVertices L a : Set (Rn n))

def highHull (s : SimplexFace K) (L : Rn n →ₗ[ℝ] ℝ) (a : ℝ) : Set (Rn n) :=
  convexHull ℝ (s.highVertices L a : Set (Rn n))

private theorem vertex_of_mem (s : SimplexFace K) {x : Rn n} (hx : x ∈ s.val) : x ∈ K.vertices :=
  K.down_closed s.property (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty _)

private theorem lowVertices_union_highVertices (s : SimplexFace K) (L : Rn n →ₗ[ℝ] ℝ) (a : ℝ) :
    s.lowVertices L a ∪ s.highVertices L a = s.val := by
  classical
  ext x
  by_cases hx : L x ≤ a <;> simp [lowVertices, highVertices, hx, lt_of_not_ge]

private theorem lowVertices_disjoint_highVertices (s : SimplexFace K) (L : Rn n →ₗ[ℝ] ℝ) (a : ℝ) :
    Disjoint (s.lowVertices L a) (s.highVertices L a) :=
  Finset.disjoint_filter_filter_not _ _ _

theorem lowHull_mono {s t : SimplexFace K} (h : s.val ⊆ t.val) (L : Rn n →ₗ[ℝ] ℝ) (a : ℝ) :
    s.lowHull L a ⊆ t.lowHull L a :=
  convexHull_mono (Finset.filter_subset_filter _ h)

theorem highHull_mono {s t : SimplexFace K} (h : s.val ⊆ t.val) (L : Rn n →ₗ[ℝ] ℝ) (a : ℝ) :
    s.highHull L a ⊆ t.highHull L a :=
  convexHull_mono (Finset.filter_subset_filter _ h)

theorem lowHull_subset_hull (s : SimplexFace K) (L : Rn n →ₗ[ℝ] ℝ) (a : ℝ) :
    s.lowHull L a ⊆ s.hull :=
  convexHull_mono (Finset.filter_subset _ _)

theorem highHull_subset_hull (s : SimplexFace K) (L : Rn n →ₗ[ℝ] ℝ) (a : ℝ) :
    s.highHull L a ⊆ s.hull :=
  convexHull_mono (Finset.filter_subset _ _)

theorem lowHull_height_le (s : SimplexFace K) (L : Rn n →ₗ[ℝ] ℝ) {a : ℝ} {x : Rn n}
    (hx : x ∈ s.lowHull L a) : L x ≤ a := by
  change x ∈ L ⁻¹' Iic a
  apply convexHull_min _ ((convex_Iic a).linear_preimage L) hx
  intro v hv
  exact (Finset.mem_filter.mp hv).2

theorem highHull_le_height (s : SimplexFace K) (L : Rn n →ₗ[ℝ] ℝ) {a b : ℝ}
    (hGap : ∀ v ∈ K.vertices, L v ≤ a ∨ b ≤ L v) {x : Rn n} (hx : x ∈ s.highHull L a) :
    b ≤ L x := by
  apply convexHull_min _ ((convex_Ici b).linear_preimage L) hx
  intro v hv
  obtain ⟨hvs, hvhigh⟩ := Finset.mem_filter.mp hv
  exact (hGap v (s.vertex_of_mem hvs)).resolve_left hvhigh

theorem pointAtHeight_mem_hull_closed (s : SimplexFace K) (L : Rn n →ₗ[ℝ] ℝ) {a b : ℝ}
    (hab : a < b) (hGap : ∀ v ∈ K.vertices, L v ≤ a ∨ b ≤ L v) {t : ℝ} (ht : t ∈ Icc a b)
    {x y : Rn n} (hx : x ∈ s.lowHull L a) (hy : y ∈ s.highHull L a) :
    pointAtHeight L t x y ∈ s.hull := by
  have hl := s.lowHull_height_le L hx
  have hu := s.highHull_le_height L hGap hy
  have hPos : 0 < L y - L x := sub_pos.mpr (hl.trans_lt (hab.trans_le hu))
  have hLower := div_nonneg (sub_nonneg.mpr (hl.trans ht.1)) hPos.le
  have hUpper := (div_le_one hPos).mpr (sub_le_sub_right (ht.2.trans hu) _)
  rw [pointAtHeight, conePoint_eq_combo]
  exact (convex_convexHull ℝ _) (s.lowHull_subset_hull L a hx) (s.highHull_subset_hull L a hy)
    (sub_nonneg.mpr hUpper) hLower (sub_add_cancel _ _)

theorem pointAtHeight_mem_hull (s : SimplexFace K) (L : Rn n →ₗ[ℝ] ℝ) {a b : ℝ}
    (hGap : ∀ v ∈ K.vertices, L v ≤ a ∨ b ≤ L v) {t : ℝ} (ht : t ∈ Ioo a b)
    {x y : Rn n} (hx : x ∈ s.lowHull L a) (hy : y ∈ s.highHull L a) :
    pointAtHeight L t x y ∈ s.hull :=
  s.pointAtHeight_mem_hull_closed L (ht.1.trans ht.2) hGap ⟨ht.1.le, ht.2.le⟩ hx hy

/-- A point at a height strictly between the two vertex classes has a segment
representation between their convex hulls. -/
theorem exists_heightRepresentation (s : SimplexFace K) (L : Rn n →ₗ[ℝ] ℝ) {a b : ℝ}
    (hGap : ∀ v ∈ K.vertices, L v ≤ a ∨ b ≤ L v) {z : Rn n}
    (hz : z ∈ s.hull) (ht : L z ∈ Ioo a b) :
    ∃ x ∈ s.lowHull L a, ∃ y ∈ s.highHull L a, pointAtHeight L (L z) x y = z := by
  classical
  have hl : (s.lowVertices L a).Nonempty := by
    by_contra hn
    have hEmpty : s.lowVertices L a = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have he : s.highVertices L a = s.val := by
      simpa only [hEmpty, Finset.empty_union] using s.lowVertices_union_highVertices L a
    have hz' : z ∈ s.highHull L a := by simpa only [highHull, he] using hz
    exact ht.2.not_ge (s.highHull_le_height L hGap hz')
  have hu : (s.highVertices L a).Nonempty := by
    by_contra hn
    have hEmpty : s.highVertices L a = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have he : s.lowVertices L a = s.val := by
      simpa only [hEmpty, Finset.union_empty] using s.lowVertices_union_highVertices L a
    have hz' : z ∈ s.lowHull L a := by simpa only [lowHull, he] using hz
    exact ht.1.not_ge (s.lowHull_height_le L hz')
  have hz' : z ∈ convexJoin ℝ (s.lowHull L a) (s.highHull L a) := by
    rw [lowHull, highHull, ← convexHull_union (Finset.coe_nonempty.mpr hl) (Finset.coe_nonempty.mpr hu),
      ← Finset.coe_union, s.lowVertices_union_highVertices]
    exact hz
  obtain ⟨x, hx, y, hy, hSeg⟩ := mem_convexJoin.mp hz'
  rw [segment_eq_image_lineMap] at hSeg
  obtain ⟨r, _, he⟩ := hSeg
  have he' : conePoint x r y = z := by simpa only [conePoint_eq_combo, AffineMap.lineMap_apply_module] using he
  have hWidth : 0 < L y - L x := sub_pos.mpr
    ((s.lowHull_height_le L hx).trans_lt (ht.1.trans (ht.2.trans_le (s.highHull_le_height L hGap hy))))
  have hR : (L z - L x) / (L y - L x) = r := by
    rw [← he', linearMap_conePoint, add_sub_cancel_left, mul_div_cancel_right₀ _ hWidth.ne']
  exact ⟨x, hx, y, hy, by rw [pointAtHeight, hR, he']⟩

/-- For a fixed face the two normalized endpoint points are determined by the
point in the height gap. -/
theorem heightRepresentation_unique (s : SimplexFace K) (L : Rn n →ₗ[ℝ] ℝ) {a b : ℝ}
    (hGap : ∀ v ∈ K.vertices, L v ≤ a ∨ b ≤ L v) {t : ℝ} (ht : t ∈ Ioo a b)
    {x x' y y' : Rn n} (hx : x ∈ s.lowHull L a) (hx' : x' ∈ s.lowHull L a)
    (hy : y ∈ s.highHull L a) (hy' : y' ∈ s.highHull L a)
    (he : pointAtHeight L t x y = pointAtHeight L t x' y') : x = x' ∧ y = y' :=
  (simplex_join_coordinates_unique (K.indep s.property) (s.lowVertices_disjoint_highVertices L a)
    (s.lowVertices_union_highVertices L a) hx hx' hy hy'
    (heightParam_mem_Ioo ((s.lowHull_height_le L hx).trans_lt ht.1)
      (ht.2.trans_le (s.highHull_le_height L hGap hy)))
    (heightParam_mem_Ioo ((s.lowHull_height_le L hx').trans_lt ht.1)
      (ht.2.trans_le (s.highHull_le_height L hGap hy'))) he).2

/-- The segment description agrees on common faces. -/
theorem heightRepresentation_unique_across_faces (s s' : SimplexFace K) (L : Rn n →ₗ[ℝ] ℝ) {a b : ℝ}
    (hGap : ∀ v ∈ K.vertices, L v ≤ a ∨ b ≤ L v) {t : ℝ} (ht : t ∈ Ioo a b)
    {x x' y y' : Rn n} (hx : x ∈ s.lowHull L a) (hx' : x' ∈ s'.lowHull L a)
    (hy : y ∈ s.highHull L a) (hy' : y' ∈ s'.highHull L a)
    (he : pointAtHeight L t x y = pointAtHeight L t x' y') : x = x' ∧ y = y' := by
  classical
  let z := pointAtHeight L t x y
  have hz : z ∈ s.hull := s.pointAtHeight_mem_hull L hGap ht hx hy
  have hz' : z ∈ s'.hull := by
    change pointAtHeight L t x y ∈ s'.hull
    rw [he]
    exact s'.pointAtHeight_mem_hull L hGap ht hx' hy'
  have hzt : L z = t := linearMap_pointAtHeight L t
    ((s.lowHull_height_le L hx).trans_lt (ht.1.trans (ht.2.trans_le (s.highHull_le_height L hGap hy))))
  have hCommon : z ∈ convexHull ℝ (↑(s.val ∩ s'.val : Finset (Rn n)) : Set (Rn n)) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull s.property s'.property]
    exact ⟨hz, hz'⟩
  have hNe : (s.val ∩ s'.val).Nonempty :=
    Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨z, hCommon⟩)
  let m : SimplexFace K := ⟨s.val ∩ s'.val, K.down_closed s.property Finset.inter_subset_left hNe⟩
  obtain ⟨u, hu, v, hv, hEq⟩ := m.exists_heightRepresentation L hGap hCommon (hzt ▸ ht)
  have hsRaw : m.val ⊆ s.val := Finset.inter_subset_left
  have hs'Raw : m.val ⊆ s'.val := Finset.inter_subset_right
  have hEq' : pointAtHeight L t u v = z := by simpa only [hzt] using hEq
  have hs := s.heightRepresentation_unique L hGap ht hx (lowHull_mono hsRaw L a hu)
    hy (highHull_mono hsRaw L a hv) hEq'.symm
  have hs' := s'.heightRepresentation_unique L hGap ht (lowHull_mono hs'Raw L a hu) hx'
    (highHull_mono hs'Raw L a hv) hy' (hEq'.trans he)
  exact ⟨hs.1.trans hs'.1, hs.2.trans hs'.2⟩

end SimplexFace

end LeanOMIN
