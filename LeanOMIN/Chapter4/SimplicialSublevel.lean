import LeanOMIN.Chapter4.SimplicialAssembly

open Set Geometry

namespace LeanOMIN

theorem linearMap_conePoint_of_zero {n : ℕ} (L : Rn n →ₗ[ℝ] ℝ)
    {w : Rn n} (hw : L w = 0) (t : ℝ) (x : Rn n) :
    L (conePoint w t x) = t * L x := by
  simp [conePoint, hw]

private theorem finite_vertices {n : ℕ} {K : SimplicialComplex ℝ (Rn n)}
    (hFinite : K.faces.Finite) : K.vertices.Finite := by
  rw [K.vertices_eq]
  exact hFinite.biUnion fun s _ => s.finite_toSet

private theorem exists_small_vertexLevel {n : ℕ} (K : SimplicialComplex ℝ (Rn n))
    (hFinite : K.faces.Finite) (L : Rn n →ₗ[ℝ] ℝ) (w : Rn n)
    (hPos : ∀ x ∈ K.vertices, x ≠ w → 0 < L x) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x ∈ K.vertices, x ≠ w → r < L x := by
  let S := insert (1 : ℝ) (L '' (K.vertices \ {w}))
  have hFin : S.Finite := ((finite_vertices hFinite).subset diff_subset).image L |>.insert 1
  obtain ⟨d, hd, hMin⟩ := S.exists_min_image id hFin ⟨1, mem_insert _ _⟩
  have hdPos : 0 < d := by
    rcases mem_insert_iff.mp hd with he | ⟨x, ⟨hx, hne⟩, rfl⟩
    · rw [he]
      exact zero_lt_one
    · exact hPos x hx hne
  have hdLe : d ≤ 1 := hMin 1 (mem_insert _ _)
  refine ⟨d / 2, half_pos hdPos, (half_lt_self hdPos).trans_le hdLe, ?_⟩
  intro x hx hne
  exact (half_lt_self hdPos).trans_le (hMin (L x) (mem_insert_of_mem _ (mem_image_of_mem _ ⟨hx, hne⟩)))

/-- A sufficiently low sublevel of a nonnegative linear functional with a
unique zero on a finite simplicial complex is a cone on the level set.
The zero is a vertex and every nonvertex point has unique radial coordinates. -/
theorem exists_coneRepresentation_simplicialSublevel {n : ℕ}
    (K : SimplicialComplex ℝ (Rn n)) (hFinite : K.faces.Finite)
    (L : Rn n →ₗ[ℝ] ℝ) {w : Rn n} (hw : w ∈ K.space) (hZero : L w = 0)
    (hNonneg : ∀ z ∈ K.space, 0 ≤ L z) (hUnique : ∀ z ∈ K.space, L z = 0 → z = w) :
    w ∈ K.vertices ∧ ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      let S := {z ∈ K.space | L z = r}
      {z ∈ K.space | L z ≤ r} = insert w (coneOver w S) ∧ HasUniqueRays w S := by
  classical
  have hPos (x : Rn n) (hx : x ∈ K.vertices) (hn : x ≠ w) : 0 < L x := by
    have hxK := K.vertices_subset_space hx
    exact (hNonneg x hxK).lt_of_ne (fun he => hn (hUnique x hxK he.symm))
  obtain ⟨r, hr, hr1, hAbove⟩ := exists_small_vertexLevel K hFinite L w hPos
  let H := {x : Rn n | r < L x}
  have hH : Convex ℝ H := (convex_Ioi r).linear_preimage L
  have hVertex {s : Finset (Rn n)} (hs : s ∈ K.faces) {x : Rn n} (hx : x ∈ s) :
      x ∈ K.vertices :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty _)
  have hFind (z : Rn n) (hz : z ∈ K.space) (hzr : L z ≤ r) :
      ∃ s ∈ K.faces, w ∈ s ∧ z ∈ convexHull ℝ (s : Set (Rn n)) := by
    obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.mp hz
    refine ⟨s, hs, ?_, hzs⟩
    by_contra hW
    have hS : (s : Set (Rn n)) ⊆ H := fun x hx =>
      hAbove x (hVertex hs hx) (fun he => hW (he ▸ hx))
    exact (convexHull_min hS hH hzs).not_ge hzr
  obtain ⟨s, hs, hws, _⟩ := hFind w hw (hZero ▸ hr.le)
  refine ⟨hVertex hs hws, r, hr, hr1, ?_, ?_⟩
  · let Q := {z ∈ K.space | L z ≤ r}
    let S := {z ∈ K.space | L z = r}
    change Q = insert w (coneOver w S)
    apply subset_antisymm ?_ ?_
    · intro z hz
      by_cases hzw : z = w
      · exact mem_insert_iff.mpr (Or.inl hzw)
      obtain ⟨s, hs, hws, hzS⟩ := hFind z hz.1 hz.2
      have hNe : (s.erase w).Nonempty := by
        by_contra hn
        have hE : s.erase w = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
        have hS : s = {w} := by
          rw [← Finset.insert_erase hws, hE]
          rfl
        exact hzw (by simpa [hS] using hzS)
      have hzCone : z ∈ coneOver w (convexHull ℝ (↑(s.erase w) : Set (Rn n))) := by
        rw [coneOver_convexHull w (Finset.coe_nonempty.mpr hNe), ← Finset.coe_insert, Finset.insert_erase hws]
        exact hzS
      obtain ⟨⟨t, x⟩, ⟨ht, hx⟩, he⟩ := hzCone
      change conePoint w t x = z at he
      have hAboveAll : (↑(s.erase w) : Set (Rn n)) ⊆ H := fun y hy =>
        hAbove y (hVertex hs (Finset.mem_erase.mp hy).2) (Finset.mem_erase.mp hy).1
      have hxAbove : r < L x := convexHull_min hAboveAll hH hx
      have hxPos : 0 < L x := hr.trans hxAbove
      let u := r / L x
      have hu0 : 0 < u := div_pos hr hxPos
      have hu1 : u ≤ 1 := (div_le_one hxPos).mpr hxAbove.le
      let y := conePoint w u x
      have hYeq : L y = r := by
        change L (conePoint w (r / L x) x) = r
        rw [linearMap_conePoint_of_zero L hZero, div_mul_cancel₀ _ hxPos.ne']
      have hyHull : y ∈ convexHull ℝ (s : Set (Rn n)) := by
        have hxH : x ∈ convexHull ℝ (s : Set (Rn n)) := convexHull_mono (Finset.erase_subset w s) hx
        have hwH : w ∈ convexHull ℝ (s : Set (Rn n)) := subset_convexHull ℝ _ hws
        change conePoint w u x ∈ convexHull ℝ (s : Set (Rn n))
        rw [conePoint_eq_combo]
        exact (convex_convexHull ℝ _) hwH hxH (sub_nonneg.mpr hu1) hu0.le (sub_add_cancel _ _)
      let v := L z / r
      have hv : v ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (hNonneg _ hz.1) hr.le, (div_le_one hr).mpr hz.2⟩
      have hProduct : v * u = t := by
        dsimp [v, u]
        rw [← he, linearMap_conePoint_of_zero L hZero]
        field_simp [hr.ne', hxPos.ne']
      refine mem_insert_of_mem _ ⟨(v, y), ⟨hv, K.convexHull_subset_space hs hyHull, hYeq⟩, ?_⟩
      change conePoint w v (conePoint w u x) = z
      rw [← conePoint_mul, hProduct, he]
    · intro z hz
      rcases mem_insert_iff.mp hz with he | ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      · exact he.symm ▸ ⟨hw, hZero ▸ hr.le⟩
      obtain ⟨s, hs, hws, hys⟩ := hFind y hy.1 hy.2.le
      have ht' : t ∈ Icc (0 : ℝ) 1 := ht
      refine ⟨K.convexHull_subset_space hs ?_, ?_⟩
      · change conePoint w t y ∈ convexHull ℝ (s : Set (Rn n))
        rw [conePoint_eq_combo]
        exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hws) hys
          (sub_nonneg.mpr ht'.2) ht'.1 (sub_add_cancel _ _)
      · change L (conePoint w t y) ≤ r
        rw [linearMap_conePoint_of_zero L hZero, hy.2]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right ht'.2 hr.le
  · intro s t hs ht x y hx hy he
    have hL : s * r = t * r := by
      have h := congrArg L he
      simpa only [linearMap_conePoint_of_zero L hZero, hx.2, hy.2] using h
    have hEq : s = t := mul_right_cancel₀ hr.ne' hL
    exact ⟨hEq, conePoint_injective_right _ hs.1.ne' (hEq.symm ▸ he)⟩

end LeanOMIN
