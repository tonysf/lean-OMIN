import LeanOMIN.Chapter3.DefinablePaths
import LeanOMIN.Chapter4.Triangulation
import LeanOMIN.Ominimal.LinearAlgebra

open Set Function Geometry

namespace LeanOMIN

noncomputable section

private abbrev SimplexSpan {n : ℕ} (s : Finset (Rn n)) :=
  affineSpan ℝ (s : Set (Rn n))

private structure SimplexChart {n : ℕ} (s : Finset (Rn n)) where
  basis : AffineBasis ↥s ℝ (SimplexSpan s).direction
  embedding : (SimplexSpan s).direction →ᵃ[ℝ] Rn n
  embedding_injective : Injective embedding
  embedding_continuous : Continuous embedding
  vertex : ∀ i, embedding (basis i) = i.val
  interior_eq : intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn n))) =
    embedding '' interior (convexHull ℝ (range basis))

private theorem exists_simplexChart {n : ℕ} {s : Finset (Rn n)} (hs : s.Nonempty)
    (hi : AffineIndependent ℝ ((↑) : s → Rn n)) : Nonempty (SimplexChart s) := by
  classical
  obtain ⟨a, ha⟩ := hs
  haveI : Nonempty ↥(s : Set (Rn n)) := ⟨⟨a, ha⟩⟩
  let P := SimplexSpan s
  let a' : P := ⟨a, subset_affineSpan ℝ (s : Set (Rn n)) ha⟩
  let e : P ≃ᵃⁱ[ℝ] P.direction := AffineIsometryEquiv.constVSub ℝ a'
  let c : P.direction →ᵃ[ℝ] Rn n := P.subtype.comp e.symm.toAffineEquiv.toAffineMap
  have hc : Injective c := Subtype.val_injective.comp e.symm.injective
  have hCont : Continuous c := continuous_subtype_val.comp e.symm.continuous
  let v (i : s) : P := ⟨i.val, subset_affineSpan ℝ (s : Set (Rn n)) i.property⟩
  let w := e ∘ v
  have hw (i : s) : c (w i) = i.val := by
    change (e.symm (e (v i))).val = i.val
    rw [e.symm_apply_apply]
  have hwInd : AffineIndependent ℝ w := by
    have h : c ∘ w = ((↑) : s → Rn n) := funext hw
    exact (c.affineIndependent_iff hc).mp (h.symm ▸ hi)
  have hvRange : range v = (Subtype.val : P → Rn n) ⁻¹' (s : Set (Rn n)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact i.property
    · intro hx
      exact ⟨⟨x.val, hx⟩, Subtype.ext rfl⟩
  have hvSpan : affineSpan ℝ (range v) = ⊤ := by
    rw [hvRange]
    exact affineSpan_coe_preimage_eq_top _
  have hwSpan : affineSpan ℝ (range w) = ⊤ := by
    change affineSpan ℝ (range (e ∘ v)) = ⊤
    rw [range_comp]
    change affineSpan ℝ (e.toAffineEquiv.toAffineMap '' range v) = ⊤
    exact e.toAffineEquiv.toAffineMap.span_eq_top_of_surjective e.surjective hvSpan
  let B : AffineBasis s ℝ P.direction := ⟨w, hwInd, hwSpan⟩
  have hVertices : c '' range B = (s : Set (Rn n)) := by
    rw [← range_comp, show c ∘ B = ((↑) : s → Rn n) from funext hw]
    exact Subtype.range_val
  have hHull : c '' convexHull ℝ (range B) = convexHull ℝ (s : Set (Rn n)) := by
    rw [AffineMap.image_convexHull, hVertices]
  refine ⟨⟨B, c, hc, hCont, hw, ?_⟩⟩
  rw [intrinsicInterior, affineSpan_convexHull]
  have hPre : c ⁻¹' convexHull ℝ (s : Set (Rn n)) = convexHull ℝ (range B) := by
    rw [← hHull, preimage_image_eq _ hc]
  rw [← hPre]
  let T : Set P := (Subtype.val : P → Rn n) ⁻¹' convexHull ℝ (s : Set (Rn n))
  change Subtype.val '' interior T =
    (fun z => (e.symm.toHomeomorph z).val) '' interior (e.symm.toHomeomorph ⁻¹' T)
  rw [← e.symm.toHomeomorph.preimage_interior,
    ← Set.image_image Subtype.val e.symm.toHomeomorph, e.symm.toHomeomorph.image_preimage]

namespace SimplexChart

variable {n : ℕ} {s : Finset (Rn n)} (C : SimplexChart s)

private theorem image_hull (T : Set ↥s) :
    C.embedding '' convexHull ℝ (C.basis '' T) = convexHull ℝ (Subtype.val '' T) := by
  rw [AffineMap.image_convexHull, image_image]
  change convexHull ℝ ((C.embedding ∘ C.basis) '' T) = _
  rw [show C.embedding ∘ C.basis = (Subtype.val : s → Rn n) from funext C.vertex]

private theorem image_hull_all :
    C.embedding '' convexHull ℝ (range C.basis) = convexHull ℝ (s : Set (Rn n)) := by
  have hRange : range (Subtype.val : ↥s → Rn n) = (s : Set (Rn n)) := by
    ext x
    constructor
    · rintro ⟨a, hax⟩
      rw [← hax]
      exact a.property
    · intro hx
      exact ⟨(⟨x, hx⟩ : ↥s), rfl⟩
  simpa only [image_univ, hRange] using C.image_hull (univ : Set ↥s)

private theorem preimage_hull (T : Set ↥s) :
    C.embedding ⁻¹' convexHull ℝ (Subtype.val '' T) = convexHull ℝ (C.basis '' T) := by
  rw [← C.image_hull, preimage_image_eq _ C.embedding_injective]

end SimplexChart

/-- The centroid of an affine-independent finite simplex is in its intrinsic interior. -/
theorem centroid_mem_intrinsicInterior_simplex {n : ℕ} {s : Finset (Rn n)} (hs : s.Nonempty)
    (hi : AffineIndependent ℝ ((↑) : s → Rn n)) :
    s.centroid ℝ id ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn n))) := by
  obtain ⟨C⟩ := exists_simplexChart hs hi
  letI : Nonempty ↥s := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  rw [C.interior_eq]
  refine ⟨Finset.univ.centroid ℝ C.basis, C.basis.centroid_mem_interior_convexHull, ?_⟩
  have hMap := Finset.map_affineCombination (s := Finset.univ) (⇑C.basis)
    (Finset.univ.centroidWeights ℝ)
    (Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ_nonempty) C.embedding
  have he : (C.embedding ∘ C.basis) = ((↑) : s → Rn n) := funext C.vertex
  simpa only [← Finset.centroid_def, he, Finset.centroid_univ] using hMap

/-- A coordinate of the centroid is rational if that coordinate is rational
at every point of the finite nonempty set. -/
theorem centroid_rational_coord {n : ℕ} {s : Finset (Rn n)} (hs : s.Nonempty) (i : Fin n)
    (hRat : ∀ x ∈ s, ∃ q : ℚ, (q : ℝ) = x i) :
    ∃ q : ℚ, (q : ℝ) = (s.centroid ℝ id) i := by
  classical
  let q (x : Rn n) := if hx : x ∈ s then (hRat x hx).choose else 0
  let v : ℚ := (s.card : ℚ)⁻¹ * ∑ x ∈ s, q x
  have hq : ∀ x ∈ s, (q x : ℝ) = x i := by
    intro x hx
    simpa only [q, dif_pos hx] using (hRat x hx).choose_spec
  refine ⟨v, ?_⟩
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs)]
  simp only [v, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_sum, Finset.sum_apply,
    Finset.centroidWeights_apply, Pi.smul_apply, smul_eq_mul, id_eq, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl hq

/-- The centroid of a finite nonempty set of rational vectors is rational. -/
theorem centroid_rational {n : ℕ} {s : Finset (Rn n)} (hs : s.Nonempty)
    (hRat : ∀ x ∈ s, ∀ i, ∃ q : ℚ, (q : ℝ) = x i) :
    ∀ i, ∃ q : ℚ, (q : ℝ) = (s.centroid ℝ id) i :=
  fun i => centroid_rational_coord hs i (fun x hx => hRat x hx i)

/-- The intrinsic interior of an affine-independent finite simplex is convex. -/
theorem convex_intrinsicInterior_simplex {n : ℕ} {s : Finset (Rn n)} (hs : s.Nonempty)
    (hi : AffineIndependent ℝ ((↑) : s → Rn n)) :
    Convex ℝ (intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn n)))) := by
  obtain ⟨C⟩ := exists_simplexChart hs hi
  rw [C.interior_eq]
  exact ((convex_convexHull ℝ _).interior).affine_image C.embedding

/-- The intrinsic interior is dense in the simplex and closes to the whole simplex. -/
theorem closure_intrinsicInterior_simplex {n : ℕ} {s : Finset (Rn n)} (hs : s.Nonempty)
    (hi : AffineIndependent ℝ ((↑) : s → Rn n)) :
    closure (intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn n)))) = convexHull ℝ (s : Set (Rn n)) := by
  obtain ⟨C⟩ := exists_simplexChart hs hi
  have hC : IsClosed (convexHull ℝ (s : Set (Rn n))) := s.finite_toSet.isClosed_convexHull ℝ
  apply subset_antisymm (closure_minimal intrinsicInterior_subset hC)
  have hDense : closure (interior (convexHull ℝ (range C.basis))) =
      convexHull ℝ (range C.basis) := by
    have hNe : (interior (convexHull ℝ (range C.basis))).Nonempty :=
      ⟨_, C.basis.centroid_mem_interior_convexHull⟩
    rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hNe,
      ((finite_range C.basis).isClosed_convexHull ℝ).closure_eq]
  rw [C.interior_eq, ← C.image_hull_all]
  exact (congrArg (fun T => C.embedding '' T) hDense.symm).subset.trans
    (image_closure_subset_closure_image C.embedding_continuous)

private theorem subtype_image_vertex_subset {n : ℕ} {s t : Finset (Rn n)} (h : t ⊆ s) :
    (Subtype.val : ↥s → Rn n) '' {i | i.val ∈ t} = (t : Set (Rn n)) := by
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hx
    exact ⟨⟨x, h hx⟩, hx, rfl⟩

/-- The intrinsic interior of a simplex does not meet the convex hull of a
proper subset of its vertices. -/
theorem disjoint_intrinsicInterior_simplex_proper_face {n : ℕ} {s t : Finset (Rn n)}
    (hs : s.Nonempty) (hi : AffineIndependent ℝ ((↑) : s → Rn n)) (ht : t ⊂ s) :
    Disjoint (intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn n))))
      (convexHull ℝ (t : Set (Rn n))) := by
  classical
  obtain ⟨C⟩ := exists_simplexChart hs hi
  have h : ¬ s ⊆ t := (Finset.ssubset_iff_subset_ne.mp ht).2 ∘ fun h => Finset.Subset.antisymm ht.subset h
  obtain ⟨a, ha, hat⟩ := Finset.not_subset.mp h
  let i : s := ⟨a, ha⟩
  let T : Set ↥s := {j | j.val ∈ t}
  rw [C.interior_eq]
  apply disjoint_left.mpr
  rintro _ ⟨y, hy, rfl⟩ hFace
  rw [C.basis.interior_convexHull] at hy
  have hPre := C.preimage_hull T
  rw [subtype_image_vertex_subset ht.subset] at hPre
  have hyFace : y ∈ convexHull ℝ (C.basis '' T) := hPre ▸ hFace
  have hCoord : EqOn (C.basis.coord i) (AffineMap.const ℝ _ (0 : ℝ)) (C.basis '' T) := by
    rintro _ ⟨j, hj, rfl⟩
    apply C.basis.coord_apply_ne
    intro he
    have he' : a = j.val := congrArg Subtype.val he
    exact hat (he'.symm ▸ hj)
  have he := (AffineMap.eqOn_affineSpan hCoord) (convexHull_subset_affineSpan _ hyFace)
  exact (ne_of_gt (hy i)) he

/-- A point of a simplex outside its intrinsic interior lies in a proper face. -/
theorem exists_proper_face_of_not_mem_intrinsicInterior {n : ℕ} {s : Finset (Rn n)}
    (hs : s.Nonempty) (hi : AffineIndependent ℝ ((↑) : s → Rn n)) {x : Rn n}
    (hx : x ∈ convexHull ℝ (s : Set (Rn n)))
    (hxNot : x ∉ intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn n)))) :
    ∃ t : Finset (Rn n), t ⊂ s ∧ x ∈ convexHull ℝ (t : Set (Rn n)) := by
  classical
  obtain ⟨C⟩ := exists_simplexChart hs hi
  rw [← C.image_hull_all] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [C.basis.convexHull_eq_nonneg_coord] at hy
  have hPos : ¬ ∀ i, 0 < C.basis.coord i y := by
    intro h
    apply hxNot
    rw [C.interior_eq, C.basis.interior_convexHull]
    exact ⟨y, h, rfl⟩
  obtain ⟨i, hiNot⟩ := not_forall.mp hPos
  let t := s.erase i.val
  let T := Finset.univ.erase i
  have hZero : C.basis.coord i y = 0 := le_antisymm (not_lt.mp hiNot) (hy i)
  have hWeight : ∑ j ∈ T, C.basis.coord j y = 1 := by
    have h := Finset.sum_erase_add (s := Finset.univ) (f := fun j => C.basis.coord j y) (Finset.mem_univ i)
    simpa only [T, hZero, add_zero, C.basis.sum_coord_apply_eq_one] using h
  have hPoints : ∑ j ∈ T, C.basis.coord j y • C.basis j = y := by
    have h := Finset.sum_erase_add (s := Finset.univ)
      (f := fun j => C.basis.coord j y • C.basis j) (Finset.mem_univ i)
    simpa only [T, hZero, zero_smul, add_zero, C.basis.linear_combination_coord_eq_self] using h
  have hT : Subtype.val '' (T : Set ↥s) = (t : Set (Rn n)) := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      exact Finset.mem_erase.mpr ⟨fun h => hji (Subtype.ext h), j.property⟩
    · intro hx
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
      let j : s := ⟨x, hmem⟩
      exact ⟨j, Finset.mem_erase.mpr ⟨fun h => hne (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
  refine ⟨t, Finset.erase_ssubset i.property, ?_⟩
  rw [← hT, ← C.image_hull]
  refine ⟨y, ?_, rfl⟩
  have hMem := T.centerMass_mem_convexHull (fun j _ => hy j) (hWeight.symm ▸ zero_lt_one)
    (z := C.basis) (s := C.basis '' (T : Set ↥s)) (fun j hj => ⟨j, hj, rfl⟩)
  simpa only [Finset.centerMass_eq_of_sum_1 _ _ hWeight, hPoints] using hMem

/-- Each point in a finite simplicial complex lies in the intrinsic interior
of exactly one face. -/
theorem existsUnique_face_of_mem_space {n : ℕ} (K : SimplicialComplex ℝ (Rn n))
    (hFinite : K.faces.Finite) {x : Rn n} (hx : x ∈ K.space) :
    ∃! s : Finset (Rn n), s ∈ K.faces ∧
      x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn n))) := by
  classical
  let U := {s ∈ K.faces | x ∈ convexHull ℝ (s : Set (Rn n))}
  have hU : U.Finite := hFinite.subset inter_subset_left
  obtain ⟨s, hs, hMin⟩ := U.exists_min_image Finset.card hU (K.mem_space_iff.mp hx)
  have hsI : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn n))) := by
    by_contra hn
    obtain ⟨t, ht, hxt⟩ := exists_proper_face_of_not_mem_intrinsicInterior
      (K.nonempty_of_mem_faces hs.1) (K.indep hs.1) hs.2 hn
    have htn : t.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxt⟩)
    exact (Finset.card_lt_card ht).not_ge (hMin t ⟨K.down_closed hs.1 ht.subset htn, hxt⟩)
  refine ⟨s, ⟨hs.1, hsI⟩, ?_⟩
  rintro t ⟨ht, htI⟩
  have hCommon : x ∈ convexHull ℝ (↑(s ∩ t : Finset (Rn n)) : Set (Rn n)) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hs.1 ht]
    exact ⟨intrinsicInterior_subset hsI, intrinsicInterior_subset htI⟩
  have hS : s ∩ t = s := by
    by_contra hNe
    have hDis := disjoint_intrinsicInterior_simplex_proper_face (K.nonempty_of_mem_faces hs.1)
      (K.indep hs.1) (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hNe⟩)
    exact disjoint_left.mp hDis hsI hCommon
  have hT : s ∩ t = t := by
    by_contra hNe
    have hDis := disjoint_intrinsicInterior_simplex_proper_face (K.nonempty_of_mem_faces ht)
      (K.indep ht) (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hNe⟩)
    exact disjoint_left.mp hDis htI hCommon
  exact hT.symm.trans hS

private theorem convexHull_range_eq_image_weighted {m n : ℕ} (v : Fin m → Rn n) :
    convexHull ℝ (range v) = (fun w : Rn m => ∑ i, w i • v i) ''
      {w : Rn m | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
  classical
  ext x
  constructor
  · intro hx
    rw [convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨u, w, hw, hSum, rfl⟩ := hx
    let w' := Set.indicator (u : Set (Fin m)) w
    have hNonneg (i) : 0 ≤ w' i := by
      by_cases hi : i ∈ u
      · simpa only [w', Set.indicator_of_mem hi] using hw i hi
      · simp only [w', Set.indicator_of_notMem hi, le_refl]
    have hSum' : ∑ i, w' i = 1 := by
      simpa only [w', Finset.sum_indicator_subset w u.subset_univ] using hSum
    refine ⟨w', ⟨hNonneg, hSum'⟩, ?_⟩
    change (∑ i, w' i • v i) = _
    rw [← Finset.affineCombination_eq_linear_combination _ _ _ hSum']
    exact (Finset.affineCombination_indicator_subset w v u.subset_univ).symm
  · rintro ⟨w, hw, rfl⟩
    exact mem_convexHull_of_exists_fintype w v hw.1 hw.2 (fun i => mem_range_self i) rfl

/-- The convex hull of a finite set of points is definable. -/
theorem OMinStructure.definableConvexHull_finset (S : OMinStructure) {n : ℕ}
    (s : Finset (Rn n)) : S.Definable (convexHull ℝ (s : Set (Rn n))) := by
  classical
  let m := Fintype.card ↥s
  let e := Fintype.equivFin ↥s
  let v (i : Fin m) : Rn n := (e.symm i).val
  have hRange : range v = (s : Set (Rn n)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).property
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp only [v, Equiv.symm_apply_apply]⟩
  let W := {w : Rn m | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hAll : DefinableSetOf S.Definable (univ : Set (Rn m)) := S.definable_univ
  have hNonneg (i : Fin m) : S.Definable {w : Rn m | 0 ≤ w i} := by
    have hZero : S.DefinableMap (univ : Set (Rn m)) (fun _ => (0 : ℝ)) :=
      S.definable_const _ 0 hAll
    have h := S.definable_compl (S.definable_lt_of_definableMaps (S.definableCoordinateEval i) hZero)
    change S.Definable {w : Rn m | ¬ (w ∈ (univ : Set (Rn m)) ∧ w i < 0)} at h
    simpa only [mem_univ, true_and, not_lt] using h
  have hSum : S.DefinableMap (univ : Set (Rn m)) (fun w => ∑ i, w i) :=
    definableMap_finset_sum hAll Finset.univ fun i _ => S.definableCoordinateEval i
  have hOne : S.DefinableMap (univ : Set (Rn m)) (fun _ => (1 : ℝ)) :=
    S.definable_const _ 1 hAll
  have hWeight : S.Definable {w : Rn m | ∑ i, w i = 1} := by
    have h := S.definable_eq_of_definableMaps hSum hOne
    change S.Definable {w : Rn m | w ∈ (univ : Set (Rn m)) ∧ ∑ i, w i = 1} at h
    simpa only [mem_univ, true_and] using h
  have hW : DefinableSetOf S.Definable W := S.definable_inter (S.definable_setOf_forall hNonneg) hWeight
  have hf : S.DefinableMap W (fun w => ∑ i, w i • v i) := by
    apply S.definableMap_of_coordinateRn hW
    intro j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact definableMap_finset_sum hW Finset.univ fun i _ =>
      definableMap_mul
        (S.definable_restrict (subset_univ _) hW (S.definableCoordinateEval i))
        (S.definable_const W (v i j) hW)
  rw [← hRange, convexHull_range_eq_image_weighted]
  exact S.definable_image hf

/-- A simplex has a definable intrinsic interior. -/
theorem OMinStructure.definableIntrinsicInterior_simplex (S : OMinStructure)
    {n : ℕ} {s : Finset (Rn n)} (hs : s.Nonempty)
    (hi : AffineIndependent ℝ ((↑) : s → Rn n)) :
    S.Definable (intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn n)))) := by
  classical
  let U := {x : Rn n | ∀ t : ↥s.powerset, t.val ≠ s →
    x ∉ convexHull ℝ (t.val : Set (Rn n))}
  have hTests (t : ↥s.powerset) :
      S.Definable {x : Rn n | t.val ≠ s → x ∉ convexHull ℝ (t.val : Set (Rn n))} := by
    by_cases h : t.val = s
    · simpa only [h, ne_eq, not_true_eq_false, false_implies, setOf_true] using
        (S.definable_univ (n := n))
    · convert S.definable_compl (S.definableConvexHull_finset t.val) using 1
      ext x
      exact imp_iff_right h
  have hU : S.Definable U := S.definable_setOf_forall hTests
  have hEq : intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn n))) =
      convexHull ℝ (s : Set (Rn n)) ∩ U := by
    ext x
    constructor
    · intro hx
      refine ⟨intrinsicInterior_subset hx, fun t ht hxt => ?_⟩
      have hProper : t.val ⊂ s :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp t.property, ht⟩
      exact disjoint_left.mp (disjoint_intrinsicInterior_simplex_proper_face hs hi hProper) hx hxt
    · rintro ⟨hx, hU⟩
      by_contra hn
      obtain ⟨t, hts, hxt⟩ := exists_proper_face_of_not_mem_intrinsicInterior hs hi hx hn
      exact hU ⟨t, Finset.mem_powerset.mpr hts.subset⟩ hts.ne hxt
  rw [hEq]
  exact S.definable_inter (S.definableConvexHull_finset s) hU

end

end LeanOMIN
