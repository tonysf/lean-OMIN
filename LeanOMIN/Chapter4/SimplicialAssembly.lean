import LeanOMIN.Chapter4.SimplicialCone
import LeanOMIN.Chapter4.RadialSimplex

open Set Geometry

namespace LeanOMIN

/-- A ray-unique set cannot contain a nonempty convex set whose affine span
passes through the cone vertex. -/
theorem notMem_affineSpan_of_hasUniqueRays {n : ℕ} {a : Rn n} {B U : Set (Rn n)}
    (hRays : HasUniqueRays a B) (hU : Convex ℝ U) (hNe : U.Nonempty) (hSub : U ⊆ B) :
    a ∉ affineSpan ℝ U := by
  intro ha
  let P := affineSpan ℝ U
  let a' : P := ⟨a, ha⟩
  letI : Nonempty P := ⟨a'⟩
  obtain ⟨x, hx⟩ := hNe.intrinsicInterior hU
  obtain ⟨x', hx', hxx'⟩ := mem_intrinsicInterior.mp hx
  let V : Set P := Subtype.val ⁻¹' U
  let g : ℝ → P := AffineMap.lineMap a' x'
  have hg : Continuous g := by
    change Continuous (fun t : ℝ => t • (x' -ᵥ a') +ᵥ a')
    exact (continuous_id.smul continuous_const).vadd continuous_const
  have hOpen : IsOpen (g ⁻¹' interior V) := isOpen_interior.preimage hg
  have hOne : (1 : ℝ) ∈ g ⁻¹' interior V := by simpa [g, V] using hx'
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpen 1 hOne
  let r : ℝ := 1 - min ε 1 / 2
  have hHalf : 0 < min ε 1 / 2 := half_pos (lt_min hε zero_lt_one)
  have hr : r ∈ Ioo (0 : ℝ) 1 := by
    have hMin : min ε 1 ≤ 1 := min_le_right _ _
    dsimp [r]
    constructor <;> linarith
  have hrBall : r ∈ Metric.ball (1 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, show r - 1 = -(min ε 1 / 2) by dsimp [r]; ring,
      abs_neg, abs_of_nonneg hHalf.le]
    exact (half_lt_self (lt_min hε zero_lt_one)).trans_le (min_le_left _ _)
  let y := (g r).val
  have hy : y ∈ U := by
    have hMem := hBall hrBall
    change g r ∈ interior V at hMem
    exact (interior_subset hMem : g r ∈ V)
  have he : conePoint a r x = y := by
    rw [conePoint_eq_lineMap, ← hxx']
    exact (P.subtype.apply_lineMap a' x' r).symm
  have hOne' : conePoint a r x = conePoint a 1 y := he.trans (conePoint_one _ _).symm
  exact hr.2.ne (hRays ⟨hr.1, hr.2.le⟩ ⟨zero_lt_one, le_rfl⟩
    (hSub (intrinsicInterior_subset hx)) (hSub hy) hOne').1

/-- The subcomplex of faces whose convex hull lies in a specified set. -/
noncomputable def restrictSimplicialComplex {n : ℕ} (K : SimplicialComplex ℝ (Rn n))
    (B : Set (Rn n)) : SimplicialComplex ℝ (Rn n) where
  faces := {s ∈ K.faces | convexHull ℝ (s : Set (Rn n)) ⊆ B}
  indep hs := K.indep hs.1
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
    intro t ht hNe
    exact ⟨K.down_closed hs.1 ht hNe, (convexHull_mono ht).trans hs.2⟩
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1

theorem restrictSimplicialComplex_space_eq {n : ℕ} (K : SimplicialComplex ℝ (Rn n))
    (B : Set (Rn n))
    (hCover : ∀ x ∈ B, ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set (Rn n)) ∧
      convexHull ℝ (s : Set (Rn n)) ⊆ B) :
    (restrictSimplicialComplex K B).space = B := by
  ext x
  rw [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    exact hs.2 hx
  · intro hx
    obtain ⟨s, hs, hx, hSub⟩ := hCover x hx
    exact ⟨s, ⟨hs, hSub⟩, hx⟩

/-- A union of simplicial complexes is simplicial when any two underlying
spaces intersect in a union of faces common to both complexes. -/
theorem exists_simplicialComplex_iUnion {n : ℕ} {ι : Type*}
    (K : ι → SimplicialComplex ℝ (Rn n))
    (hMeet : ∀ i j x, x ∈ (K i).space → x ∈ (K j).space →
      ∃ s ∈ (K i).faces ∩ (K j).faces, x ∈ convexHull ℝ (s : Set (Rn n))) :
    ∃ L : SimplicialComplex ℝ (Rn n),
      L.faces = ⋃ i, (K i).faces ∧ L.space = ⋃ i, (K i).space := by
  classical
  let L : SimplicialComplex ℝ (Rn n) :=
    { faces := ⋃ i, (K i).faces
      indep := by
        intro s hs
        obtain ⟨i, hi⟩ := mem_iUnion.mp hs
        exact (K i).indep hi
      isRelLowerSet_faces := by
        intro s hs
        obtain ⟨i, hi⟩ := mem_iUnion.mp hs
        refine ⟨(K i).nonempty_of_mem_faces hi, ?_⟩
        intro t ht hNe
        exact mem_iUnion.mpr ⟨i, (K i).down_closed hi ht hNe⟩
      inter_subset_convexHull := by
        intro s t hs ht x ⟨hxS, hxT⟩
        obtain ⟨i, hi⟩ := mem_iUnion.mp hs
        obtain ⟨j, hj⟩ := mem_iUnion.mp ht
        obtain ⟨u, ⟨hui, huj⟩, hxU⟩ := hMeet i j x
          ((K i).convexHull_subset_space hi hxS) ((K j).convexHull_subset_space hj hxT)
        have hI : x ∈ convexHull ℝ (↑(s ∩ u : Finset (Rn n)) : Set (Rn n)) := by
          rw [Finset.coe_inter]
          exact (K i).inter_subset_convexHull hi hui ⟨hxS, hxU⟩
        have hNe := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hI⟩)
        have hJ : s ∩ u ∈ (K j).faces := (K j).down_closed huj Finset.inter_subset_right hNe
        have h := (K j).inter_subset_convexHull hJ hj ⟨hI, hxT⟩
        have hSub : (↑(s ∩ u : Finset (Rn n)) : Set (Rn n)) ∩ (t : Set (Rn n)) ⊆
            (s : Set (Rn n)) ∩ (t : Set (Rn n)) :=
          fun _ hx => ⟨(Finset.mem_inter.mp hx.1).1, hx.2⟩
        exact convexHull_mono hSub h }
  refine ⟨L, rfl, ?_⟩
  ext x
  rw [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    exact mem_iUnion.mpr ⟨i, (K i).convexHull_subset_space hi hx⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hi
    exact ⟨s, mem_iUnion.mpr ⟨i, hs⟩, hxs⟩

/-- A cone with unique positive ray representatives has a canonical
simplicial decomposition induced by any simplicial decomposition of its base. -/
theorem exists_simplicialCone_of_uniqueRays {n : ℕ} (K : SimplicialComplex ℝ (Rn n)) (a : Rn n)
    (ha : a ∉ K.space) (hRays : HasUniqueRays a K.space) :
    ∃ L : SimplicialComplex ℝ (Rn n),
      (∀ s, s ∈ L.faces ↔ s ∈ K.faces ∨ s = {a} ∨ ∃ t ∈ K.faces, s = insert a t) ∧
      L.space = insert a (coneOver a K.space) := by
  apply exists_simplicialCone K a ha ?_ hRays
  intro s hs
  rw [← affineSpan_convexHull]
  exact notMem_affineSpan_of_hasUniqueRays hRays (convex_convexHull ℝ _)
    (convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr (K.nonempty_of_mem_faces hs)))
    (K.convexHull_subset_space hs)

end LeanOMIN
