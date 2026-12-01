import LeanOMIN.Chapter5.HardtCompactification
import LeanOMIN.Chapter5.LineFamilyTriviality
import LeanOMIN.Chapter5.LineHardt
import LeanOMIN.Chapter5.TriangulatedTrivializations

/-!
# The generic triangulation hypothesis in one coordinate dimension

The compatible real trivializations for line fibers and for a line base
supply compact real models of their closed bounded generic fibers.
-/

open Set Filter Function
open scoped LeanOMIN.DefinableGerm

namespace LeanOMIN

private theorem definable_scalarToRn1 (S : OMinStructure) : S.DefinableMap univ scalarToRn1 := by
  apply OMinStructure.definableMap_scalarToRn1_iff.mpr
  simpa only [one_mul, add_zero] using S.definableRealAffine 1 0

private theorem definable_rn1ToScalar (S : OMinStructure) : S.DefinableMap univ rn1ToScalar :=
  S.definableCoordinateEval 0

private def scalarCoordinatesHomeomorph (S : OMinStructure) :
    DefinableHomeomorph S (univ : Set ℝ) (univ : Set (Rn 1)) where
  forward := scalarToRn1
  inverse := rn1ToScalar
  maps_forward := mapsTo_univ _ _
  maps_inverse := mapsTo_univ _ _
  invOn := ⟨fun x _ => rn1ToScalar_scalarToRn1 x, fun x _ => scalarToRn1_rn1ToScalar x⟩
  definable_forward := definable_scalarToRn1 S
  definable_inverse := definable_rn1ToScalar S
  continuous_forward := (continuous_pi fun _ => continuous_id).continuousOn
  continuous_inverse := (continuous_apply 0).continuousOn

private def lineCoordinatesHomeomorph {S : OMinStructure} {m : ℕ} {C : Set (Rn m)}
    (E : LineFiberCoordinates S C) (hC : S.Definable C) :
    DefinableHomeomorph S (lineCylinder C) (lineCylinder C) where
  forward := fun q => (q.1, E.forward q)
  inverse := fun q => (q.1, E.inverse q)
  maps_forward := fun _ h => ⟨h.1, mem_univ _⟩
  maps_inverse := fun _ h => ⟨h.1, mem_univ _⟩
  invOn := ⟨fun q hq => Prod.ext rfl (E.left_inv q.1 hq.1 q.2),
    fun q hq => Prod.ext rfl (E.right_inv q.1 hq.1 q.2)⟩
  definable_forward := E.definableMap_forward_pair hC
  definable_inverse := E.definableMap_inverse_pair hC
  continuous_forward := continuous_fst.continuousOn.prodMk E.continuous_forward
  continuous_inverse := continuous_fst.continuousOn.prodMk E.continuous_inverse

/-- The real line-fiber trivialization supplies a compatible local chart
that extends to the entire ambient line in each fiber. -/
theorem OMinStructure.exists_lineFiberTrivialization_with_range_near_type (S : OMinStructure) {m : ℕ}
    {ι : Type*} [Finite ι] (p : DefinableType S m) {X : Set (Rn m × Rn 1)}
    {Y : ι → Set (Rn m × Rn 1)} (hX : DefinableSetOf S.Definable X)
    (hY : ∀ i, DefinableSetOf S.Definable (Y i)) :
    ∃ C, p.large C ∧ ∃ (T : DefinableFamilyTrivialization S X Y C)
      (H : DefinableHomeomorph S (C ×ˢ (univ : Set (Rn 1))) (C ×ˢ (univ : Set (Rn 1)))),
        (∀ q ∈ C ×ˢ (univ : Set (Rn 1)), (H.forward q).1 = q.1) ∧
        EqOn T.homeomorph.forward H.forward (C ×ˢ T.model) := by
  classical
  let Q (q : Rn m × ℝ) := (q.1, scalarToRn1 q.2)
  have hQ : S.DefinableMap univ Q := S.definableMap_prodMk (S.definableMap_prod_fst _ _)
    (S.definable_comp (S.definableMap_prod_snd _ _) (definable_scalarToRn1 S) (mapsTo_univ _ _))
  let Xs := Q ⁻¹' X
  let Ys (i : ι) := Q ⁻¹' Y i
  have hXs : DefinableSetOf S.Definable Xs := by
    simpa only [Xs, mem_univ, true_and] using S.definable_preimageOn hQ hX
  have hYs (i : ι) : DefinableSetOf S.Definable (Ys i) := by
    simpa only [Ys, mem_univ, true_and] using S.definable_preimageOn hQ (hY i)
  letI : Fintype ι := Fintype.ofFinite ι
  let eι := Fintype.equivFin ι
  let parts := Xs :: List.ofFn (fun j => Ys (eι.symm j))
  have hParts : ∀ Z ∈ parts, DefinableSetOf S.Definable Z := by
    intro Z hZ
    rcases List.mem_cons.mp hZ with rfl | hZ
    · exact hXs
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hZ
      exact hYs (eι.symm j)
  have hPartMem (i : ι) : Ys i ∈ parts := List.mem_cons_of_mem _
    (List.mem_ofFn.mpr ⟨eι i, by simp only [Equiv.symm_apply_apply]⟩)
  obtain ⟨D, E, hE⟩ := S.exists_lineFiberTrivialization parts hParts
  let P : Set (Set (Rn m)) := (fun b : CellOf S.Definable m => b.carrier) '' (D.cells.toFinset : Set _)
  have hFinite : P.Finite := D.cells.toFinset.finite_toSet.image _
  have hCover : ⋃₀ P = (univ : Set (Rn m)) := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨b, hb, ht⟩ := D.cover t
    exact ⟨b.carrier, mem_image_of_mem _ (List.mem_toFinset.mpr hb), ht⟩
  have hDef : ∀ C ∈ P, S.Definable C := by
    rintro _ ⟨b, _, rfl⟩
    exact b.definable
  obtain ⟨C, hCP, hC⟩ := p.exists_large_of_finite_cover hFinite hCover hDef
  obtain ⟨b, hb, rfl⟩ := hCP
  let B := b.carrier
  let e := E ⟨b, List.mem_toFinset.mp hb⟩
  obtain ⟨F₀, hF₀, hFMatch⟩ := hE ⟨b, List.mem_toFinset.mp hb⟩ Xs List.mem_cons_self
  choose G₀ hG₀ hGMatch using fun i : ι => hE ⟨b, List.mem_toFinset.mp hb⟩ (Ys i) (hPartMem i)
  let F : Set (Rn 1) := rn1ToScalar ⁻¹' F₀
  let G (i : ι) : Set (Rn 1) := (rn1ToScalar ⁻¹' G₀ i) ∩ F
  have hF : S.Definable F := by
    simpa only [F, mem_univ, true_and, setOf_mem_eq] using S.definable_preimageOn (definable_rn1ToScalar S) hF₀
  have hG (i : ι) : S.Definable (G i) := by
    have hGpre : S.Definable (rn1ToScalar ⁻¹' G₀ i) := by
      simpa only [mem_univ, true_and, setOf_mem_eq] using
        S.definable_preimageOn (definable_rn1ToScalar S) (hG₀ i)
    exact S.definable_inter hGpre hF
  let L : DefinableHomeomorph S (lineCylinder B) (B ×ˢ (univ : Set (Rn 1))) :=
    (DefinableHomeomorph.refl (show DefinableSetOf S.Definable B from b.definable)).prod
      (scalarCoordinatesHomeomorph S)
  let H := L.symm.trans ((lineCoordinatesHomeomorph e b.definable).trans L)
  have hMatchX (q : Rn m × Rn 1) (hq : q.1 ∈ B) : H.forward q ∈ X ↔ q.2 ∈ F := by
    change (q.1, e.forward (q.1, rn1ToScalar q.2)) ∈ Xs ↔ rn1ToScalar q.2 ∈ F₀
    exact hFMatch q.1 hq (rn1ToScalar q.2)
  have hMatchY (i : ι) (q : Rn m × Rn 1) (hq : q.1 ∈ B) :
      H.forward q ∈ Y i ↔ rn1ToScalar q.2 ∈ G₀ i := by
    change (q.1, e.forward (q.1, rn1ToScalar q.2)) ∈ Ys i ↔ rn1ToScalar q.2 ∈ G₀ i
    exact hGMatch i q.1 hq (rn1ToScalar q.2)
  let h : DefinableHomeomorph S (B ×ˢ F) (restrictFamily X B) := H.restrict
    (fun _ q => ⟨q.1, mem_univ _⟩) (fun _ q => ⟨q.1, mem_univ _⟩)
    (S.definable_prod b.definable hF) (definable_restrictFamily hX b.definable) (fun q hq => by
      change q.1 ∈ B ∧ H.forward q ∈ X ↔ q.1 ∈ B ∧ q.2 ∈ F
      rw [hMatchX q hq.1])
  have hCompat (i : ι) (q : Rn m × Rn 1) (hq : q ∈ B ×ˢ F) : h.forward q ∈ Y i ↔ q.2 ∈ G i := by
    change H.forward q ∈ Y i ↔ rn1ToScalar q.2 ∈ G₀ i ∧ q.2 ∈ F
    rw [hMatchY i q hq.1, and_iff_left hq.2]
  exact ⟨B, hC, ⟨F, hF, G, hG, fun _ => inter_subset_right, h, fun _ _ => rfl, hCompat⟩,
    H, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The real line-fiber trivialization theorem supplies a compatible local
trivialization over a large part of the base for every type. -/
theorem OMinStructure.exists_lineFiberTrivialization_near_type (S : OMinStructure) {m : ℕ}
    {ι : Type*} [Finite ι] (p : DefinableType S m) {X : Set (Rn m × Rn 1)}
    {Y : ι → Set (Rn m × Rn 1)} (hX : DefinableSetOf S.Definable X)
    (hY : ∀ i, DefinableSetOf S.Definable (Y i)) :
    ∃ C, p.large C ∧ Nonempty (DefinableFamilyTrivialization S X Y C) := by
  obtain ⟨C, hC, T, _, _, _⟩ := S.exists_lineFiberTrivialization_with_range_near_type p hX hY
  exact ⟨C, hC, ⟨T⟩⟩

/-- The closed bounded generic triangulation hypothesis holds for line fibers
in every base dimension. -/
theorem OMinStructure.hasClosedBoundedGenericTriangulation_lineFiber (S : OMinStructure)
    [DefinableRealField S] (m : ℕ) (ι : Type*) [Finite ι] : S.HasClosedBoundedGenericTriangulation m 1 ι := by
  intro p X Y hX hY _ hClosed hBound
  obtain ⟨C, hC, ⟨T⟩⟩ := S.exists_lineFiberTrivialization_near_type p hX hY
  have hB : HasCoordinateBound (p.fiber X) := by
    refine ⟨2, by norm_num, fun u hu i => ?_⟩
    exact (abs_le.mpr (hBound u hu i)).trans_lt (by norm_num)
  exact T.hasCompatibleGenericTriangulation p hC hX hClosed hB

/-- Real triviality over the line gives a compatible local trivialization
at every type in a one-dimensional base. -/
theorem OMinStructure.exists_lineBaseTrivialization_near_type (S : OMinStructure) {n : ℕ}
    {ι : Type*} [Finite ι] (p : DefinableType S 1) {X : Set (Rn 1 × Rn n)}
    {Y : ι → Set (Rn 1 × Rn n)} (hX : DefinableSetOf S.Definable X)
    (hY : ∀ i, DefinableSetOf S.Definable (Y i)) :
    ∃ B, p.large B ∧ Nonempty (DefinableFamilyTrivialization S X Y B) := by
  classical
  let Xr := encodeSet (Rn 1 × Rn n) X
  let Yr (i : ι) := encodeSet (Rn 1 × Rn n) (Y i)
  letI : Fintype ι := Fintype.ofFinite ι
  let eι := Fintype.equivFin ι
  let parts := List.ofFn (fun j => Yr (eι.symm j))
  have hParts : ∀ Z ∈ parts, S.Definable Z := by
    intro Z hZ
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hZ
    exact hY (eι.symm j)
  have hPartMem (i : ι) : Yr i ∈ parts :=
    List.mem_ofFn.mpr ⟨eι i, by simp only [Equiv.symm_apply_apply]⟩
  obtain ⟨P, hP, hPieces⟩ := S.exists_lineHardtTrivialization (X := Xr) hX parts hParts
  let Q : Set (Set (Rn 1)) := encodeSet ℝ '' P
  have hCover : ⋃₀ Q = (univ : Set (Rn 1)) := by
    apply eq_univ_of_forall
    intro v
    obtain ⟨C, hC, hv⟩ := show rn1ToScalar v ∈ ⋃₀ P by rw [hP.cover]; exact mem_univ _
    exact ⟨encodeSet ℝ C, mem_image_of_mem _ hC, mem_encodeSet_real.mpr hv⟩
  have hDef : ∀ B ∈ Q, S.Definable B := by
    rintro _ ⟨C, hC, rfl⟩
    exact hP.definable C hC
  obtain ⟨B, hBQ, hB⟩ := p.exists_large_of_finite_cover (hP.finite.image _) hCover hDef
  obtain ⟨C, hC, rfl⟩ := hBQ
  obtain ⟨c, _, e, hBase, hMatch⟩ := hPieces C hC
  let B := encodeSet ℝ C
  let F := coordinateFiber (scalarToRn1 c) Xr
  let G (i : ι) := F ∩ coordinateFiber (scalarToRn1 c) (Yr i)
  have hBdef : S.Definable B := hP.definable C hC
  have hFdef : S.Definable F := S.definableCoordinateFiber hX _
  have hGdef (i : ι) : S.Definable (G i) :=
    S.definable_inter hFdef (S.definableCoordinateFiber (hY i) _)
  let L := (scalarCoordinatesHomeomorph S).symm.restrict (subset_univ B) (subset_univ C)
    hBdef (hP.definable C hC) (fun v _ => mem_encodeSet_real.symm)
  let A := (scalarCoordinatesHomeomorph S).symm.prod
    (DefinableHomeomorph.refl (show DefinableSetOf S.Definable (univ : Set (Rn n)) from S.definable_univ))
  let E := (S.lineParameterPairHomeomorph n).restrict (subset_univ (univ ×ˢ univ)) (subset_refl _)
    (S.definable_prod (by exact S.definable_univ : DefinableSetOf S.Definable (univ : Set ℝ))
      (S.definable_univ (n := n)))
    S.definable_univ (fun _ _ => by simp)
  let H := A.trans E
  have hEncode (q : Rn 1 × Rn n) : H.forward q = Fin.append q.1 q.2 := by
    change lineParameterEncoding n (rn1ToScalar q.1, q.2) = _
    rw [lineParameterEncoding_apply, scalarToRn1_rn1ToScalar]
  have hMatchSet (Z : Set (Rn 1 × Rn n)) (q : Rn 1 × Rn n) :
      H.forward q ∈ encodeSet (Rn 1 × Rn n) Z ↔ q ∈ Z := by
    rw [hEncode]
    change q ∈ coordinateFamily (encodeSet (Rn 1 × Rn n) Z) ↔ q ∈ Z
    rw [coordinateFamily_encodeSet]
  have hHead (q : Rn 1 × Rn n) : H.forward q 0 = rn1ToScalar q.1 :=
    lineParameterEncoding_first (rn1ToScalar q.1, q.2)
  let H' := H.restrict
    (show restrictFamily X B ⊆ (univ : Set (Rn 1)) ×ˢ (univ : Set (Rn n)) from
      fun _ _ => ⟨mem_univ _, mem_univ _⟩) (subset_univ (lineParameterRestriction Xr C))
    (definable_restrictFamily hX hBdef) (S.definable_lineParameterRestriction hX (hP.definable C hC))
    (fun q _ => by
      change H.forward q ∈ Xr ∧ H.forward q 0 ∈ C ↔ q.1 ∈ B ∧ q ∈ X
      rw [hMatchSet, hHead, mem_encodeSet_real, and_comm])
  let L' := L.prod (DefinableHomeomorph.refl (show DefinableSetOf S.Definable F from hFdef))
  let H'' := L'.trans (e.trans H'.symm)
  refine ⟨B, hB, ⟨⟨F, hFdef, G, hGdef, fun _ => inter_subset_left, H'', ?_, ?_⟩⟩⟩
  · intro q hq
    have he := hBase _ (L'.maps_forward hq)
    have heq : H.forward (H''.forward q) = e.forward (L'.forward q) :=
      H'.invOn.2 (e.maps_forward (L'.maps_forward hq))
    apply realEquivRn1.symm.injective
    change rn1ToScalar (H''.forward q).1 = rn1ToScalar q.1
    rw [← hHead, heq, he]
    rfl
  · intro i q hq
    have he := hMatch (Yr i) (hPartMem i) _ (L'.maps_forward hq)
    have heq : H.forward (H''.forward q) = e.forward (L'.forward q) :=
      H'.invOn.2 (e.maps_forward (L'.maps_forward hq))
    change H''.forward q ∈ Y i ↔ q.2 ∈ F ∧ Fin.append (scalarToRn1 c) q.2 ∈ Yr i
    rw [← hMatchSet (Y i), heq, he, and_iff_right hq.2]
    rfl

/-- The closed bounded generic triangulation hypothesis holds for a line
base with arbitrary fiber dimension. -/
theorem OMinStructure.hasClosedBoundedGenericTriangulation_lineBase (S : OMinStructure)
    [DefinableRealField S] (n : ℕ) (ι : Type*) [Finite ι] : S.HasClosedBoundedGenericTriangulation 1 n ι := by
  intro p X Y hX hY _ hClosed hBound
  obtain ⟨C, hC, ⟨T⟩⟩ := S.exists_lineBaseTrivialization_near_type p hX hY
  have hB : HasCoordinateBound (p.fiber X) := by
    refine ⟨2, by norm_num, fun u hu i => ?_⟩
    exact (abs_le.mpr (hBound u hu i)).trans_lt (by norm_num)
  exact T.hasCompatibleGenericTriangulation p hC hX hClosed hB

end LeanOMIN
