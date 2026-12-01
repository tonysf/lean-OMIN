import LeanOMIN.Chapter5.LineParameterCoordinates
import LeanOMIN.Chapter5.LineParameterPartition

open Set Function Geometry

namespace LeanOMIN

private theorem exists_lineParameterTrivialization_of_cube (S : OMinStructure) {n : ℕ}
    (sets : List (Set (Rn (1 + n)))) {J : Set ℝ} (hJ : DefinableSetOf S.Definable J)
    (hJU : J ⊆ Ioo (-1 : ℝ) 1) {r : ℝ} (hr : r ∈ J)
    (e : DefinableHomeomorph S (lineParameterFiber (openUnitCube (1 + n)) r ×ˢ J)
      (lineParameterRestriction (openUnitCube (1 + n)) J))
    (hHeight : ∀ p ∈ lineParameterFiber (openUnitCube (1 + n)) r ×ˢ J, e.forward p 0 = p.2)
    (hCompat : ∀ X ∈ sets, ∀ p ∈ lineParameterFiber (openUnitCube (1 + n)) r ×ˢ J,
      e.forward p ∈ compressRn '' X ↔ p.1 ∈ compressRn '' X) :
    let C := realToOpenUnitInterval ⁻¹' J
    ∃ t ∈ C, ∃ E : DefinableHomeomorph S (lineParameterCylinder n C) (lineParameterCylinder n C),
      (∀ z ∈ lineParameterCylinder n C, E.forward z 0 = z 0) ∧
      ∀ X ∈ sets, ∀ z ∈ lineParameterCylinder n C, E.forward z ∈ X ↔ withLineParameter t z ∈ X := by
  let C := realToOpenUnitInterval ⁻¹' J
  let U := openUnitCube (1 + n)
  let σ := S.compressionHomeomorph (1 + n)
  let t := realOpenUnitIntervalOrderIso.symm ⟨r, hJU hr⟩
  have hRef : realToOpenUnitInterval t = r := congrArg Subtype.val
    (realOpenUnitIntervalOrderIso.apply_symm_apply ⟨r, hJU hr⟩)
  have ht : t ∈ C := by
    change realToOpenUnitInterval t ∈ J
    rwa [hRef]
  have hC : DefinableSetOf S.Definable C := by
    simpa only [C, mem_univ, true_and, mem_preimage] using
      S.definable_preimageOn S.definable_realToOpenUnitInterval hJ
  have hSource := S.definable_lineParameterRestriction (S.definable_univ (n := 1 + n)) hC
  have hTarget := S.definable_lineParameterRestriction (S.definable_openUnitCube (1 + n)) hJ
  let σ' : DefinableHomeomorph S (lineParameterCylinder n C) (lineParameterRestriction U J) :=
    σ.restrict (subset_univ _) (fun _ hz => hz.1) hSource hTarget
      (fun z hz => ⟨fun h => ⟨hz, h.2⟩, fun h => ⟨σ.maps_forward hz, h.2⟩⟩)
  let P := S.cubeSectionHomeomorph (n := n) hJ hJU (hJU hr)
  let E := ((σ'.trans P).trans e).trans σ'.symm
  have hComp (z : Rn (1 + n)) (hz : z ∈ lineParameterCylinder n C) :
      σ.forward (E.forward z) = e.forward (P.forward (σ'.forward z)) :=
    σ'.invOn.2 (e.maps_forward (P.maps_forward (σ'.maps_forward hz)))
  have hImage (X : Set (Rn (1 + n))) (z : Rn (1 + n)) : σ.forward z ∈ compressRn '' X ↔ z ∈ X := by
    constructor
    · rintro ⟨w, hw, he⟩
      exact ((isEmbedding_compressRn _).injective he) ▸ hw
    · intro hz
      exact ⟨z, hz, rfl⟩
  refine ⟨t, ht, E, ?_, ?_⟩
  · intro z hz
    apply strictMono_realToOpenUnitInterval.injective
    change σ.forward (E.forward z) 0 = σ.forward z 0
    rw [hComp z hz, hHeight _ (P.maps_forward (σ'.maps_forward hz))]
    rfl
  · intro X hX z hz
    let p := P.forward (σ'.forward z)
    have hp := P.maps_forward (σ'.maps_forward hz)
    have he : p.1 = σ.forward (withLineParameter t z) := by
      change withLineParameter r (compressRn z) = compressRn (withLineParameter t z)
      rw [compressRn_withLineParameter, hRef]
    calc
      E.forward z ∈ X ↔ σ.forward (E.forward z) ∈ compressRn '' X := (hImage X _).symm
      _ ↔ e.forward p ∈ compressRn '' X := by rw [hComp z hz]
      _ ↔ p.1 ∈ compressRn '' X := hCompat X hX p hp
      _ ↔ withLineParameter t z ∈ X := by rw [he, hImage]

/-- Hardt triviality over one real parameter, simultaneously for a finite
list of definable families in arbitrary fiber dimension. On each parameter
piece a single definable ambient homeomorphism carries all reference fibers
to the corresponding families and preserves the parameter. -/
theorem OMinStructure.exists_lineParameterTrivialization (S : OMinStructure) {n : ℕ}
    (sets : List (Set (Rn (1 + n)))) (hSets : ∀ X ∈ sets, S.Definable X) :
    ∃ P : Set (Set ℝ), IsDefinableLinePartition S univ P ∧ ∀ C ∈ P,
      ∃ t ∈ C, ∃ e : DefinableHomeomorph S (lineParameterCylinder n C) (lineParameterCylinder n C),
        (∀ z ∈ lineParameterCylinder n C, e.forward z 0 = z 0) ∧
        ∀ X ∈ sets, ∀ z ∈ lineParameterCylinder n C, e.forward z ∈ X ↔ withLineParameter t z ∈ X := by
  classical
  let A := closedUnitCube (1 + n)
  let U := openUnitCube (1 + n)
  let adapted := U :: sets.map (fun X => compressRn '' X)
  have hA := S.definable_closedUnitCube (1 + n)
  have hU := S.definable_openUnitCube (1 + n)
  have hSub : U ⊆ A := openUnitCube_subset_closedUnitCube _
  have hCompact : IsCompact A := isCompact_closedBall _ _
  have hAdapted (Y : Set (Rn (1 + n))) (hY : Y ∈ adapted) : S.Definable Y ∧ Y ⊆ A := by
    rcases List.mem_cons.mp hY with rfl | hY
    · exact ⟨hU, hSub⟩
    · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hY
      refine ⟨S.definable_image (S.definable_restrict (subset_univ X) (hSets X hX) (S.definable_compressRn _)), ?_⟩
      rintro _ ⟨z, _, rfl⟩
      exact hSub (mapsTo_compressRn _ (mem_univ z))
  obtain ⟨T, hFirst⟩ := S.hasFirstCoordinateTriangulation n hA hCompact adapted hAdapted
  let V := (fun z : Rn (1 + n) => z 0) '' T.complex.vertices ∩ Ioo (-1 : ℝ) 1
  have hVertices : T.complex.vertices.Finite := by
    rw [T.complex.vertices_eq]
    exact T.finite_faces.biUnion fun s _ => s.finite_toSet
  have hFin : V.Finite := (hVertices.image _).subset inter_subset_left
  have hVU : (hFin.toFinset : Set ℝ) ⊆ Ioo (-1 : ℝ) 1 := by
    rw [hFin.coe_toFinset]
    exact inter_subset_right
  let D := subdivisionOfFinset (by norm_num : (-1 : ℝ) < 1) hFin.toFinset hVU
  have hPart := D.isDefinableLinePartition S
  have hSurj : SurjOn realToOpenUnitInterval univ (Ioo (-1 : ℝ) 1) := by
    intro r hr
    exact ⟨realOpenUnitIntervalOrderIso.symm ⟨r, hr⟩, mem_univ _, congrArg Subtype.val
      (realOpenUnitIntervalOrderIso.apply_symm_apply ⟨r, hr⟩)⟩
  refine ⟨_, hPart.preimage S.definable_realToOpenUnitInterval (fun z _ => realToOpenUnitInterval_mem z) hSurj, ?_⟩
  rintro C ⟨J, hJ, rfl⟩
  have hJDef := hPart.definable J hJ
  have hJU := hPart.subset hJ
  rcases hJ with ⟨r, _, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨t, _, he⟩ := hSurj (hJU (mem_singleton r))
    have ht : t ∈ realToOpenUnitInterval ⁻¹' ({r} : Set ℝ) := mem_singleton_iff.mpr he
    have hC : DefinableSetOf S.Definable (realToOpenUnitInterval ⁻¹' ({r} : Set ℝ)) := by
      simpa only [mem_univ, true_and, mem_preimage] using
        S.definable_preimageOn S.definable_realToOpenUnitInterval hJDef
    let M := lineParameterCylinder n (realToOpenUnitInterval ⁻¹' ({r} : Set ℝ))
    have hM : DefinableSetOf S.Definable M :=
      S.definable_lineParameterRestriction (S.definable_univ (n := 1 + n)) hC
    let e := DefinableHomeomorph.refl hM
    refine ⟨t, ht, e, fun _ _ => rfl, ?_⟩
    intro X hX z hz
    have hEz : z 0 = t := strictMono_realToOpenUnitInterval.injective ((mem_singleton_iff.mp hz.2).trans he.symm)
    change z ∈ X ↔ withLineParameter t z ∈ X
    rw [← hEz, withLineParameter_self]
  · let a := D.point i.castSucc
    let b := D.point i.succ
    let J := Ioo a b
    obtain ⟨r, hr⟩ := D.gap_nonempty i
    have hGap (v : Rn (1 + n)) (hv : v ∈ T.complex.vertices) : v 0 ≤ a ∨ b ≤ v 0 := by
      by_contra! h
      have hI : v 0 ∈ D.gap i := h
      have hvV : v 0 ∈ V := ⟨mem_image_of_mem _ hv, D.gap_subset_Ioo i hI⟩
      have hvF : v 0 ∈ hFin.toFinset := hFin.mem_toFinset.mpr hvV
      have hb : v 0 ∈ D.breakpoints := by
        change v 0 ∈ (subdivisionOfFinset _ hFin.toFinset hVU).breakpoints
        rw [RealSubdivision.breakpoints_subdivisionOfFinset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvF)
      exact D.not_mem_breakpoints_of_mem_gap i hI hb
    obtain ⟨e, hHt, hMatch⟩ := T.exists_lineParameterTrivialization hFirst hr hGap
    let eU : DefinableHomeomorph S (lineParameterFiber U r ×ˢ J) (lineParameterRestriction U J) :=
      e.restrict (fun _ hp => ⟨⟨hSub hp.1.1, hp.1.2⟩, hp.2⟩)
        (fun _ hz => ⟨hSub hz.1, hz.2⟩)
        (S.definable_prod (S.definable_lineParameterFiber hU r) hJDef)
        (S.definable_lineParameterRestriction hU hJDef) (fun p hp => by
          have hEquiv := hMatch U List.mem_cons_self p hp
          exact ⟨fun hz => ⟨⟨hEquiv.mp hz.1, hp.1.2⟩, hp.2⟩,
            fun hq => ⟨hEquiv.mpr hq.1.1, (e.maps_forward hp).2⟩⟩)
    exact exists_lineParameterTrivialization_of_cube S sets hJDef hJU hr eU
      (fun p hp => hHt p ⟨⟨hSub hp.1.1, hp.1.2⟩, hp.2⟩)
      (fun X hX p hp => hMatch _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hX))
        p ⟨⟨hSub hp.1.1, hp.1.2⟩, hp.2⟩)

end LeanOMIN
