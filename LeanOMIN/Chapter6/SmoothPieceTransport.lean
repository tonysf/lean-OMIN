import LeanOMIN.Chapter6.SmoothCells

open Set Function

namespace LeanOMIN

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smoothness in intrinsic coordinates of a definable subset, which may be
the image of a cell under another chart. -/
def SmoothDefinableRestriction (S : OMinStructure) (k : ℕ) {n : ℕ}
    (f : Rn n → E) (A : Set (Rn n)) : Prop :=
  S.Definable A ∧ ∃ (d : ℕ) (T : SmoothCellChart S k d A),
    ContDiffOn ℝ k (f ∘ T.param) T.domain

namespace SmoothDefinableRestriction

variable {S : OMinStructure} {k d e n : ℕ} {A B : Set (Rn n)} {f : Rn n → E}

theorem definable (h : SmoothDefinableRestriction S k f A) : S.Definable A := h.1

theorem of_contDiffOnCell {C : CellOf S.Definable n}
    (h : ContDiffOnCell S k C f) : SmoothDefinableRestriction S k f C.carrier := by
  obtain ⟨T, hT⟩ := h
  exact ⟨C.definable, C.shape.dim, T, hT⟩

theorem of_isOpen (hA : S.Definable A) (hOpen : IsOpen A) (hf : ContDiffOn ℝ k f A) :
    SmoothDefinableRestriction S k f A :=
  ⟨hA, n, SmoothCellChart.ofIsOpen S k hA hOpen, hf⟩

/-- Restriction to a smoothly charted subset remains smooth in its coordinates. -/
theorem inChart_of_subset (h : SmoothDefinableRestriction S k f A)
    (V : SmoothCellChart S k e B) (hBA : B ⊆ A) : ContDiffOn ℝ k (f ∘ V.param) V.domain := by
  obtain ⟨_, _, T, hT⟩ := h
  exact T.contDiffOn_comp_of_subset V hBA hT

theorem contDiffOnCell_of_subset (h : SmoothDefinableRestriction S k f A)
    {C : CellOf S.Definable n} (hC : IsSmoothCylindricalCell S k C) (hCA : C.carrier ⊆ A) :
    ContDiffOnCell S k C f := by
  obtain ⟨V⟩ := hC.exists_chart
  exact ⟨V, h.inChart_of_subset V hCA⟩

/-- A smooth piece in a chart domain transports to a smooth piece in its carrier. -/
theorem image {T : SmoothCellChart S k d A} {U : Set (Rn d)}
    (h : SmoothDefinableRestriction S k (f ∘ T.param) U) (hU : U ⊆ T.domain) :
    SmoothDefinableRestriction S k f (T.param '' U) := by
  obtain ⟨hDef, e, V, hSmooth⟩ := h
  exact ⟨S.definable_image (S.definable_restrict hU hDef T.definable_param), e, T.comp V hU, hSmooth⟩

end SmoothDefinableRestriction

namespace SmoothCellChart

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)} {f : Rn n → E}

/-- A finite partition of the domain into smooth pieces gives a finite
partition of the carrier into their images. -/
theorem image_smooth_pieces (T : SmoothCellChart S k d A) (pieces : List (Set (Rn d)))
    (hDisjoint : pieces.Pairwise Disjoint)
    (hSmooth : ∀ U ∈ pieces, SmoothDefinableRestriction S k (f ∘ T.param) U)
    (hCover : T.domain = ⋃₀ {U | U ∈ pieces}) :
    let images := pieces.map (fun U => T.param '' U)
    images.Pairwise Disjoint ∧ (∀ B ∈ images, SmoothDefinableRestriction S k f B) ∧
      A = ⋃₀ {B | B ∈ images} := by
  have hSub (U : Set (Rn d)) (hU : U ∈ pieces) : U ⊆ T.domain := by
    rw [hCover]
    exact subset_sUnion_of_mem hU
  refine ⟨List.pairwise_map.mpr (hDisjoint.imp_of_mem ?_), ?_, ?_⟩
  · intro U V hU hV hUV
    refine disjoint_left.mpr ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
    have hvu := T.bijOn_param.injOn (hSub V hV hv) (hSub U hU hu) heq
    exact disjoint_left.mp hUV hu (hvu ▸ hv)
  · intro B hB
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hB
    exact (hSmooth U hU).image (hSub U hU)
  · ext x
    constructor
    · intro hx
      obtain ⟨z, hz, rfl⟩ := T.bijOn_param.surjOn hx
      rw [hCover] at hz
      obtain ⟨U, hU, hz⟩ := mem_sUnion.mp hz
      exact mem_sUnion.mpr ⟨T.param '' U, List.mem_map_of_mem hU, ⟨z, hz, rfl⟩⟩
    · intro hx
      obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
      obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hB
      obtain ⟨z, hz, rfl⟩ := hxB
      exact T.bijOn_param.mapsTo (hSub U hU hz)

/-- Transport the cells of an adapted decomposition on which the pullback is
smooth to definable smooth pieces of the charted carrier. -/
theorem exists_smooth_pieces_of_decomposition (T : SmoothCellChart S k d A)
    (D : CdcdOf S.Definable d) (hAdapt : D.AdaptedTo [T.domain])
    (hSmooth : ∀ C ∈ D.cells, C.carrier ⊆ T.domain → ContDiffOnCell S k C (f ∘ T.param)) :
    ∃ pieces : List (Set (Rn n)), pieces.Pairwise Disjoint ∧
      (∀ B ∈ pieces, SmoothDefinableRestriction S k f B) ∧ A = ⋃₀ {B | B ∈ pieces} := by
  classical
  let cells := D.cells.filter (fun C => decide (C.carrier ⊆ T.domain))
  let pieces := cells.map CellOf.carrier
  have hDisjoint : pieces.Pairwise Disjoint := List.pairwise_map.mpr (D.disjoint.filter _)
  have hPieces (U : Set (Rn d)) (hU : U ∈ pieces) :
      SmoothDefinableRestriction S k (f ∘ T.param) U := by
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hU
    have h := List.mem_filter.mp hC
    exact SmoothDefinableRestriction.of_contDiffOnCell (hSmooth C h.1 (of_decide_eq_true h.2))
  have hCover : T.domain = ⋃₀ {U | U ∈ pieces} := by
    ext z
    constructor
    · intro hz
      obtain ⟨C, hC, hzC⟩ := D.cover z
      have hSub : C.carrier ⊆ T.domain := (hAdapt T.domain (by simp) C hC).resolve_right
        (fun hdis => disjoint_left.mp hdis hzC hz)
      have hMem : C ∈ cells := List.mem_filter.mpr ⟨hC, decide_eq_true hSub⟩
      exact mem_sUnion.mpr ⟨C.carrier, List.mem_map_of_mem hMem, hzC⟩
    · intro hz
      obtain ⟨U, hU, hzU⟩ := mem_sUnion.mp hz
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hU
      exact (of_decide_eq_true (List.mem_filter.mp hC).2 : C.carrier ⊆ T.domain) hzU
  exact ⟨_, T.image_smooth_pieces pieces hDisjoint hPieces hCover⟩

end SmoothCellChart

end LeanOMIN
