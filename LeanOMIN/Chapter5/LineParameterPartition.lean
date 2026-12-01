import LeanOMIN.Chapter2.Subdivision
import LeanOMIN.Ominimal.RealField

open Set Function

namespace LeanOMIN

/-- A finite partition of a subset of the real line by nonempty definable sets. -/
structure IsDefinableLinePartition (S : OMinStructure) (U : Set ℝ) (P : Set (Set ℝ)) : Prop where
  finite : P.Finite
  disjoint : P.PairwiseDisjoint id
  cover : ⋃₀ P = U
  definable : ∀ C ∈ P, DefinableSetOf S.Definable C
  nonempty : ∀ C ∈ P, C.Nonempty

namespace RealSubdivision

/-- The points and intervals of a subdivision, inside its original open interval. -/
def linePieces {a b : ℝ} (D : RealSubdivision a b) : Set (Set ℝ) :=
  (fun t => {t}) '' ((D.breakpoints : Set ℝ) ∩ Ioo a b) ∪ range D.gap

theorem isDefinableLinePartition {a b : ℝ} (D : RealSubdivision a b) (S : OMinStructure) :
    IsDefinableLinePartition S (Ioo a b) D.linePieces := by
  have hFin : (((D.breakpoints : Set ℝ) ∩ Ioo a b)).Finite :=
    D.breakpoints.finite_toSet.subset inter_subset_left
  refine ⟨(hFin.image _).union (finite_range D.gap), ?_, ?_, ?_, ?_⟩
  · intro C hC E hE hne
    rcases hC with ⟨x, ⟨hx, hxI⟩, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases hE with ⟨y, ⟨hy, hyI⟩, rfl⟩ | ⟨j, rfl⟩
    · exact disjoint_singleton.mpr (fun he => hne (he ▸ rfl))
    · exact disjoint_left.mpr fun z hz hj =>
        D.not_mem_breakpoints_of_mem_gap j hj (mem_singleton_iff.mp hz |>.symm ▸ hx)
    · exact disjoint_left.mpr fun z hi hz =>
        D.not_mem_breakpoints_of_mem_gap i hi (mem_singleton_iff.mp hz |>.symm ▸ hy)
    · exact D.disjoint_gap fun he => hne (congrArg D.gap he)
  · ext t
    constructor
    · rintro ⟨C, hC, ht⟩
      rcases hC with ⟨x, ⟨_, hx⟩, rfl⟩ | ⟨i, rfl⟩
      · exact (mem_singleton_iff.mp ht).symm ▸ hx
      · exact D.gap_subset_Ioo i ht
    · intro ht
      by_cases h : t ∈ D.breakpoints
      · exact ⟨{t}, Or.inl ⟨t, ⟨h, ht⟩, rfl⟩, mem_singleton _⟩
      obtain ⟨i, hi⟩ := D.exists_mem_gap_of_mem_Ioo_not_mem_breakpoints ht h
      exact ⟨D.gap i, Or.inr ⟨i, rfl⟩, hi⟩
  · intro C hC
    rcases hC with ⟨x, _, rfl⟩ | ⟨i, rfl⟩
    · simpa only [Icc_self] using S.definableIcc x x
    · exact S.definableIoo _ _
  · intro C hC
    rcases hC with ⟨x, _, rfl⟩ | ⟨i, rfl⟩
    · exact singleton_nonempty x
    · exact D.gap_nonempty i

end RealSubdivision

namespace IsDefinableLinePartition

variable {S : OMinStructure} {U : Set ℝ} {P : Set (Set ℝ)}

theorem subset (hP : IsDefinableLinePartition S U P) {C : Set ℝ} (hC : C ∈ P) : C ⊆ U :=
  fun _ hx => hP.cover ▸ mem_sUnion_of_mem hx hC

/-- Pull a finite partition back along a definable surjection of the line. -/
theorem preimage (hP : IsDefinableLinePartition S U P) {f : ℝ → ℝ}
    (hf : S.DefinableMap (univ : Set ℝ) f) (hMaps : MapsTo f univ U) (hSurj : SurjOn f univ U) :
    IsDefinableLinePartition S univ ((fun C => f ⁻¹' C) '' P) := by
  refine ⟨hP.finite.image _, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨C, hC, rfl⟩ _ ⟨E, hE, rfl⟩ hne
    have hCD : Disjoint C E := hP.disjoint hC hE (fun he => hne (congrArg (fun T => f ⁻¹' T) he))
    exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp hCD hx hy
  · apply eq_univ_of_forall
    intro x
    have hx : f x ∈ ⋃₀ P := hP.cover.symm ▸ hMaps (mem_univ x)
    obtain ⟨C, hC, hxC⟩ := hx
    exact ⟨f ⁻¹' C, mem_image_of_mem _ hC, hxC⟩
  · rintro _ ⟨C, hC, rfl⟩
    simpa only [mem_univ, true_and] using S.definable_preimageOn hf (hP.definable C hC)
  · rintro _ ⟨C, hC, rfl⟩
    obtain ⟨y, hy⟩ := hP.nonempty C hC
    obtain ⟨x, _, he⟩ := hSurj (hP.subset hC hy)
    exact ⟨x, show f x ∈ C from he.symm ▸ hy⟩

end IsDefinableLinePartition

end LeanOMIN
