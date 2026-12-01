import LeanOMIN.Chapter6.DefinableFDeriv
import LeanOMIN.Chapter6.DenseOpenPartials
import LeanOMIN.Chapter2.ContinuityLocus

open Set Function

namespace LeanOMIN.OMinStructure

/-- Every finite smoothness order has a maximal open locus for a definable
scalar map on a definable open domain, and that locus is definable. -/
theorem exists_maximal_open_contDiffOn (S : OMinStructure) (k : ℕ) {n : ℕ}
    {A : Set (Rn n)} {f : Rn n → ℝ} (hA : S.Definable A) (hOpen : IsOpen A)
    (hf : S.DefinableMap A f) :
    ∃ V : Set (Rn n), V ⊆ A ∧ S.Definable V ∧ IsOpen V ∧ ContDiffOn ℝ k f V ∧
      ∀ W : Set (Rn n), W ⊆ A → IsOpen W → ContDiffOn ℝ k f W → W ⊆ V := by
  induction k generalizing A f with
  | zero =>
    let C := {x ∈ A | ContinuousWithinAt f A x}
    have hC : S.Definable C := S.definableContinuousWithinAtLocus hf
    have hSub : interior C ⊆ A := interior_subset.trans (fun _ hx => hx.1)
    refine ⟨interior C, hSub, S.definableInterior hC, isOpen_interior, contDiffOn_zero.mpr ?_, ?_⟩
    · intro x hx
      exact (interior_subset hx).2.mono hSub
    · intro W hWA hWOpen hW
      apply interior_maximal _ hWOpen
      intro x hx
      exact ⟨hWA hx, (hW.continuousOn.continuousAt (hWOpen.mem_nhds hx)).continuousWithinAt⟩
  | succ k ih =>
    let D := {x ∈ A | DifferentiableAt ℝ f x}
    let B := interior D
    have hD : S.Definable D := S.definableDifferentiableAt hA hOpen hf
    have hB : S.Definable B := S.definableInterior hD
    have hbOpen : IsOpen B := isOpen_interior
    have hBA : B ⊆ A := interior_subset.trans (fun _ hx => hx.1)
    have hGrad : S.DefinableMap B (coordinateGradient f) :=
      S.definable_restrict (A := D) interior_subset hB (S.definableCoordinateGradient hA hOpen hf)
    choose W hWB hWDef hWOpen hWSmooth hWMax using fun i : Fin n =>
      ih hB hbOpen (S.definableMap_coordinate hGrad i)
    let V := B ∩ ⋂ i, W i
    have hV : S.Definable V := S.definable_inter hB (S.definable_iInter_fin hWDef)
    have hVOpen : IsOpen V := hbOpen.inter (isOpen_iInter_of_finite hWOpen)
    refine ⟨V, inter_subset_left.trans hBA, hV, hVOpen, ?_, ?_⟩
    · change ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) f V
      apply contDiffOn_succ_of_contDiffOn_coordinatePartials k hVOpen
      · intro i x hx
        have hDiff : DifferentiableAt ℝ f x := (interior_subset hx.1).2
        exact hasDerivAt_coordinateUpdate_of_hasFDerivAt hDiff.hasFDerivAt i
      · exact fun i => (hWSmooth i).mono fun _ hx => mem_iInter.mp hx.2 i
    · intro U hUA hUOpen hUSmooth
      have hUDB : U ⊆ B := by
        apply interior_maximal _ hUOpen
        intro x hx
        have hk : ((k + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        exact ⟨hUA hx, (hUSmooth.contDiffAt (hUOpen.mem_nhds hx)).differentiableAt hk⟩
      have hUFDeriv : ContDiffOn ℝ k (fderiv ℝ f) U :=
        hUSmooth.fderiv_of_isOpen hUOpen (by exact_mod_cast Nat.le_refl (k + 1))
      intro x hx
      refine ⟨hUDB hx, mem_iInter.mpr fun i => ?_⟩
      have hi : ContDiffOn ℝ k (fun x => coordinateGradient f x i) U :=
        hUFDeriv.clm_apply contDiffOn_const
      exact hWMax i U hUDB hUOpen hi hx

/-- The maximal open smooth locus is definable for finite-dimensional
definable vector maps. -/
theorem exists_maximal_open_contDiffOn_map (S : OMinStructure) (k : ℕ) {n m : ℕ}
    {A : Set (Rn n)} {f : Rn n → Rn m} (hA : S.Definable A) (hOpen : IsOpen A)
    (hf : S.DefinableMap A f) :
    ∃ V : Set (Rn n), V ⊆ A ∧ S.Definable V ∧ IsOpen V ∧ ContDiffOn ℝ k f V ∧
      ∀ W : Set (Rn n), W ⊆ A → IsOpen W → ContDiffOn ℝ k f W → W ⊆ V := by
  choose W hWA hWDef hWOpen hWSmooth hWMax using fun i : Fin m =>
    S.exists_maximal_open_contDiffOn k hA hOpen (S.definableMap_coordinate hf i)
  let V := A ∩ ⋂ i, W i
  have hV : S.Definable V := S.definable_inter hA (S.definable_iInter_fin hWDef)
  have hVOpen : IsOpen V := hOpen.inter (isOpen_iInter_of_finite hWOpen)
  refine ⟨V, inter_subset_left, hV, hVOpen, contDiffOn_pi.mpr ?_, ?_⟩
  · intro i
    exact (hWSmooth i).mono fun _ hx => mem_iInter.mp hx.2 i
  · intro U hUA hUOpen hUSmooth x hx
    exact ⟨hUA hx, mem_iInter.mpr fun i => hWMax i U hUA hUOpen (contDiffOn_pi.mp hUSmooth i) hx⟩

/-- The maximal open smooth locus is definable for a product of two
finite-dimensional vector spaces. -/
theorem exists_maximal_open_contDiffOn_pair (S : OMinStructure) (k : ℕ) {n m l : ℕ}
    {A : Set (Rn n)} {f : Rn n → Rn m × Rn l} (hA : S.Definable A) (hOpen : IsOpen A)
    (hf : S.DefinableMap A f) :
    ∃ V : Set (Rn n), V ⊆ A ∧ S.Definable V ∧ IsOpen V ∧ ContDiffOn ℝ k f V ∧
      ∀ W : Set (Rn n), W ⊆ A → IsOpen W → ContDiffOn ℝ k f W → W ⊆ V := by
  have hfst : S.DefinableMap A (Prod.fst ∘ f) :=
    S.definable_comp hf (S.definableMap_coordinateEmbedding (Fin.castAddEmb l) S.definable_univ)
      (mapsTo_univ _ _)
  have hsnd : S.DefinableMap A (Prod.snd ∘ f) :=
    S.definable_comp hf (S.definableMap_coordinateEmbedding (Fin.natAddEmb m) S.definable_univ)
      (mapsTo_univ _ _)
  obtain ⟨U, hUA, hU, hUOpen, hUSmooth, hUMax⟩ := S.exists_maximal_open_contDiffOn_map k hA hOpen hfst
  obtain ⟨W, _, hW, hWOpen, hWSmooth, hWMax⟩ := S.exists_maximal_open_contDiffOn_map k hA hOpen hsnd
  refine ⟨U ∩ W, inter_subset_left.trans hUA, S.definable_inter hU hW, hUOpen.inter hWOpen, ?_, ?_⟩
  · exact (hUSmooth.mono inter_subset_left).prodMk (hWSmooth.mono inter_subset_right)
  · intro V hVA hVOpen hVSmooth x hx
    exact ⟨hUMax V hVA hVOpen hVSmooth.fst hx, hWMax V hVA hVOpen hVSmooth.snd hx⟩

end LeanOMIN.OMinStructure
