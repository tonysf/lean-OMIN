import LeanOMIN.Chapter6.ContinuousPartials
import LeanOMIN.Chapter6.DenseOpenPartials

open Set
open scoped ENNReal

namespace LeanOMIN.OMinStructure

/-- Coste 6.8. A definable scalar map on an open domain is `C^k` on a
definable open subset whose complement has smaller ambient dimension. -/
theorem exists_open_contDiffOn_small_complement (S : OMinStructure) (k : ℕ) {n : ℕ}
    {A : Set (Rn n)} {f : Rn n → ℝ} (hA : S.Definable A) (hOpen : IsOpen A)
    (hf : S.DefinableMap A f) :
    ∃ V : Set (Rn n), V ⊆ A ∧ S.Definable V ∧ IsOpen V ∧
      S.dim (A \ V) < (n : WithBot ℕ) ∧ ContDiffOn ℝ k f V := by
  induction k generalizing A f with
  | zero =>
    obtain ⟨V, hSub, hV, hOpenV, hDim, hCont⟩ := S.exists_open_continuousOn_small_complement hA hf
    exact ⟨V, hSub, hV, hOpenV, hDim, contDiffOn_zero.mpr hCont⟩
  | succ k ih =>
    obtain ⟨V, hVA, hV, hOpenV, hDimV, hPartial⟩ := S.exists_open_coordinatePartials hA hOpen hf
    choose W hWV hW hOpenW hDimW hSmoothW using fun i : Fin n => ih hV hOpenV (hPartial i).1
    let X := V ∩ ⋂ i, W i
    have hX : S.Definable X := S.definable_inter hV (S.definable_iInter_fin hW)
    have hOpenX : IsOpen X := hOpenV.inter (isOpen_iInter_of_finite hOpenW)
    have hRemainder : A \ X ⊆ (A \ V) ∪ ⋃ i, V \ W i := by
      intro x hx
      by_cases hxV : x ∈ V
      · right
        by_contra hn
        apply hx.2
        refine ⟨hxV, mem_iInter.mpr ?_⟩
        intro i
        by_contra hxW
        exact hn (mem_iUnion_of_mem i ⟨hxV, hxW⟩)
      · exact Or.inl ⟨hx.1, hxV⟩
    have hDefVrem : S.Definable (A \ V) := S.definable_inter hA (S.definable_compl hV)
    have hDefWrem (i : Fin n) : S.Definable (V \ W i) := S.definable_inter hV (S.definable_compl (hW i))
    have hDimRem : S.dim ((A \ V) ∪ ⋃ i, V \ W i) < (n : WithBot ℕ) := by
      rw [S.dim_union hDefVrem (S.definable_iUnion_fin hDefWrem)]
      exact max_lt hDimV (S.dim_iUnion_fin_lt_ambient hDefWrem hDimW)
    refine ⟨X, inter_subset_left.trans hVA, hX, hOpenX, (S.dim_mono hRemainder).trans_lt hDimRem, ?_⟩
    change ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) f X
    exact contDiffOn_succ_of_contDiffOn_coordinatePartials k hOpenX
      (fun i x hx => (hPartial i).2 x hx.1) (fun i => (hSmoothW i).mono fun _ hx => mem_iInter.mp hx.2 i)

/-- The dense open smoothness theorem also holds for definable maps with
finite-dimensional vector values. -/
theorem exists_open_contDiffOn_map_small_complement (S : OMinStructure) (k : ℕ) {n m : ℕ}
    {A : Set (Rn n)} {f : Rn n → Rn m} (hA : S.Definable A) (hOpen : IsOpen A)
    (hf : S.DefinableMap A f) :
    ∃ V : Set (Rn n), V ⊆ A ∧ S.Definable V ∧ IsOpen V ∧
      S.dim (A \ V) < (n : WithBot ℕ) ∧ ContDiffOn ℝ k f V := by
  choose W hWA hW hOpenW hDimW hSmoothW using fun i : Fin m =>
    S.exists_open_contDiffOn_small_complement k hA hOpen
      (S.definable_comp hf (S.definableCoordinateEval i) (mapsTo_univ _ _))
  let V := A ∩ ⋂ i, W i
  have hV : S.Definable V := S.definable_inter hA (S.definable_iInter_fin hW)
  have hOpenV : IsOpen V := hOpen.inter (isOpen_iInter_of_finite hOpenW)
  have hRem : A \ V ⊆ ⋃ i, A \ W i := by
    intro x hx
    by_contra hn
    apply hx.2
    refine ⟨hx.1, mem_iInter.mpr ?_⟩
    intro i
    by_contra hxW
    exact hn (mem_iUnion_of_mem i ⟨hx.1, hxW⟩)
  refine ⟨V, inter_subset_left, hV, hOpenV, (S.dim_mono hRem).trans_lt
    (S.dim_iUnion_fin_lt_ambient (fun i => S.definable_inter hA (S.definable_compl (hW i))) hDimW), ?_⟩
  exact contDiffOn_pi.mpr fun i => (hSmoothW i).mono fun _ hx => mem_iInter.mp hx.2 i

end LeanOMIN.OMinStructure
