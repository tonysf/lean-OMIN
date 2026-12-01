import LeanOMIN.Chapter6.SmoothDefiningEquations
import LeanOMIN.Chapter6.SmoothDecomposition
import LeanOMIN.Chapter3.LocallyClosed
import LeanOMIN.Chapter3.ClosureDimension
import LeanOMIN.Chapter3.FiniteDimensionUnion

open Set Filter Function
open scoped Topology

namespace LeanOMIN

private abbrev HasClosedSetEquation (S : OMinStructure) (k : ℕ) {n : ℕ} (F : Set (Rn n)) : Prop :=
  ∃ f : Rn n → ℝ, S.DefinableMap (univ : Set (Rn n)) f ∧ Continuous f ∧
    ContDiffOn ℝ k f Fᶜ ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ {x | f x = 0} = F

private theorem hasClosedSetEquation_empty (S : OMinStructure) (k n : ℕ) :
    HasClosedSetEquation S k (∅ : Set (Rn n)) := by
  refine ⟨fun _ => 1, S.definable_const _ 1 S.definable_univ, continuous_const, contDiffOn_const,
    fun _ => ⟨zero_le_one, le_rfl⟩, ?_⟩
  simp

private theorem hasClosedSetEquation_of_dim (S : OMinStructure) (k n : ℕ) :
    ∀ d : ℕ, ∀ F : Set (Rn n), S.Definable F → IsClosed F → S.dim F = (d : WithBot ℕ) →
      HasClosedSetEquation S k F := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro F hFDef hFClosed hDim
    obtain ⟨D, hAdapt, hSmooth, _⟩ := S.hasSmoothCellDecomposition k n [F] (by simpa using hFDef)
    let contained := {C | C ∈ D.cells ∧ C.carrier ⊆ F}
    let remainder (C : CellOf S.Definable n) :=
      if C.shape.dim = d then closure C.carrier \ C.carrier else closure C.carrier
    let Z := ⋃ C ∈ contained, remainder C
    have hContained : contained.Finite := D.cells.finite_toSet.subset (fun _ hC => hC.1)
    have hRSub (C : CellOf S.Definable n) : remainder C ⊆ closure C.carrier := by
      by_cases h : C.shape.dim = d
      · simp only [remainder, if_pos h]
        exact diff_subset
      · simp only [remainder, if_neg h]
        exact Subset.rfl
    have hRDef (C : CellOf S.Definable n) : S.Definable (remainder C) := by
      by_cases h : C.shape.dim = d
      · simpa only [remainder, if_pos h] using
          S.definable_inter (S.definableClosure C.definable) (S.definable_compl C.definable)
      · simpa only [remainder, if_neg h] using S.definableClosure C.definable
    have hRClosed (C : CellOf S.Definable n) : IsClosed (remainder C) := by
      by_cases h : C.shape.dim = d
      · simpa only [remainder, if_pos h, coborder, compl_compl] using
          C.isLocallyClosed.isOpen_coborder.isClosed_compl
      · simpa only [remainder, if_neg h] using isClosed_closure (s := C.carrier)
    have hZDef : S.Definable Z := S.definable_biUnion_finite hContained (fun C _ => hRDef C)
    have hZClosed : IsClosed Z := hContained.isClosed_biUnion (fun C _ => hRClosed C)
    have hZSub : Z ⊆ F := by
      intro x hx
      obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hx
      exact closure_minimal hC.2 hFClosed (hRSub C hxC)
    have hZDim : S.dim Z < (d : WithBot ℕ) := by
      apply S.dim_biUnion_finite_lt hContained (fun C _ => hRDef C)
      intro C hC
      have hCellDim := (hSmooth C hC.1).toCylindrical.dim_eq
      by_cases h : C.shape.dim = d
      · have hDimR := S.dim_closure_diff_lt C.definable C.isConnected.nonempty
        rw [hCellDim, h] at hDimR
        simpa only [remainder, if_pos h] using hDimR
      · have hDimLe : C.shape.dim ≤ d := by
          have hLe := S.dim_mono hC.2
          rw [hCellDim, hDim] at hLe
          exact WithBot.coe_le_coe.mp hLe
        have hR : remainder C = closure C.carrier := by simp only [remainder, if_neg h]
        rw [hR, S.dim_closure C.definable, hCellDim]
        exact WithBot.coe_lt_coe.mpr (lt_of_le_of_ne hDimLe h)
    have hLower : HasClosedSetEquation S k Z := by
      rcases Z.eq_empty_or_nonempty with hEmpty | hNe
      · rw [hEmpty]
        exact hasClosedSetEquation_empty S k n
      · obtain ⟨e, he, _⟩ := S.exists_dim_eq hNe
        have hLess : e < d := WithBot.coe_lt_coe.mp (by simpa only [he] using hZDim)
        exact ih e hLess Z hZDef hZClosed he
    let top := D.cells.filter (fun C => decide (C.carrier ⊆ F ∧ C.shape.dim = d))
    let topSets := top.map CellOf.carrier
    let U := Zᶜ
    have hUOpen : IsOpen U := hZClosed.isOpen_compl
    have hTop (C : CellOf S.Definable n) (hC : C ∈ top) :
        C ∈ contained ∧ C.shape.dim = d := by
      obtain ⟨hCell, hFilter⟩ := List.mem_filter.mp hC
      have hc := of_decide_eq_true hFilter
      exact ⟨⟨hCell, hc.1⟩, hc.2⟩
    have hEquationTop (A : Set (Rn n)) (hA : A ∈ topSets) :
        ∃ g : Rn n → ℝ, S.DefinableMap (univ : Set (Rn n)) g ∧ ContDiffOn ℝ k g U ∧
          (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ {x | g x = 0} = A := by
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hA
      obtain ⟨g, hg, hgDiff, hgBounds, hgZeros⟩ :=
        (hSmooth C (hTop C hC).1.1).exists_definable_smooth_defining_equation
      refine ⟨g, hg, hgDiff.mono ?_, hgBounds, hgZeros⟩
      intro x hx hBoundary
      have hR : x ∈ remainder C := by simpa only [remainder, if_pos (hTop C hC).2] using hBoundary
      exact hx (mem_iUnion₂.mpr ⟨C, (hTop C hC).1, hR⟩)
    obtain ⟨g, hg, hgDiff, hgBounds, hgZeros⟩ :=
      S.exists_smooth_defining_equation_sUnion_list hEquationTop
    obtain ⟨h, hh, hhCont, hhDiff, hhBounds, hhZeros⟩ := hLower
    have hZeroH (x : Rn n) : h x = 0 ↔ x ∈ Z := by rw [← hhZeros]; rfl
    have hZeroG (x : Rn n) : g x = 0 ↔ x ∈ ⋃₀ {A | A ∈ topSets} := by rw [← hgZeros]; rfl
    refine ⟨fun x => g x * h x, OMinStructure.definableMap_mul hg hh, ?_,
      (hgDiff.mul hhDiff).mono (compl_subset_compl.mpr hZSub), ?_, ?_⟩
    · apply continuous_iff_continuousAt.mpr
      intro x
      by_cases hx : x ∈ Z
      · have hAtZero := (hZeroH x).mpr hx
        have hLim : Tendsto h (𝓝 x) (𝓝 0) := by
          rw [← hAtZero]
          exact hhCont.continuousAt.tendsto
        have hProd : Tendsto (fun y => g y * h y) (𝓝 x) (𝓝 0) :=
          squeeze_zero (fun y => mul_nonneg (hgBounds y).1 (hhBounds y).1)
            (fun y => mul_le_of_le_one_left (hhBounds y).1 (hgBounds y).2) hLim
        change Tendsto (fun y => g y * h y) (𝓝 x) (𝓝 (g x * h x))
        rwa [hAtZero, mul_zero]
      · exact (hgDiff.continuousOn.continuousAt (hUOpen.mem_nhds hx)).mul hhCont.continuousAt
    · intro x
      exact ⟨mul_nonneg (hgBounds x).1 (hhBounds x).1,
        (mul_le_of_le_one_left (hhBounds x).1 (hgBounds x).2).trans (hhBounds x).2⟩
    · ext x
      change g x * h x = 0 ↔ x ∈ F
      rw [mul_eq_zero, hZeroG, hZeroH]
      constructor
      · rintro (hG | hZ)
        · obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hG
          obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hA
          exact (hTop C hC).1.2 hxA
        · exact hZSub hZ
      · intro hx
        by_cases hxZ : x ∈ Z
        · exact Or.inr hxZ
        · obtain ⟨C, hC, hxC⟩ := D.cover x
          have hCF : C.carrier ⊆ F := (hAdapt F (by simp) C hC).resolve_right
            (fun hdis => disjoint_left.mp hdis hxC hx)
          have hCDim : C.shape.dim = d := by
            by_contra hDim
            have hxR : x ∈ remainder C := by
              simpa only [remainder, if_neg hDim] using (subset_closure hxC)
            exact hxZ (mem_iUnion₂.mpr ⟨C, ⟨hC, hCF⟩, hxR⟩)
          have hCTop : C ∈ top := List.mem_filter.mpr ⟨hC, decide_eq_true ⟨hCF, hCDim⟩⟩
          exact Or.inl (mem_sUnion.mpr ⟨C.carrier, List.mem_map.mpr ⟨C, hCTop, rfl⟩, hxC⟩)

/-- Coste 6.17. A closed definable set has a globally continuous definable
equation, taking values in `[0,1]`, that is smooth off the zero set. -/
theorem OMinStructure.exists_continuous_smooth_defining_equation (S : OMinStructure) (k : ℕ) {n : ℕ}
    {F : Set (Rn n)} (hF : S.Definable F) (hClosed : IsClosed F) :
    ∃ f : Rn n → ℝ, S.DefinableMap (univ : Set (Rn n)) f ∧ Continuous f ∧
      ContDiffOn ℝ k f Fᶜ ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ {x | f x = 0} = F := by
  rcases F.eq_empty_or_nonempty with rfl | hNe
  · exact hasClosedSetEquation_empty S k n
  · obtain ⟨d, hDim, _⟩ := S.exists_dim_eq hNe
    exact hasClosedSetEquation_of_dim S k n d F hF hClosed hDim

end LeanOMIN
