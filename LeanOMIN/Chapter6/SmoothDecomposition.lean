import LeanOMIN.Chapter6.DenseOpenSmoothness
import LeanOMIN.Chapter6.SmoothPieceTransport
import LeanOMIN.Chapter6.SmoothStacks

open Set
open scoped ENNReal

namespace LeanOMIN.OMinStructure

/-- Adapted `C^k` cylindrical decompositions with common prefix partitions. -/
def HasSmoothCellDecomposition (S : OMinStructure) (k n : ℕ) : Prop :=
  ∀ sets : List (Set (Rn n)), (∀ A ∈ sets, S.Definable A) →
    ∃ D : CdcdOf S.Definable n, D.AdaptedTo sets ∧
      (∀ c ∈ D.cells, IsSmoothCylindricalCell S k c) ∧ D.HasSharedPrefixes

/-- Piecewise `C^k` regularity on an adapted smooth cylindrical decomposition. -/
def HasSmoothPiecewiseContDiff (S : OMinStructure) (k n : ℕ) : Prop :=
  ∀ ⦃A : Set (Rn n)⦄ ⦃f : Rn n → ℝ⦄, S.Definable A → S.DefinableMap A f →
    ∃ D : CdcdOf S.Definable n, D.AdaptedTo [A] ∧
      (∀ c ∈ D.cells, IsSmoothCylindricalCell S k c) ∧ D.HasSharedPrefixes ∧
      ∀ c ∈ D.cells, c.carrier ⊆ A → ContDiffOnCell S k c f

theorem hasSmoothCellDecomposition_zero (S : OMinStructure) (k : ℕ) : S.HasSmoothCellDecomposition k 0 := by
  intro sets hsets
  obtain ⟨D, hadapt, hCells, hShared⟩ := S.hasSharedPrefixCellDecomposition_zero sets hsets
  refine ⟨D, hadapt, ?_, hShared⟩
  intro c hc
  cases hCells c hc
  exact .zero

theorem hasSmoothPiecewiseContDiff_zero (S : OMinStructure) (k : ℕ) : S.HasSmoothPiecewiseContDiff k 0 := by
  intro A f hA _
  obtain ⟨D, hadapt, hCells, hShared⟩ := S.hasSmoothCellDecomposition_zero k [A] (by simpa using hA)
  refine ⟨D, hadapt, hCells, hShared, ?_⟩
  intro c hc _
  have hC := hCells c hc
  exact hC.contDiffOnCell_of_dim_zero (by cases hC; rfl) f

/-- Refining the base by the piecewise smooth ordered boundary sections gives
the smooth cylindrical decomposition in the next dimension. -/
theorem hasSmoothCellDecomposition_step (S : OMinStructure) {k m : ℕ}
    (hCD : S.HasSmoothCellDecomposition k m) (hPC : S.HasSmoothPiecewiseContDiff k m) :
    S.HasSmoothCellDecomposition k (m + 1) := by
  intro sets hsets
  have hRefine := S.cellDecomposition_refined_with_property CdcdOf.HasSharedPrefixes
    (IsSmoothCylindricalCell S k) (fun c f => ContDiffOnCell S k c f) hCD
    (fun hA hf => by
      obtain ⟨D, hadapt, _, _, hSmooth⟩ := hPC hA hf
      exact ⟨D, hadapt, hSmooth⟩)
    (fun hC hSub hReg => by
      obtain ⟨T⟩ := hC.exists_chart
      exact hReg.mono T hSub)
  obtain ⟨D, hAdapt, hCells, B, hShared, hProjection⟩ :=
    S.cellDecomposition_step_with_stacks CdcdOf.HasSharedPrefixes
      (IsSmoothCylindricalCell S k) (IsSmoothCylindricalCell S k) (fun c f => ContDiffOnCell S k c f)
      (by
        intro C j f hC hf hs hMono
        exact SplitStack.exists_smooth_ofCuts hC hf hs hMono)
      (S.hasUniformFiniteness m) hRefine sets hsets
  refine ⟨D.toCdcd, hAdapt, ?_, .succ (B := B) hShared hProjection⟩
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  exact hCells e he

/-- Coste 6.7 in the ambient dimension, using smooth decomposition there
and piecewise smoothness in smaller dimensions. -/
theorem hasSmoothPiecewiseContDiff_of_lowerDimensions (S : OMinStructure) {k n : ℕ}
    (hCD : S.HasSmoothCellDecomposition k n)
    (hLower : ∀ d < n, S.HasSmoothPiecewiseContDiff k d) : S.HasSmoothPiecewiseContDiff k n := by
  classical
  intro A f hA hf
  let U := interior A
  have hU : S.Definable U := S.definableInterior hA
  have hfU : S.DefinableMap U f := S.definable_restrict interior_subset hU hf
  obtain ⟨V, hVU, hV, _, hDimV, hSmoothV⟩ :=
    S.exists_open_contDiffOn_small_complement k hU isOpen_interior hfU
  obtain ⟨D, hadapt, hCells, _⟩ := hCD [A, V] (by
    intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · exact hA
    · exact hV)
  have hLocal (c : CellOf S.Definable n) (hc : c ∈ D.cells) (hcA : c.carrier ⊆ A) :
      ∃ L : List (Set (Rn n)), (∀ B ∈ L, B ⊆ A ∧ SmoothDefinableRestriction S k f B) ∧
        ∀ x ∈ c.carrier, ∃ B ∈ L, x ∈ B := by
    have hC := hCells c hc
    rcases hC.toCylindrical.dimension_dichotomy with ⟨hdim, hopen⟩ | ⟨hdim, _⟩
    · have hCU : c.carrier ⊆ U := interior_maximal hcA hopen
      have hCV : c.carrier ⊆ V := (hadapt V (by simp) c hc).resolve_right (fun hdis => by
        have hSub : c.carrier ⊆ U \ V := fun x hx =>
          ⟨hCU hx, fun hxV => disjoint_left.mp hdis hx hxV⟩
        have hd := S.dim_mono hSub
        rw [hC.toCylindrical.dim_eq, hdim] at hd
        exact (not_le_of_gt hDimV) hd)
      refine ⟨[c.carrier], ?_, fun x hx => ⟨c.carrier, List.mem_cons_self, hx⟩⟩
      intro B hB
      obtain rfl : B = c.carrier := List.mem_singleton.mp hB
      exact ⟨hcA, SmoothDefinableRestriction.of_isOpen c.definable hopen (hSmoothV.mono hCV)⟩
    · obtain ⟨T⟩ := hC.exists_chart
      have hfT : S.DefinableMap T.domain (f ∘ T.param) :=
        S.definable_comp T.definable_param hf (fun _ hx => hcA (T.bijOn_param.mapsTo hx))
      obtain ⟨E, hAdaptE, _, _, hSmoothE⟩ := hLower _ hdim T.definable_domain hfT
      obtain ⟨L, _, hSmooth, hCover⟩ := T.exists_smooth_pieces_of_decomposition (f := f) E hAdaptE hSmoothE
      refine ⟨L, fun B hB => ⟨?_, hSmooth B hB⟩, ?_⟩
      · exact (hCover.symm ▸ subset_sUnion_of_mem hB).trans hcA
      · intro x hx
        rw [hCover] at hx
        exact mem_sUnion.mp hx
  let cells := D.cells.filter (fun c => decide (c.carrier ⊆ A))
  have hIn (c : {c // c ∈ cells}) : c.val ∈ D.cells ∧ c.val.carrier ⊆ A := by
    have h := List.mem_filter.mp c.property
    exact ⟨h.1, of_decide_eq_true h.2⟩
  choose pieces hPiece hCover using (fun c : {c // c ∈ cells} => hLocal c.val (hIn c).1 (hIn c).2)
  let allPieces := cells.attach.flatMap pieces
  have hAll (B : Set (Rn n)) (hB : B ∈ allPieces) : B ⊆ A ∧ SmoothDefinableRestriction S k f B := by
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hB
    exact hPiece c B hc
  have hAllCover (x : Rn n) (hx : x ∈ A) : ∃ B ∈ allPieces, x ∈ B := by
    obtain ⟨c, hc, hxc⟩ := D.cover x
    have hcA : c.carrier ⊆ A := (hadapt A (by simp) c hc).resolve_right
      (fun hdis => disjoint_left.mp hdis hxc hx)
    let c' : {c // c ∈ cells} := ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true hcA⟩⟩
    obtain ⟨B, hB, hxB⟩ := hCover c' x hxc
    exact ⟨B, List.mem_flatMap.mpr ⟨c', List.mem_attach _ _, hB⟩, hxB⟩
  obtain ⟨E, hAdaptE, hCellsE, hSharedE⟩ := hCD (A :: allPieces) (by
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact hA
    · exact (hAll B hB).2.definable)
  refine ⟨E, ?_, hCellsE, hSharedE, ?_⟩
  · intro B hB
    exact hAdaptE B (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hB)))
  · intro c hc hcA
    obtain ⟨x, hx⟩ := c.isConnected.1
    obtain ⟨B, hB, hxB⟩ := hAllCover x (hcA hx)
    have hSub : c.carrier ⊆ B := (hAdaptE B (List.mem_cons_of_mem _ hB) c hc).resolve_right
      (fun hdis => disjoint_left.mp hdis hx hxB)
    exact (hAll B hB).2.contDiffOnCell_of_subset (hCellsE c hc) hSub

/-- Coste 6.6 and 6.7. Smooth cylindrical decomposition and piecewise
smoothness hold for every finite order in every ambient dimension. -/
theorem smoothCellDecomposition_and_piecewiseContDiff (S : OMinStructure) (k n : ℕ) :
    S.HasSmoothCellDecomposition k n ∧ S.HasSmoothPiecewiseContDiff k n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨S.hasSmoothCellDecomposition_zero k, S.hasSmoothPiecewiseContDiff_zero k⟩
    | succ m =>
      obtain ⟨hCDm, hPCm⟩ := ih m (Nat.lt_succ_self m)
      have hCD := S.hasSmoothCellDecomposition_step hCDm hPCm
      exact ⟨hCD, S.hasSmoothPiecewiseContDiff_of_lowerDimensions hCD (fun d hd => (ih d hd).2)⟩

/-- Coste 6.6. A finite list of definable sets has an adapted smooth cylindrical decomposition. -/
theorem hasSmoothCellDecomposition (S : OMinStructure) (k n : ℕ) : S.HasSmoothCellDecomposition k n :=
  (S.smoothCellDecomposition_and_piecewiseContDiff k n).1

/-- Coste 6.7. A definable scalar map is intrinsically smooth on the cells of
an adapted smooth cylindrical decomposition. -/
theorem hasSmoothPiecewiseContDiff (S : OMinStructure) (k n : ℕ) : S.HasSmoothPiecewiseContDiff k n :=
  (S.smoothCellDecomposition_and_piecewiseContDiff k n).2

end LeanOMIN.OMinStructure
