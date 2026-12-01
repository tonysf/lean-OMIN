import LeanOMIN.Chapter2.ContinuityLocus
import LeanOMIN.Chapter2.DefinableCellCharts
import LeanOMIN.Chapter2.GoodFiberDensity

open Set

namespace LeanOMIN

/-- Every finite list of definable sets has an adapted decomposition into recursive cells. -/
def OMinStructure.HasRecursiveCellDecomposition (S : OMinStructure) (n : ℕ) : Prop :=
  ∀ sets : List (Set (Rn n)), (∀ A ∈ sets, S.Definable A) →
    ∃ D : CdcdOf S.Definable n, D.AdaptedTo sets ∧ ∀ c ∈ D.cells, IsCylindricalCell S c

/-- Scalar-valued definable maps are continuous on pieces of a recursive decomposition. -/
def OMinStructure.HasRecursivePiecewiseContinuity (S : OMinStructure) (n : ℕ) : Prop :=
  ∀ ⦃A : Set (Rn n)⦄ ⦃f : Rn n → ℝ⦄, S.Definable A → S.DefinableMap A f →
    ∃ D : CdcdOf S.Definable n, D.AdaptedTo [A] ∧
      (∀ c ∈ D.cells, IsCylindricalCell S c) ∧
      ∀ c ∈ D.cells, c.carrier ⊆ A → ContinuousOn f c.carrier

/-- The unique cell of dimension zero gives an adapted decomposition. -/
theorem OMinStructure.hasRecursiveCellDecomposition_zero (S : OMinStructure) :
    S.HasRecursiveCellDecomposition 0 := by
  intro sets _
  let c := CellOf.zero S
  let D : CdcdOf S.Definable 0 :=
    ⟨[c], fun x => ⟨c, List.mem_cons_self, mem_univ x⟩, by simp⟩
  refine ⟨D, ?_, ?_⟩
  · intro A _ b _
    by_cases h : A.Nonempty
    · obtain ⟨x, hx⟩ := h
      refine Or.inl fun y _ => ?_
      have he : y = x := funext fun i => Fin.elim0 i
      simpa only [he] using hx
    · refine Or.inr ?_
      simp [Set.not_nonempty_iff_eq_empty.mp h]
  · intro d hd
    have he : d = c := List.mem_singleton.mp hd
    rw [he]
    exact IsCylindricalCell.zero

/-- Every scalar map on a subset of the zero-dimensional space is continuous. -/
theorem OMinStructure.hasRecursivePiecewiseContinuity_zero (S : OMinStructure) :
    S.HasRecursivePiecewiseContinuity 0 := by
  intro A f hA _
  obtain ⟨D, hAdapt, hRec⟩ := S.hasRecursiveCellDecomposition_zero [A] (by simpa using hA)
  refine ⟨D, hAdapt, hRec, fun c _ _ => ?_⟩
  obtain ⟨x, _⟩ := c.isConnected.1
  exact continuousOn_const.congr (fun y _ => congrArg f (show y = x from funext fun i => Fin.elim0 i))

/-- Transfer the continuous pieces of a pullback through a definable cell chart. -/
private theorem exists_continuousPieces_of_chart {S : OMinStructure} [DefinableRealField S]
    {n : ℕ} {A : Set (Rn n)} {f : Rn n → ℝ} (hf : S.DefinableMap A f)
    {c : CellOf S.Definable n} (hc : IsCylindricalCell S c) (hcA : c.carrier ⊆ A)
    (hlower : S.HasRecursivePiecewiseContinuity c.shape.dim) :
    ∃ pieces : List (Set (Rn n)),
      (∀ B ∈ pieces, S.Definable B ∧ B ⊆ A ∧ ContinuousOn f B) ∧
      ∀ x ∈ c.carrier, ∃ B ∈ pieces, x ∈ B := by
  obtain ⟨φ, ψ, hφ, _, _, hψ, hbij, hinv⟩ := hc.exists_definableContinuousBijectionWithInverse
  have hf' : S.DefinableMap univ (f ∘ φ) :=
    S.definable_comp hφ hf (fun _ hz => hcA (hbij.mapsTo hz))
  obtain ⟨D, _, _, hcont⟩ := hlower S.definable_univ hf'
  refine ⟨D.cells.map (fun d => φ '' d.carrier), ?_, ?_⟩
  · intro B hB
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hB
    have hsub : φ '' d.carrier ⊆ c.carrier := by
      rintro _ ⟨z, _, rfl⟩
      exact hbij.mapsTo (mem_univ z)
    have hmap : MapsTo ψ (φ '' d.carrier) d.carrier := by
      rintro _ ⟨z, hz, rfl⟩
      rwa [hinv.1 (mem_univ z)]
    have hφd : S.DefinableMap d.carrier φ :=
      S.definable_restrict (subset_univ _) d.definable hφ
    refine ⟨S.definable_image hφd, hsub.trans hcA, ?_⟩
    refine ((hcont d hd (subset_univ _)).comp (hψ.mono hsub) hmap).congr ?_
    intro x hx
    exact congrArg f (hinv.2 (hsub hx)).symm
  · intro x hx
    obtain ⟨z, _, hφz⟩ := hbij.surjOn hx
    obtain ⟨d, hd, hzd⟩ := D.cover z
    exact ⟨φ '' d.carrier, List.mem_map.mpr ⟨d, hd, rfl⟩, ⟨z, hzd, hφz⟩⟩

/-- Coste's piecewise-continuity step retains any invariant of the final recursive decomposition. -/
theorem OMinStructure.hasRecursivePiecewiseContinuity_with_invariant_of_lowerDimensions
    (S : OMinStructure) [DefinableRealField S] {n : ℕ} (P : CdcdOf S.Definable n → Prop)
    (hcontinuity : S.OpenSubsetContinuity n)
    (hdecompose : ∀ sets : List (Set (Rn n)), (∀ A ∈ sets, S.Definable A) →
      ∃ D : CdcdOf S.Definable n, D.AdaptedTo sets ∧ (∀ c ∈ D.cells, IsCylindricalCell S c) ∧ P D)
    (hlower : ∀ d < n, S.HasRecursivePiecewiseContinuity d) :
    ∀ ⦃A : Set (Rn n)⦄ ⦃f : Rn n → ℝ⦄, S.Definable A → S.DefinableMap A f →
      ∃ D : CdcdOf S.Definable n, D.AdaptedTo [A] ∧
        (∀ c ∈ D.cells, IsCylindricalCell S c) ∧
        (∀ c ∈ D.cells, c.carrier ⊆ A → ContinuousOn f c.carrier) ∧ P D := by
  classical
  intro A f hA hf
  let C := {x ∈ A | ContinuousWithinAt f A x}
  have hC : S.Definable C := S.definableContinuousWithinAtLocus hf
  obtain ⟨D, hAdapt, hCells, _⟩ := hdecompose [A, C] (by
    intro B hB
    simp at hB
    rcases hB with rfl | rfl
    · exact hA
    · exact hC)
  have hLocal (c : CellOf S.Definable n) (hc : c ∈ D.cells) (hcA : c.carrier ⊆ A) :
      ∃ L : List (Set (Rn n)),
        (∀ B ∈ L, S.Definable B ∧ B ⊆ A ∧ ContinuousOn f B) ∧
        ∀ x ∈ c.carrier, ∃ B ∈ L, x ∈ B := by
    rcases (hCells c hc).dimension_dichotomy with ⟨_, hopen⟩ | ⟨hdim, _⟩
    · have hfc := S.definable_restrict hcA c.definable hf
      obtain ⟨U, hU, _, hUopen, ⟨x, hx⟩, hcont⟩ :=
        hcontinuity c.definable hfc hopen c.isConnected.1
      have hxC : x ∈ C := ⟨hcA (hU hx),
        ((hcont x hx).continuousAt (hUopen.mem_nhds hx)).continuousWithinAt⟩
      have hcC : c.carrier ⊆ C := (hAdapt C (by simp) c hc).resolve_right
        (fun hdis => disjoint_left.mp hdis (hU hx) hxC)
      refine ⟨[c.carrier], ?_, fun y hy => ⟨c.carrier, List.mem_cons_self, hy⟩⟩
      intro B hB
      obtain rfl : B = c.carrier := List.mem_singleton.mp hB
      exact ⟨c.definable, hcA, fun y hy => (hcC hy).2.mono hcA⟩
    · exact exists_continuousPieces_of_chart hf (hCells c hc) hcA (hlower _ hdim)
  let cells := D.cells.filter (fun c => decide (c.carrier ⊆ A))
  have hFiltered (c : {c // c ∈ cells}) : c.val ∈ D.cells ∧ c.val.carrier ⊆ A := by
    have h := List.mem_filter.mp c.property
    exact ⟨h.1, of_decide_eq_true h.2⟩
  let pieces (c : {c // c ∈ cells}) := Classical.choose (hLocal c.val (hFiltered c).1 (hFiltered c).2)
  have hPieces (c : {c // c ∈ cells}) :=
    Classical.choose_spec (hLocal c.val (hFiltered c).1 (hFiltered c).2)
  let allPieces := cells.attach.flatMap pieces
  have hAll (B : Set (Rn n)) (hB : B ∈ allPieces) : S.Definable B ∧ B ⊆ A ∧ ContinuousOn f B := by
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hB
    exact (hPieces c).1 B hc
  have hCover (x : Rn n) (hx : x ∈ A) : ∃ B ∈ allPieces, x ∈ B := by
    obtain ⟨c, hc, hxc⟩ := D.cover x
    have hcA : c.carrier ⊆ A := (hAdapt A (by simp) c hc).resolve_right
      (fun hdis => disjoint_left.mp hdis hxc hx)
    let c' : {c // c ∈ cells} := ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true hcA⟩⟩
    obtain ⟨B, hB, hxB⟩ := (hPieces c').2 x hxc
    exact ⟨B, List.mem_flatMap.mpr ⟨c', List.mem_attach _ _, hB⟩, hxB⟩
  obtain ⟨E, hRefine, hRec, hInvariant⟩ := hdecompose (A :: allPieces) (by
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact hA
    · exact (hAll B hB).1)
  refine ⟨E, ?_, hRec, ?_, hInvariant⟩
  · intro B hB
    exact hRefine B (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hB)))
  · intro c hc hcA
    obtain ⟨x, hx⟩ := c.isConnected.1
    obtain ⟨B, hB, hxB⟩ := hCover x (hcA hx)
    have hsub : c.carrier ⊆ B :=
      (hRefine B (List.mem_cons_of_mem _ hB) c hc).resolve_right
        (fun hdis => disjoint_left.mp hdis hx hxB)
    exact (hAll B hB).2.2.mono hsub

/-- Coste's piecewise-continuity step from the open-domain case, recursive cell
decomposition in the ambient dimension, and piecewise continuity in lower dimensions. -/
theorem OMinStructure.hasRecursivePiecewiseContinuity_of_lowerDimensions (S : OMinStructure)
    [DefinableRealField S] {n : ℕ} (hcontinuity : S.OpenSubsetContinuity n)
    (hdecompose : S.HasRecursiveCellDecomposition n)
    (hlower : ∀ d < n, S.HasRecursivePiecewiseContinuity d) :
    S.HasRecursivePiecewiseContinuity n := by
  intro A f hA hf
  obtain ⟨D, hAdapt, hCells, hCont, _⟩ :=
    S.hasRecursivePiecewiseContinuity_with_invariant_of_lowerDimensions (fun _ => True) hcontinuity
      (fun sets hsets => by
        obtain ⟨D, hAdapt, hCells⟩ := hdecompose sets hsets
        exact ⟨D, hAdapt, hCells, trivial⟩) hlower hA hf
  exact ⟨D, hAdapt, hCells, hCont⟩

end LeanOMIN
