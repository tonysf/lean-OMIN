import LeanOMIN.Chapter2.CellRefinement
import LeanOMIN.Chapter2.LineRefinement
import LeanOMIN.Chapter2.PiecewiseContinuityStep
import LeanOMIN.Chapter2.SharedPrefix
import LeanOMIN.Chapter2.UniformFinitenessStep

open Set

namespace LeanOMIN

/-- Take the union of the fiberwise frontiers of a finite family. -/
def fiberFrontierUnion {m : ℕ} : List (Set (Rn (m + 1))) → Set (Rn (m + 1))
  | [] => ∅
  | A :: rest => fiberFrontier A ∪ fiberFrontierUnion rest

theorem fiberFrontier_subset_union {m : ℕ} {sets : List (Set (Rn (m + 1)))}
    {A : Set (Rn (m + 1))} (hA : A ∈ sets) :
    fiberFrontier A ⊆ fiberFrontierUnion sets := by
  induction sets with
  | nil => simp at hA
  | cons B rest ih =>
    rcases List.mem_cons.mp hA with rfl | hA
    · exact subset_union_left
    · exact (ih hA).trans subset_union_right

theorem OMinStructure.definableFiberFrontierUnion (S : OMinStructure) {m : ℕ}
    (sets : List (Set (Rn (m + 1)))) (hsets : ∀ A ∈ sets, S.Definable A) :
    S.Definable (fiberFrontierUnion sets) := by
  induction sets with
  | nil => exact S.definable_empty
  | cons A rest ih =>
    exact S.definable_union (S.definableFiberFrontier (hsets A List.mem_cons_self))
      (ih fun B hB => hsets B (List.mem_cons_of_mem _ hB))

theorem OMinStructure.finiteFiberFrontierUnion (S : OMinStructure) {m : ℕ}
    (sets : List (Set (Rn (m + 1)))) (hsets : ∀ A ∈ sets, S.Definable A) (x : Rn m) :
    (realFiber (fiberFrontierUnion sets) x).Finite := by
  induction sets with
  | nil =>
    have h : realFiber (fiberFrontierUnion ([] : List (Set (Rn (m + 1))))) x = ∅ := by
      ext t
      simp [realFiber, fiberFrontierUnion]
    rw [h]
    exact finite_empty
  | cons A rest ih =>
    have he : realFiber (fiberFrontierUnion (A :: rest)) x =
        realFiber (fiberFrontier A) x ∪ realFiber (fiberFrontierUnion rest) x := rfl
    rw [he]
    exact (S.finiteFiberFrontier (hsets A List.mem_cons_self) x).union
      (ih fun B hB => hsets B (List.mem_cons_of_mem _ hB))

private theorem mem_realFiber_graphScalar {m : ℕ} {C : Set (Rn m)} {f : Rn m → ℝ}
    {x : Rn m} {t : ℝ} :
    t ∈ realFiber (graphCell C (fun y => scalarToRn1 (f y))) x ↔ x ∈ C ∧ t = f x := by
  change Fin.append x (scalarToRn1 t) ∈ graphCell C (fun y => scalarToRn1 (f y)) ↔ x ∈ C ∧ t = f x
  simp only [fin_append_mem_graphCell]
  exact and_congr_right (fun _ => realEquivRn1.injective.eq_iff)

private theorem subset_of_fin_append_scalar {m : ℕ} {P Q : Set (Rn (m + 1))}
    (h : ∀ x t, Fin.append x (scalarToRn1 t) ∈ P → Fin.append x (scalarToRn1 t) ∈ Q) :
    P ⊆ Q := by
  intro z hz
  rw [← fin_append_scalar_split z] at hz ⊢
  exact h _ _ hz

private theorem prefixProjection_subset_of_scalar {m : ℕ} {P : Set (Rn (m + 1))}
    {C : Set (Rn m)} (h : ∀ x t, Fin.append x (scalarToRn1 t) ∈ P → x ∈ C) :
    prefixProjection m 1 P ⊆ C := by
  rintro x ⟨t, ht⟩
  rw [← scalarToRn1_rn1ToScalar t] at ht
  exact h x _ ht

/-- Lift a refined decomposition by stacking graphs and bands, retaining the ordered
boundary sections and their stacks on each base cell. The caller specifies the regularity of
sections and the properties of the base and lifted cells. -/
theorem OMinStructure.cellDecomposition_step_with_stack_data (S : OMinStructure)
    [DefinableRealField S] {m : ℕ} (P : CdcdOf S.Definable m → Prop)
    (BaseCell : CellOf S.Definable m → Prop) (TopCell : CellOf S.Definable (m + 1) → Prop)
    (OnBase : CellOf S.Definable m → (Rn m → ℝ) → Prop)
    (buildStack : ∀ {C : CellOf S.Definable m} {k : ℕ} {f : Fin k → Rn m → ℝ},
      BaseCell C → (∀ j, S.DefinableMap C.carrier (f j)) → (∀ j, OnBase C (f j)) →
      (∀ x ∈ C.carrier, StrictMono (fun j => f j x)) →
      ∃ D : SplitStack C f, ∀ c ∈ D.cells, TopCell c.core)
    (hUniform : S.HasUniformFiniteness m)
    (refineBase : ∀ (sets : List (Set (Rn m))) (maps : List (Set (Rn m) × (Rn m → ℝ))),
      (∀ A ∈ sets, S.Definable A) →
      (∀ p ∈ maps, S.Definable p.1 ∧ S.DefinableMap p.1 p.2) →
      ∃ D : CdcdOf S.Definable m, D.AdaptedTo (sets ++ maps.map Prod.fst) ∧
        (∀ c ∈ D.cells, BaseCell c) ∧ P D ∧
        ∀ p ∈ maps, ∀ c ∈ D.cells, c.carrier ⊆ p.1 → OnBase c p.2)
    (sets : List (Set (Rn (m + 1)))) (hsets : ∀ A ∈ sets, S.Definable A) :
    ∃ (D : SplitCdcdOf S.Definable m 1) (B : CdcdOf S.Definable m)
      (k : {b // b ∈ B.cells} → ℕ)
      (cut : ∀ b : {b // b ∈ B.cells}, Fin (k b) → Rn m → ℝ)
      (stack : ∀ b : {b // b ∈ B.cells}, SplitStack b.val (cut b)),
      D.AdaptedTo sets ∧ (∀ c ∈ D.cells, TopCell c.core) ∧ P B ∧
      (∀ b ∈ B.cells, BaseCell b) ∧ D.cells = B.cells.attach.flatMap (fun b => (stack b).cells) ∧
      (∀ b i, S.DefinableMap b.val.carrier (cut b i)) ∧ (∀ b i, OnBase b.val (cut b i)) ∧
      (∀ b x, x ∈ b.val.carrier → StrictMono (fun i => cut b i x)) ∧
      ∀ b x, x ∈ b.val.carrier → ∀ t,
        Fin.append x (scalarToRn1 t) ∈ fiberFrontierUnion sets ↔ ∃ i, t = cut b i x := by
  classical
  let F : Set (Rn (m + 1)) := fiberFrontierUnion sets
  have hF : S.Definable F := S.definableFiberFrontierUnion sets hsets
  have hFin : ∀ x : Rn m, Finite {t : ℝ // Fin.append x (scalarToRn1 t) ∈ F} :=
    S.finiteFiberFrontierUnion sets hsets
  obtain ⟨N, hN⟩ := hUniform hF hFin
  let levels (k : ℕ) : Set (Rn m) := {x | fiberCard F x = k}
  let cut (k : ℕ) (j : Fin k) := orderedFiberFunction F j
  let graph (k : ℕ) (j : Fin k) := graphCell (levels k) (fun x => scalarToRn1 (cut k j x))
  let gap (k : ℕ) (j : Fin (k + 1)) := gapFamily (levels k) (cut k) j
  let test (A T : Set (Rn (m + 1))) : Set (Rn m) := {x | realFiber T x ⊆ realFiber A x}
  let probes (k : ℕ) (A : Set (Rn (m + 1))) :=
    List.ofFn (fun j => test A (graph k j)) ++ List.ofFn (fun j => test A (gap k j))
  let testsFor (k : ℕ) := levels k :: sets.flatMap (probes k)
  let tests := (List.range (N + 1)).flatMap testsFor
  let maps := (List.range N).map (fun j => (orderedFiberDomain F j, orderedFiberFunction F j))
  have hLevel (k : ℕ) : S.Definable (levels k) := definable_fiberCard_eq hF hFin k
  have hRankDom (k : ℕ) (j : Fin k) : levels k ⊆ orderedFiberDomain F j := by
    intro x hx
    apply (mem_orderedFiberDomain_iff_card (hFin x)).mpr
    change j.val < fiberCard F x
    rw [show fiberCard F x = k from hx]
    exact j.isLt
  have hCut (k : ℕ) (j : Fin k) : S.DefinableMap (levels k) (cut k j) :=
    S.definable_restrict (hRankDom k j) (hLevel k) (definable_orderedFiberFunction hF hFin j)
  have hTests : ∀ T ∈ tests, S.Definable T := by
    intro T hT
    obtain ⟨k, _, hT⟩ := List.mem_flatMap.mp hT
    rcases List.mem_cons.mp hT with rfl | hT
    · exact hLevel k
    obtain ⟨A, hA, hT⟩ := List.mem_flatMap.mp hT
    rcases List.mem_append.mp hT with hT | hT
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hT
      exact S.definableFiberSubsetLocus (hsets A hA)
        (S.definableGraphCell (OMinStructure.definableMap_scalarToRn1_iff.mpr (hCut k j)))
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hT
      exact S.definableFiberSubsetLocus (hsets A hA) (S.definable_gapFamily (hLevel k) (hCut k) j)
  have hMaps : ∀ p ∈ maps, S.Definable p.1 ∧ S.DefinableMap p.1 p.2 := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨definable_orderedFiberDomain hF j, definable_orderedFiberFunction hF hFin j⟩
  obtain ⟨D, hadapt, hCells, hP, hCont⟩ := refineBase tests maps hTests hMaps
  let Base := {C // C ∈ D.cells}
  let center (C : Base) : Rn m := Classical.choose C.val.isConnected.1
  have hCenter (C : Base) : center C ∈ C.val.carrier := Classical.choose_spec C.val.isConnected.1
  let k (C : Base) := fiberCard F (center C)
  have hBound (C : Base) : k C ≤ N := hN (center C)
  have hAdapt (C : Base) {T : Set (Rn m)} (hT : T ∈ tests) :
      C.val.carrier ⊆ T ∨ Disjoint C.val.carrier T :=
    hadapt T (List.mem_append.mpr (Or.inl hT)) C.val C.property
  have hCard (C : Base) : C.val.carrier ⊆ levels (k C) := by
    have htest : levels (k C) ∈ tests := List.mem_flatMap.mpr
      ⟨k C, List.mem_range.mpr (Nat.lt_succ_of_le (hBound C)), List.mem_cons_self⟩
    exact (hAdapt C htest).resolve_right (fun hdis => disjoint_left.mp hdis (hCenter C) rfl)
  have hContCut (C : Base) (j : Fin (k C)) : OnBase C.val (cut (k C) j) := by
    have hj : j.val < N := j.isLt.trans_le (hBound C)
    have hm : (orderedFiberDomain F j, orderedFiberFunction F j) ∈ maps :=
      List.mem_map.mpr ⟨j.val, List.mem_range.mpr hj, rfl⟩
    exact hCont _ hm C.val C.property ((hCard C).trans (hRankDom (k C) j))
  have hMono (C : Base) (x : Rn m) (hx : x ∈ C.val.carrier) :
      StrictMono (fun j => cut (k C) j x) := by
    intro i j hij
    let e : Fin (k C) ≃ Fin (fiberCard F x) := finCongr (hCard C hx).symm
    exact strictMono_orderedFiberFunction (hFin x) (show e i < e j from hij)
  have hStack (C : Base) : ∃ T : SplitStack C.val (cut (k C)), ∀ c ∈ T.cells, TopCell c.core :=
    buildStack (hCells C.val C.property)
      (fun j => S.definable_restrict (hCard C) C.val.definable (hCut (k C) j))
      (hContCut C) (hMono C)
  let stack (C : Base) : SplitStack C.val (cut (k C)) := Classical.choose (hStack C)
  let cells := D.cells.attach.flatMap (fun C => (stack C).cells)
  have hCover (z : Rn (m + 1)) : ∃ c ∈ cells, z ∈ c.core.carrier := by
    let x := (splitAtEquiv m 1 z).1
    obtain ⟨C, hC, hx⟩ := D.cover x
    let b : Base := ⟨C, hC⟩
    obtain ⟨c, hc, hz⟩ := (stack b).cover hx (hMono b x hx) (rn1ToScalar (splitAtEquiv m 1 z).2)
    exact ⟨c, List.mem_flatMap.mpr ⟨b, List.mem_attach _ _, hc⟩, fin_append_scalar_split z ▸ hz⟩
  have hDisjoint : cells.Pairwise (fun c d => Disjoint c.core.carrier d.core.carrier) := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun C _ => (stack C).pairwise_disjoint (hMono C), ?_⟩
    have hPair : D.cells.attach.Pairwise (fun a b => Disjoint a.val.carrier b.val.carrier) := by
      rw [← List.pairwise_map, List.attach_map_val, List.pairwise_map]
      exact D.disjoint
    exact hPair.imp fun hdis c hc d hd => disjoint_of_fin_append_scalar
      (fun _ _ hxc hxd => disjoint_left.mp hdis ((stack _).base_mem hc hxc) ((stack _).base_mem hd hxd))
  let result : SplitCdcdOf S.Definable m 1 := ⟨cells, hCover, hDisjoint⟩
  refine ⟨result, D, k, fun C => cut (k C), stack, ?_, ?_, hP, hCells, rfl, ?_, hContCut, hMono, ?_⟩
  · intro A hA c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    obtain ⟨C, _, hd⟩ := List.mem_flatMap.mp hd
    have htest (T : Set (Rn (m + 1))) (hT : test A T ∈ probes (k C) A) :
        test A T ∈ tests := List.mem_flatMap.mpr
      ⟨k C, List.mem_range.mpr (Nat.lt_succ_of_le (hBound C)),
        List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨A, hA, hT⟩)⟩
    rcases (stack C).mem_cells_iff.mp hd with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · apply subset_or_disjoint_of_fiberSubsetLocus (B := graph (k C) j) (C := C.val.carrier)
      · apply subset_of_fin_append_scalar
        intro x t hz
        obtain ⟨hx, ht⟩ := ((stack C).mem_graph j x t).mp hz
        exact mem_realFiber_graphScalar.mpr ⟨hCard C hx, ht⟩
      · exact prefixProjection_subset_of_scalar fun x t hz => ((stack C).mem_graph j x t).mp hz |>.1
      · exact hAdapt C (htest _ (List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨j, rfl⟩))))
      · intro x hx
        by_cases h : cut (k C) j x ∈ realFiber A x
        · exact Or.inl fun t ht => (mem_realFiber_graphScalar.mp ht).2.symm ▸ h
        · exact Or.inr (disjoint_left.mpr fun t ht hA' => h ((mem_realFiber_graphScalar.mp ht).2 ▸ hA'))
    · apply subset_or_disjoint_of_fiberSubsetLocus (B := gap (k C) j) (C := C.val.carrier)
      · apply subset_of_fin_append_scalar
        intro x t hz
        obtain ⟨hx, ht⟩ := ((stack C).mem_gap j x t).mp hz
        exact fin_append_mem_gapFamily.mpr ⟨hCard C hx, ht⟩
      · exact prefixProjection_subset_of_scalar fun x t hz => ((stack C).mem_gap j x t).mp hz |>.1
      · exact hAdapt C (htest _ (List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨j, rfl⟩))))
      · intro x hx
        change realFiber (gapFamily (levels (k C)) (cut (k C)) j) x ⊆ _ ∨ Disjoint _ _
        rw [realFiber_gapFamily_of_mem (hCard C hx)]
        apply realFiber_subset_or_disjoint_of_avoids_frontier (isPreconnected_cutGap _ _)
        intro t ht hAfront
        have hfront : Fin.append x (scalarToRn1 t) ∈ F := fiberFrontier_subset_union hA hAfront
        obtain ⟨i, hi, he⟩ := (fin_append_mem_iff_exists_orderedFiberFunction (hFin x)).mp hfront
        rw [show fiberCard F x = k C from hCard C hx] at hi
        exact disjoint_left.mp (cutGap_disjoint_range _ j) ht ⟨⟨i, hi⟩, he.symm⟩
  · intro c hc
    obtain ⟨C, _, hc⟩ := List.mem_flatMap.mp hc
    exact Classical.choose_spec (hStack C) c hc
  · intro C j
    exact S.definable_restrict (hCard C) C.val.definable (hCut (k C) j)
  · intro C x hx t
    rw [fin_append_mem_iff_exists_orderedFiberFunction (hFin x)]
    rw [show fiberCard F x = k C from hCard C hx]
    exact ⟨fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩, fun ⟨i, he⟩ => ⟨i.val, i.isLt, he⟩⟩

/-- Lift a refined decomposition by stacking graphs and bands. The caller supplies
the required properties of the base cells and boundary sections, together with a
stack construction that gives the desired property of the resulting cells. -/
theorem OMinStructure.cellDecomposition_step_with_stacks (S : OMinStructure)
    [DefinableRealField S] {m : ℕ} (P : CdcdOf S.Definable m → Prop)
    (BaseCell : CellOf S.Definable m → Prop) (TopCell : CellOf S.Definable (m + 1) → Prop)
    (OnBase : CellOf S.Definable m → (Rn m → ℝ) → Prop)
    (buildStack : ∀ {C : CellOf S.Definable m} {k : ℕ} {f : Fin k → Rn m → ℝ},
      BaseCell C → (∀ j, S.DefinableMap C.carrier (f j)) → (∀ j, OnBase C (f j)) →
      (∀ x ∈ C.carrier, StrictMono (fun j => f j x)) →
      ∃ D : SplitStack C f, ∀ c ∈ D.cells, TopCell c.core)
    (hUniform : S.HasUniformFiniteness m)
    (refineBase : ∀ (sets : List (Set (Rn m))) (maps : List (Set (Rn m) × (Rn m → ℝ))),
      (∀ A ∈ sets, S.Definable A) →
      (∀ p ∈ maps, S.Definable p.1 ∧ S.DefinableMap p.1 p.2) →
      ∃ D : CdcdOf S.Definable m, D.AdaptedTo (sets ++ maps.map Prod.fst) ∧
        (∀ c ∈ D.cells, BaseCell c) ∧ P D ∧
        ∀ p ∈ maps, ∀ c ∈ D.cells, c.carrier ⊆ p.1 → OnBase c p.2)
    (sets : List (Set (Rn (m + 1)))) (hsets : ∀ A ∈ sets, S.Definable A) :
    ∃ D : SplitCdcdOf S.Definable m 1, D.AdaptedTo sets ∧
      (∀ c ∈ D.cells, TopCell c.core) ∧
      ∃ B : CdcdOf S.Definable m, P B ∧
        ∀ c ∈ D.toCdcd.cells, ∃ b ∈ B.cells, prefixProjection m 1 c.carrier = b.carrier := by
  obtain ⟨D, B, _, _, stack, hAdapt, hTop, hP, _, hCells, _, _, hMono, _⟩ :=
    S.cellDecomposition_step_with_stack_data P BaseCell TopCell OnBase buildStack hUniform
      refineBase sets hsets
  refine ⟨D, hAdapt, hTop, B, hP, ?_⟩
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  rw [hCells] at hd
  obtain ⟨b, _, hd⟩ := List.mem_flatMap.mp hd
  exact ⟨b.val, b.property, (stack b).prefixProjection_eq_base (hMono b) hd⟩

/-- Coste 2.10's induction step with a common base decomposition. The base is refined by
boundary-fiber size, continuity of ordered boundary sections, and membership tests for
the graphs and gaps. Its invariant and the projection of each stack cell are retained. -/
theorem OMinStructure.cellDecomposition_step_with_invariant (S : OMinStructure)
    [DefinableRealField S] {m : ℕ} (P : CdcdOf S.Definable m → Prop)
    (hUniform : S.HasUniformFiniteness m)
    (refineBase : ∀ (sets : List (Set (Rn m))) (maps : List (Set (Rn m) × (Rn m → ℝ))),
      (∀ A ∈ sets, S.Definable A) →
      (∀ p ∈ maps, S.Definable p.1 ∧ S.DefinableMap p.1 p.2) →
      ∃ D : CdcdOf S.Definable m, D.AdaptedTo (sets ++ maps.map Prod.fst) ∧
        (∀ c ∈ D.cells, IsCylindricalCell S c) ∧ P D ∧
        ∀ p ∈ maps, ∀ c ∈ D.cells, c.carrier ⊆ p.1 → ContinuousOn p.2 c.carrier)
    (sets : List (Set (Rn (m + 1)))) (hsets : ∀ A ∈ sets, S.Definable A) :
    ∃ D : SplitCdcdOf S.Definable m 1, D.AdaptedTo sets ∧
      (∀ c ∈ D.cells, IsCylindricalCell S c.core) ∧
      ∃ B : CdcdOf S.Definable m, P B ∧
        ∀ c ∈ D.toCdcd.cells, ∃ b ∈ B.cells, prefixProjection m 1 c.carrier = b.carrier := by
  apply S.cellDecomposition_step_with_stacks P (IsCylindricalCell S) (IsCylindricalCell S)
    (fun c f => ContinuousOn f c.carrier) ?_ hUniform refineBase sets hsets
  intro C k f hC hf hCont hMono
  let D := SplitStack.ofCuts hC hf hCont hMono
  exact ⟨D, fun _ hc => D.cylindrical hc⟩

/-- The cell-decomposition step with a base refinement and the last-coordinate selectors. -/
theorem OMinStructure.cellDecomposition_step (S : OMinStructure) [DefinableRealField S] {m : ℕ}
    (hUniform : S.HasUniformFiniteness m)
    (refineBase : ∀ (sets : List (Set (Rn m))) (maps : List (Set (Rn m) × (Rn m → ℝ))),
      (∀ A ∈ sets, S.Definable A) →
      (∀ p ∈ maps, S.Definable p.1 ∧ S.DefinableMap p.1 p.2) →
      ∃ D : CdcdOf S.Definable m, D.AdaptedTo (sets ++ maps.map Prod.fst) ∧
        (∀ c ∈ D.cells, IsCylindricalCell S c) ∧
        ∀ p ∈ maps, ∀ c ∈ D.cells, c.carrier ⊆ p.1 → ContinuousOn p.2 c.carrier)
    (sets : List (Set (Rn (m + 1)))) (hsets : ∀ A ∈ sets, S.Definable A) :
    ∃ D : SplitCdcdOf S.Definable m 1, D.AdaptedTo sets ∧
      ∀ c ∈ D.cells, IsCylindricalCell S c.core := by
  obtain ⟨D, hadapt, hCells, _⟩ := S.cellDecomposition_step_with_invariant (fun _ => True) hUniform
    (fun targets maps htargets hmaps => by
      obtain ⟨B, hAdapt, hRec, hCont⟩ := refineBase targets maps htargets hmaps
      exact ⟨B, hAdapt, hRec, trivial, hCont⟩) sets hsets
  exact ⟨D, hadapt, hCells⟩

/-- Coste 2.10 in the plane, using the proved finiteness bound and line refinement. -/
theorem OMinStructure.cellDecomposition_two (S : OMinStructure) [DefinableRealField S]
    (sets : List (Set (Rn 2))) (hsets : ∀ A ∈ sets, S.Definable A) :
    ∃ D : SplitCdcdOf S.Definable 1 1, D.AdaptedTo sets ∧
      ∀ c ∈ D.cells, IsCylindricalCell S c.core :=
  S.cellDecomposition_step S.hasUniformFiniteness_one S.cellDecomposition_one_refined sets hsets

/-- The cell-decomposition step using the preceding dimension's decomposition and
piecewise continuity. The output retains the last-coordinate selectors. -/
theorem OMinStructure.cellDecomposition_step_of_lowerDimensions (S : OMinStructure)
    [DefinableRealField S] {m : ℕ} (hUniform : S.HasUniformFiniteness m)
    (hCD : S.HasRecursiveCellDecomposition m) (hPC : S.HasRecursivePiecewiseContinuity m)
    (sets : List (Set (Rn (m + 1)))) (hsets : ∀ A ∈ sets, S.Definable A) :
    ∃ D : SplitCdcdOf S.Definable m 1, D.AdaptedTo sets ∧
      ∀ c ∈ D.cells, IsCylindricalCell S c.core :=
  S.cellDecomposition_step hUniform
    (S.cellDecomposition_refined hCD (fun hA hf => hPC hA hf)) sets hsets

/-- Forgetting selectors yields the recursive decomposition premise in the next dimension. -/
theorem OMinStructure.hasRecursiveCellDecomposition_step (S : OMinStructure)
    [DefinableRealField S] {m : ℕ} (hUniform : S.HasUniformFiniteness m)
    (hCD : S.HasRecursiveCellDecomposition m) (hPC : S.HasRecursivePiecewiseContinuity m) :
    S.HasRecursiveCellDecomposition (m + 1) := by
  intro sets hsets
  obtain ⟨D, hadapt, hCells⟩ := S.cellDecomposition_step_of_lowerDimensions hUniform hCD hPC sets hsets
  refine ⟨D.toCdcd, hadapt, ?_⟩
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  exact hCells e he

/-- The successor decomposition projects onto a shared prefix decomposition at every level. -/
theorem OMinStructure.hasSharedPrefixCellDecomposition_step (S : OMinStructure)
    [DefinableRealField S] {m : ℕ} (hUniform : S.HasUniformFiniteness m)
    (hCD : S.HasSharedPrefixCellDecomposition m) (hPC : S.HasRecursivePiecewiseContinuity m) :
    S.HasSharedPrefixCellDecomposition (m + 1) := by
  intro sets hsets
  obtain ⟨D, hadapt, hCells, B, hBase, hProjection⟩ :=
    S.cellDecomposition_step_with_invariant CdcdOf.HasSharedPrefixes hUniform
      (S.cellDecomposition_refined_with_invariant CdcdOf.HasSharedPrefixes hCD
        (fun hA hf => hPC hA hf)) sets hsets
  refine ⟨D.toCdcd, hadapt, ?_, .succ (B := B) hBase hProjection⟩
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  exact hCells e he

end LeanOMIN
