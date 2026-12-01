import LeanOMIN.Chapter2.CylindricalCells

open Set

namespace LeanOMIN

/-- A finite collection of sets and scalar maps admits a common refinement when
the regularity of each map restricts to cells satisfying the chosen cell property. -/
theorem OMinStructure.cellDecomposition_refined_with_property (S : OMinStructure) {m : ℕ}
    (P : CdcdOf S.Definable m → Prop) (CellProperty : CellOf S.Definable m → Prop)
    (Regular : CellOf S.Definable m → (Rn m → ℝ) → Prop)
    (hdecompose : ∀ sets : List (Set (Rn m)), (∀ A ∈ sets, S.Definable A) →
      ∃ D : CdcdOf S.Definable m, D.AdaptedTo sets ∧ (∀ c ∈ D.cells, CellProperty c) ∧ P D)
    (hpc : ∀ {A : Set (Rn m)} {f : Rn m → ℝ}, S.Definable A → S.DefinableMap A f →
      ∃ D : CdcdOf S.Definable m, D.AdaptedTo [A] ∧
        ∀ c ∈ D.cells, c.carrier ⊆ A → Regular c f)
    (hrestrict : ∀ {c d : CellOf S.Definable m} {f : Rn m → ℝ},
      CellProperty c → c.carrier ⊆ d.carrier → Regular d f → Regular c f)
    (sets : List (Set (Rn m))) (maps : List (Set (Rn m) × (Rn m → ℝ)))
    (hsets : ∀ A ∈ sets, S.Definable A)
    (hmaps : ∀ p ∈ maps, S.Definable p.1 ∧ S.DefinableMap p.1 p.2) :
    ∃ D : CdcdOf S.Definable m, D.AdaptedTo (sets ++ maps.map Prod.fst) ∧
      (∀ c ∈ D.cells, CellProperty c) ∧ P D ∧
      ∀ p ∈ maps, ∀ c ∈ D.cells, c.carrier ⊆ p.1 → Regular c p.2 := by
  classical
  choose pieces hpAdapt hpRegular using
    (fun p : {p // p ∈ maps} => hpc (hmaps p.val p.property).1 (hmaps p.val p.property).2)
  let domains := sets ++ maps.map Prod.fst
  let carriers (p : {p // p ∈ maps}) := (pieces p).cells.map CellOf.carrier
  let refined := domains ++ maps.attach.flatMap carriers
  have hrefined : ∀ A ∈ refined, S.Definable A := by
    intro A hA
    rcases List.mem_append.mp hA with hA | hA
    · rcases List.mem_append.mp hA with hA | hA
      · exact hsets A hA
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA
        exact (hmaps p hp).1
    · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hA
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
      exact c.definable
  obtain ⟨D, hadapt, hCells, hP⟩ := hdecompose refined hrefined
  refine ⟨D, fun A hA => hadapt A (List.mem_append_left _ hA), hCells, hP, ?_⟩
  intro p hp c hc hsub
  let p' : {q // q ∈ maps} := ⟨p, hp⟩
  obtain ⟨x, hx⟩ := c.isConnected.1
  obtain ⟨e, he, hxe⟩ := (pieces p').cover x
  have heA : e.carrier ⊆ p.1 := (hpAdapt p' p.1 (by simp [p']) e he).resolve_right
    (fun hdis => Set.disjoint_left.mp hdis hxe (hsub hx))
  have hemem : e.carrier ∈ refined := List.mem_append_right _ <|
    List.mem_flatMap.mpr ⟨p', by simp, List.mem_map.mpr ⟨e, he, rfl⟩⟩
  have hce : c.carrier ⊆ e.carrier := (hadapt e.carrier hemem c hc).resolve_right
    (fun hdis => Set.disjoint_left.mp hdis hx hxe)
  exact hrestrict (hCells c hc) hce (hpRegular p' e he heA)

/-- Continuous refinements preserve any invariant supplied by the decomposition hypothesis. -/
theorem OMinStructure.cellDecomposition_refined_with_invariant (S : OMinStructure) {m : ℕ}
    (P : CdcdOf S.Definable m → Prop)
    (hdecompose : ∀ sets : List (Set (Rn m)), (∀ A ∈ sets, S.Definable A) →
      ∃ D : CdcdOf S.Definable m, D.AdaptedTo sets ∧
        (∀ c ∈ D.cells, IsCylindricalCell S c) ∧ P D)
    (hpc : ∀ {A : Set (Rn m)} {f : Rn m → ℝ}, S.Definable A → S.DefinableMap A f →
      ∃ D : CdcdOf S.Definable m, D.AdaptedTo [A] ∧ (∀ c ∈ D.cells, IsCylindricalCell S c) ∧
        ∀ c ∈ D.cells, c.carrier ⊆ A → ContinuousOn f c.carrier)
    (sets : List (Set (Rn m))) (maps : List (Set (Rn m) × (Rn m → ℝ)))
    (hsets : ∀ A ∈ sets, S.Definable A)
    (hmaps : ∀ p ∈ maps, S.Definable p.1 ∧ S.DefinableMap p.1 p.2) :
    ∃ D : CdcdOf S.Definable m, D.AdaptedTo (sets ++ maps.map Prod.fst) ∧
      (∀ c ∈ D.cells, IsCylindricalCell S c) ∧ P D ∧
      ∀ p ∈ maps, ∀ c ∈ D.cells, c.carrier ⊆ p.1 → ContinuousOn p.2 c.carrier :=
  S.cellDecomposition_refined_with_property P (IsCylindricalCell S) (fun c f => ContinuousOn f c.carrier)
    hdecompose (fun hA hf => by
      obtain ⟨D, hAdapt, _, hCont⟩ := hpc hA hf
      exact ⟨D, hAdapt, hCont⟩)
    (fun _ hsub hcont => hcont.mono hsub) sets maps hsets hmaps

/-- Cell decomposition and piecewise continuity give one decomposition adapted to
all the sets and map domains. Each map is continuous on each cell in its domain. -/
theorem OMinStructure.cellDecomposition_refined (S : OMinStructure) {m : ℕ}
    (hdecompose : ∀ sets : List (Set (Rn m)), (∀ A ∈ sets, S.Definable A) →
      ∃ D : CdcdOf S.Definable m, D.AdaptedTo sets ∧ ∀ c ∈ D.cells, IsCylindricalCell S c)
    (hpc : ∀ {A : Set (Rn m)} {f : Rn m → ℝ}, S.Definable A → S.DefinableMap A f →
      ∃ D : CdcdOf S.Definable m, D.AdaptedTo [A] ∧ (∀ c ∈ D.cells, IsCylindricalCell S c) ∧
        ∀ c ∈ D.cells, c.carrier ⊆ A → ContinuousOn f c.carrier)
    (sets : List (Set (Rn m))) (maps : List (Set (Rn m) × (Rn m → ℝ)))
    (hsets : ∀ A ∈ sets, S.Definable A)
    (hmaps : ∀ p ∈ maps, S.Definable p.1 ∧ S.DefinableMap p.1 p.2) :
    ∃ D : CdcdOf S.Definable m, D.AdaptedTo (sets ++ maps.map Prod.fst) ∧
      (∀ c ∈ D.cells, IsCylindricalCell S c) ∧
      ∀ p ∈ maps, ∀ c ∈ D.cells, c.carrier ⊆ p.1 → ContinuousOn p.2 c.carrier := by
  have hdecompose' (targets : List (Set (Rn m))) (htargets : ∀ A ∈ targets, S.Definable A) :
      ∃ D : CdcdOf S.Definable m, D.AdaptedTo targets ∧
        (∀ c ∈ D.cells, IsCylindricalCell S c) ∧ True := by
    obtain ⟨D, hAdapt, hCells⟩ := hdecompose targets htargets
    exact ⟨D, hAdapt, hCells, trivial⟩
  obtain ⟨D, hAdapt, hCells, _, hCont⟩ :=
    S.cellDecomposition_refined_with_invariant (fun _ => True) hdecompose' hpc
      sets maps hsets hmaps
  exact ⟨D, hAdapt, hCells, hCont⟩

end LeanOMIN
