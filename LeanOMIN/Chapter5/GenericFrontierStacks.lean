import LeanOMIN.Chapter5.GenericFiberCompactness
import LeanOMIN.Chapter5.GenericFrontierArrangement

/-!
# Real frontier stacks near a type

The shear and stack construction in the real proof of triangulation apply to
parameter families whose fibers are compact on a large set. The projected
arrangement again has a closed bounded generic fiber.
-/

open Set Filter Function
open scoped LeanOMIN.DefinableGerm

namespace LeanOMIN

private theorem fiberwiseFrontier_subset_frontierUnion {m n : ℕ}
    {sets : List (Set (Rn (m + n)))} {B : Set (Rn (m + n))} (hB : B ∈ sets) :
    fiberwiseFrontier (m := m) (n := n) B ⊆ fiberwiseFrontierUnion sets := by
  induction sets with
  | nil => exact (List.not_mem_nil hB).elim
  | cons A sets ih =>
      rcases List.mem_cons.mp hB with rfl | hB
      · exact subset_union_left
      · exact (ih hB).trans subset_union_right

private theorem ambientFrontierUnion_isClosed {X : Type*} [TopologicalSpace X]
    (sets : List (Set X)) : IsClosed (ambientFrontierUnion sets) := by
  induction sets with
  | nil => exact isClosed_empty
  | cons B sets ih => exact isClosed_frontier.union ih

private theorem ambientFrontierUnion_subset_closed {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsClosed A) (sets : List (Set X)) (hSets : ∀ B ∈ sets, B ⊆ A) :
    ambientFrontierUnion sets ⊆ A := by
  induction sets with
  | nil => exact empty_subset _
  | cons B sets ih =>
      exact union_subset
        (frontier_subset_closure.trans (closure_minimal (hSets B List.mem_cons_self) hA))
        (ih fun C hC => hSets C (List.mem_cons_of_mem _ hC))

/-- Project out the last fiber coordinate while retaining the whole base. -/
theorem coordinateFiber_prefixProjection_last {m n : ℕ}
    (A : Set (Rn (m + (n + 1)))) (t : Rn m) :
    coordinateFiber (n := n) t (prefixProjection (m + n) 1 A) =
      prefixProjection n 1 (coordinateFiber t A) := by
  ext u
  change (∃ h : Rn 1, Fin.append (Fin.append t u) h ∈ A) ↔
    ∃ h : Rn 1, Fin.append t (Fin.append u h) ∈ A
  apply exists_congr
  intro h
  have he : Fin.append (Fin.append t u) h = Fin.append t (Fin.append u h) := by
    simpa using Fin.append_assoc t u h
  rw [he]

/-- The family of projections of a closed bounded generic fiber has a closed
bounded generic fiber as well. -/
theorem DefinableType.closed_bounded_genericFiber_prefixProjection_last {S : OMinStructure}
    [DefinableRealField S] {m n : ℕ} (p : DefinableType S m) {A : Set (Rn (m + (n + 1)))}
    (hA : S.Definable A) (hClosed : IsClosed (p.fiber (coordinateFamily A)))
    (hBound : HasCoordinateBound (p.fiber (coordinateFamily A))) :
    IsClosed (p.fiber (coordinateFamily (prefixProjection (m + n) 1 A))) ∧
      HasCoordinateBound (p.fiber (coordinateFamily (prefixProjection (m + n) 1 A))) := by
  have hNear : ∀ᶠ t in p.toFilter, IsCompact (coordinateFiber t A) :=
    (DefinableGerm.genericFiber_closed_bounded_iff_eventually_isCompact
      (l := p.toFilter) (definable_coordinateFamily hA)).mp ⟨hClosed, hBound⟩
  apply (DefinableGerm.genericFiber_closed_bounded_iff_eventually_isCompact
    (l := p.toFilter) (definable_coordinateFamily (S.definable_projection hA))).mpr
  refine hNear.mono fun t ht => ?_
  change IsCompact (coordinateFiber (n := n) t (prefixProjection (m + n) 1 A))
  rw [coordinateFiber_prefixProjection_last]
  exact isCompact_prefixProjection ht

/-- The projected frontier stacks of a definable family have a uniform real
construction over all base parameters, with compact fibers and the correct
projection on a large set for the type. -/
theorem OMinStructure.exists_parameterShearedFrontierStacks_near_type (S : OMinStructure)
    [DefinableRealField S] {m n : ℕ} (p : DefinableType S m)
    {A : Set (Rn (m + (n + 1)))} (hA : S.Definable A)
    (hCompact : ∀ᶠ t in p.toFilter, IsCompact (coordinateFiber t A))
    (sets : List (Set (Rn (m + (n + 1))))) (hSets : ∀ B ∈ sets, S.Definable B ∧ B ⊆ A) :
    ∃ q : Fin n → Polynomial ℝ, (∀ i, (q i).natDegree ≤ m + n) ∧
      let e := parameterPolynomialShear m q
      let targets := (A :: sets).map fun B => e '' B
      let F := fiberwiseFrontierUnion (m := m) (d := n + 1) targets
      S.Definable F ∧ (∀ t u, (coordinateFiber u (coordinateFiber t F)).Finite) ∧
      (∀ᶠ t in p.toFilter, IsCompact (coordinateFiber t F) ∧
        prefixProjection n 1 (coordinateFiber t F) = prefixProjection n 1 (coordinateFiber t (e '' A))) ∧
      Nonempty (FrontierStackDecomposition S (m := m + n) F targets) := by
  let G := fiberwiseFrontierUnion (m := m) (d := n + 1) (A :: sets)
  have hDefs : ∀ B ∈ A :: sets, S.Definable B := by
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact hA
    · exact (hSets B hB).1
  have hSubs : ∀ B ∈ A :: sets, B ⊆ A := by
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact Subset.rfl
    · exact (hSets B hB).2
  obtain ⟨q, hDeg, hFin⟩ := S.exists_polynomialShear_finite_coordinateFibers
    (S.definableFiberwiseFrontierUnion (A :: sets) hDefs)
    (S.dim_coordinateFiber_fiberwiseFrontierUnion_lt (A :: sets) hDefs)
  let e := parameterPolynomialShear m q
  let targets := (A :: sets).map fun B => e '' B
  let F := fiberwiseFrontierUnion (m := m) (d := n + 1) targets
  have hIm {B : Set (Rn (m + (n + 1)))} (hB : S.Definable B) : S.Definable (e '' B) :=
    S.definable_image (S.definable_restrict (B := B) (subset_univ B) hB (S.definableMap_parameterPolynomialShear m q))
  have hDefs' : ∀ B ∈ targets, S.Definable B := by
    intro B hB
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hB
    exact hIm (hDefs C hC)
  have hFdef : S.Definable F := S.definableFiberwiseFrontierUnion targets hDefs'
  have hFImg : F = e '' G := (image_fiberwiseFrontierUnion_fiberwiseHomeomorph
    (polynomialShearHomeomorph q) (A :: sets)).symm
  have hFfin (t : Rn m) (u : Rn n) : (coordinateFiber u (coordinateFiber t F)).Finite := by
    rw [hFImg]
    change (coordinateFiber u (coordinateFiber t (fiberwiseHomeomorph m (polynomialShearHomeomorph q) '' G))).Finite
    rw [coordinateFiber_image_fiberwiseHomeomorph]
    exact hFin t u
  have hFfin' (z : Rn (m + n)) : (coordinateFiber (n := 1) z F).Finite := by
    obtain ⟨⟨t, u⟩, rfl⟩ := (splitAtEquiv m n).symm.surjective z
    rw [splitAtEquiv_symm_apply]
    have he : coordinateFiber (Fin.append t u) F = coordinateFiber u (coordinateFiber t F) := by
      ext h
      change Fin.append (Fin.append t u) h ∈ F ↔ Fin.append t (Fin.append u h) ∈ F
      have he : Fin.append (Fin.append t u) h = Fin.append t (Fin.append u h) := by
        simpa using Fin.append_assoc t u h
      rw [he]
    rw [he]
    exact hFfin t u
  have hFront (B : Set (Rn ((m + n) + 1))) (hB : B ∈ targets) : fiberFrontier B ⊆ F :=
    (fiberFrontier_subset_fiberwiseFrontier (m := m) (n := n) B).trans
      (fiberwiseFrontier_subset_frontierUnion (m := m) (n := n + 1) hB)
  refine ⟨q, hDeg, hFdef, hFfin, ?_, S.exists_frontierStackDecomposition_of_fiberFrontiers
    hFdef hFfin' targets hDefs' hFront⟩
  refine hCompact.mono fun t ht => ?_
  have hAt : IsCompact (coordinateFiber t (e '' A)) := by
    change IsCompact (coordinateFiber t (fiberwiseHomeomorph m (polynomialShearHomeomorph q) '' A))
    rw [coordinateFiber_image_fiberwiseHomeomorph]
    exact ht.image (polynomialShearHomeomorph q).continuous
  let sections := targets.map (coordinateFiber t)
  have hFAt : coordinateFiber t F = ambientFrontierUnion sections :=
    coordinateFiber_fiberwiseFrontierUnion targets t
  have hSubs' (B : Set (Rn (n + 1))) (hB : B ∈ sections) : B ⊆ coordinateFiber t (e '' A) := by
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hB
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
    exact fun _ hz => image_mono (hSubs D hD) hz
  have hFSub : coordinateFiber t F ⊆ coordinateFiber t (e '' A) :=
    hFAt.symm ▸ ambientFrontierUnion_subset_closed hAt.isClosed sections hSubs'
  have hFClosed : IsClosed (coordinateFiber t F) := hFAt.symm ▸ ambientFrontierUnion_isClosed _
  have hIn : coordinateFiber t (e '' A) ∈ sections :=
    List.mem_map_of_mem (List.mem_map_of_mem List.mem_cons_self)
  refine ⟨hAt.of_isClosed_subset hFClosed hFSub, subset_antisymm ?_ ?_⟩
  · rintro u ⟨y, hy⟩
    exact ⟨y, hFSub hy⟩
  · intro u hu
    rw [← prefixProjection_frontier_eq_of_isCompact hAt] at hu
    obtain ⟨y, hy⟩ := hu
    exact ⟨y, hFAt.symm ▸ frontier_subset_ambientFrontierUnion hIn hy⟩

end LeanOMIN
