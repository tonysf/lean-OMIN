import LeanOMIN.Chapter3.FrontierDimension
import LeanOMIN.Chapter4.FrontierStacks
import LeanOMIN.Chapter4.GoodCoordinates
import Mathlib.Topology.Algebra.Polynomial

open Set Function Polynomial

namespace LeanOMIN

private theorem continuous_polynomialShear {n : ℕ} (p : Fin n → ℝ[X]) :
    Continuous (polynomialShear p) := by
  let e := (Fin.appendHomeomorph (X := ℝ) n 1).symm
  let g (z : Rn (n + 1)) (i : Fin n) := (p i).eval (rn1ToScalar (e z).2)
  have ht : Continuous (fun z : Rn (n + 1) => rn1ToScalar (e z).2) :=
    (continuous_apply (0 : Fin 1)).comp e.continuous.snd
  have hg : Continuous g := continuous_pi fun i => (p i).continuous.comp ht
  have hc : Continuous (fun z => e.symm ((e z).1 - g z, (e z).2)) :=
    e.symm.continuous.comp ((e.continuous.fst.sub hg).prodMk e.continuous.snd)
  convert hc using 1
  funext z
  obtain ⟨⟨x, t⟩, rfl⟩ := e.symm.surjective z
  change polynomialShear p (Fin.append x t) =
    e.symm ((e (e.symm (x, t))).1 - (fun i => (p i).eval (rn1ToScalar (e (e.symm (x, t))).2)),
      (e (e.symm (x, t))).2)
  rw [e.apply_symm_apply, polynomialShear_apply_append]
  rfl

/-- The triangular polynomial change of coordinates is a homeomorphism. -/
noncomputable def polynomialShearHomeomorph {n : ℕ} (p : Fin n → ℝ[X]) : Rn (n + 1) ≃ₜ Rn (n + 1) where
  toEquiv := polynomialShear p
  continuous_toFun := continuous_polynomialShear p
  continuous_invFun := by
    convert continuous_polynomialShear (fun i => -p i) using 1
    funext z
    obtain ⟨⟨x, t⟩, rfl⟩ := (splitAtEquiv n 1).symm.surjective z
    rw [splitAtEquiv_symm_apply]
    change (polynomialShear p).symm (Fin.append x t) =
      polynomialShear (fun i => -p i) (Fin.append x t)
    rw [polynomialShear_symm_apply_append, polynomialShear_apply_append]
    congr 1
    funext i
    simp

/-- Union of the ambient frontiers of a finite arrangement. -/
def ambientFrontierUnion {X : Type*} [TopologicalSpace X] : List (Set X) → Set X
  | [] => ∅
  | A :: sets => frontier A ∪ ambientFrontierUnion sets

theorem frontier_subset_ambientFrontierUnion {X : Type*} [TopologicalSpace X]
    {sets : List (Set X)} {B : Set X} (hB : B ∈ sets) : frontier B ⊆ ambientFrontierUnion sets := by
  induction sets with
  | nil => simp at hB
  | cons A sets ih =>
    rcases List.mem_cons.mp hB with rfl | hB
    · exact subset_union_left
    · exact (ih hB).trans subset_union_right

private theorem image_ambientFrontierUnion {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (sets : List (Set X)) :
    e '' ambientFrontierUnion sets = ambientFrontierUnion (sets.map (fun A => e '' A)) := by
  induction sets with
  | nil => exact image_empty e
  | cons A sets ih =>
    simp only [ambientFrontierUnion, List.map_cons, image_union, e.image_frontier, ih]

private theorem isClosed_ambientFrontierUnion {X : Type*} [TopologicalSpace X]
    (sets : List (Set X)) : IsClosed (ambientFrontierUnion sets) := by
  induction sets with
  | nil => exact isClosed_empty
  | cons _ _ ih => exact isClosed_frontier.union ih

private theorem ambientFrontierUnion_subset_of_isClosed {X : Type*} [TopologicalSpace X]
    {sets : List (Set X)} {A : Set X} (hA : IsClosed A) (hSets : ∀ B ∈ sets, B ⊆ A) :
    ambientFrontierUnion sets ⊆ A := by
  induction sets with
  | nil => exact empty_subset _
  | cons B sets ih =>
    exact union_subset
      (frontier_subset_closure.trans (closure_minimal (hSets B List.mem_cons_self) hA))
      (ih fun T hT => hSets T (List.mem_cons_of_mem _ hT))

theorem OMinStructure.definableAmbientFrontierUnion (S : OMinStructure) {n : ℕ}
    (sets : List (Set (Rn n))) (hSets : ∀ B ∈ sets, S.Definable B) :
    S.Definable (ambientFrontierUnion sets) := by
  induction sets with
  | nil => exact S.definable_empty
  | cons B sets ih =>
    exact S.definable_union (S.definableFrontier (hSets B List.mem_cons_self))
      (ih fun T hT => hSets T (List.mem_cons_of_mem _ hT))

private theorem OMinStructure.dim_ambientFrontierUnion_lt (S : OMinStructure) {n : ℕ}
    (sets : List (Set (Rn n))) (hSets : ∀ B ∈ sets, S.Definable B) :
    S.dim (ambientFrontierUnion sets) < (n : WithBot ℕ) := by
  induction sets with
  | nil => simp [ambientFrontierUnion]
  | cons B sets ih =>
    have hB := hSets B List.mem_cons_self
    have hSets' : ∀ T ∈ sets, S.Definable T := fun T hT => hSets T (List.mem_cons_of_mem _ hT)
    rw [ambientFrontierUnion, S.dim_union (S.definableFrontier hB) (S.definableAmbientFrontierUnion _ hSets')]
    exact max_lt (S.dim_frontier_lt_ambient hB) (ih hSets')

private theorem OMinStructure.exists_polynomialShear_finite_coordinateFibers_single (S : OMinStructure)
    {m : ℕ} {F : Set (Rn (m + 1))} (hF : S.Definable F) (hDim : S.dim F < ((m + 1 : ℕ) : WithBot ℕ)) :
    ∃ p : Fin m → ℝ[X], (∀ i, (p i).natDegree ≤ m) ∧ ∀ x,
      (coordinateFiber x (polynomialShear p '' F)).Finite := by
  let G := rawProdSet 0 (m + 1) univ F
  have hG : S.Definable G := S.definable_prod S.definable_univ hF
  have hEq (u : Rn 0) : coordinateFiber u G = F := by
    ext z
    change Fin.append u z ∈ rawProdSet 0 (m + 1) univ F ↔ z ∈ F
    simp only [mem_rawProdSet, splitAtEquiv_fin_append, mem_univ, true_and]
  have hThin (u : Rn 0) : S.dim (coordinateFiber u G) < ((m + 1 : ℕ) : WithBot ℕ) := by
    rw [hEq]
    exact hDim
  obtain ⟨p, hp, hFinite⟩ := S.exists_polynomialShear_finite_coordinateFibers hG hThin
  refine ⟨p, fun i => by simpa only [zero_add] using hp i, ?_⟩
  have h := hFinite (0 : Rn 0)
  rw [hEq] at h
  exact h

/-- The finite-fiber setup for Coste's Theorem 4.4. One polynomial shear puts
the frontiers of a compact definable set and its definable subsets in
finite-fiber position. Their ordered stacks retain the target adaptedness. -/
theorem OMinStructure.exists_shearedFrontierStackDecomposition_of_subsets (S : OMinStructure) {m : ℕ}
    {A : Set (Rn (m + 1))} (hA : S.Definable A) (hCompact : IsCompact A)
    (sets : List (Set (Rn (m + 1))))
    (hSets : ∀ B ∈ sets, S.Definable B ∧ B ⊆ A) :
    ∃ p : Fin m → ℝ[X], (∀ i, (p i).natDegree ≤ m) ∧
      let targets := (A :: sets).map (fun B => polynomialShear p '' B)
      let F := ambientFrontierUnion targets
      S.Definable F ∧ IsCompact F ∧ (∀ x, (coordinateFiber x F).Finite) ∧
        prefixProjection m 1 F = prefixProjection m 1 (polynomialShear p '' A) ∧
        Nonempty (FrontierStackDecomposition S F targets) := by
  have hTargets (B) (hB : B ∈ A :: sets) : S.Definable B ∧ B ⊆ A := by
    rcases List.mem_cons.mp hB with rfl | hB
    · exact ⟨hA, Subset.refl _⟩
    · exact hSets B hB
  let F := ambientFrontierUnion (A :: sets)
  have hF : S.Definable F := S.definableAmbientFrontierUnion _ (fun B hB => (hTargets B hB).1)
  have hFSub : F ⊆ A :=
    ambientFrontierUnion_subset_of_isClosed hCompact.isClosed (fun B hB => (hTargets B hB).2)
  have hFCompact : IsCompact F := hCompact.of_isClosed_subset (isClosed_ambientFrontierUnion _) hFSub
  obtain ⟨p, hp, hFinite⟩ := S.exists_polynomialShear_finite_coordinateFibers_single hF
    (S.dim_ambientFrontierUnion_lt _ (fun B hB => (hTargets B hB).1))
  let e := polynomialShearHomeomorph p
  let targets := (A :: sets).map (fun B => e '' B)
  have hTransport : ambientFrontierUnion targets = e '' F := (image_ambientFrontierUnion e _).symm
  have hTargetDef (B) (hB : B ∈ targets) : S.Definable B := by
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hB
    have hCDef : DefinableSetOf S.Definable C := (hTargets C hC).1
    change S.Definable (polynomialShear p '' C)
    exact S.definable_image (S.definable_restrict (subset_univ _) hCDef
      (S.definableMap_polynomialShear p))
  have hF' : S.Definable (ambientFrontierUnion targets) :=
    S.definableAmbientFrontierUnion _ hTargetDef
  have hFinite' (x) : (coordinateFiber x (ambientFrontierUnion targets)).Finite := by
    rw [hTransport]
    exact hFinite x
  have hFCompact' : IsCompact (ambientFrontierUnion targets) :=
    hTransport.symm ▸ hFCompact.image e.continuous
  have hProj : prefixProjection m 1 (ambientFrontierUnion targets) = prefixProjection m 1 (e '' A) := by
    apply subset_antisymm
    · rw [hTransport]
      exact fun _ ⟨y, hy⟩ => ⟨y, image_mono hFSub hy⟩
    · rw [← prefixProjection_frontier_eq_of_isCompact (hCompact.image e.continuous)]
      have hFront : frontier (e '' A) ⊆ ambientFrontierUnion targets :=
        frontier_subset_ambientFrontierUnion (List.mem_map_of_mem List.mem_cons_self)
      exact fun _ ⟨y, hy⟩ => ⟨y, hFront hy⟩
  refine ⟨p, hp, hF', hFCompact', hFinite', hProj, ?_⟩
  exact S.exists_frontierStackDecomposition hF' hFinite' targets hTargetDef
    (fun _ hB => frontier_subset_ambientFrontierUnion hB)

theorem OMinStructure.exists_shearedFrontierStackDecomposition (S : OMinStructure) {m : ℕ}
    {A : Set (Rn (m + 1))} (hA : S.Definable A) (hCompact : IsCompact A)
    (sets : List (Set (Rn (m + 1))))
    (hSets : ∀ B ∈ sets, S.Definable B ∧ IsClosed B ∧ B ⊆ A) :
    ∃ p : Fin m → ℝ[X], (∀ i, (p i).natDegree ≤ m) ∧
      let targets := (A :: sets).map (fun B => polynomialShear p '' B)
      let F := ambientFrontierUnion targets
      S.Definable F ∧ IsCompact F ∧ (∀ x, (coordinateFiber x F).Finite) ∧
        prefixProjection m 1 F = prefixProjection m 1 (polynomialShear p '' A) ∧
        Nonempty (FrontierStackDecomposition S F targets) :=
  S.exists_shearedFrontierStackDecomposition_of_subsets hA hCompact sets
    (fun B hB => ⟨(hSets B hB).1, (hSets B hB).2.2⟩)

end LeanOMIN
