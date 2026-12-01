import LeanOMIN.Chapter3.CellFibers
import LeanOMIN.Ominimal.Topology

open Set Filter
open scoped Topology

namespace LeanOMIN

private theorem continuous_lastSlice {m : ℕ} (x : Rn m) :
    Continuous (fun t : ℝ => Fin.append x (scalarToRn1 t)) :=
  (Fin.appendHomeomorph (X := ℝ) m 1).continuous.comp
    (continuous_const.prodMk (continuous_pi fun _ => continuous_id))

/-- Each boundary point of a vertical fiber is an ambient boundary point. -/
theorem fiberFrontier_subset_frontier {m : ℕ} (A : Set (Rn (m + 1))) :
    fiberFrontier A ⊆ frontier A := by
  intro z hz
  rw [← fin_append_scalar_split z] at hz ⊢
  have h := fin_append_mem_fiberFrontier.mp hz
  rw [frontier_eq_closure_inter_closure] at h ⊢
  exact ⟨(continuous_lastSlice _).closure_preimage_subset A h.1,
    (continuous_lastSlice _).closure_preimage_subset Aᶜ h.2⟩

private theorem frontier_real_of_finite {B : Set ℝ} (hB : B.Finite) : frontier B = B := by
  have hEmpty : interior B = ∅ := by
    by_contra! hNonempty
    obtain ⟨a, b, hab, hI⟩ := isOpen_interior.exists_Ioo_subset hNonempty
    exact (Ioo_infinite hab) (hB.subset (hI.trans interior_subset))
  rw [frontier, hB.isClosed.closure_eq, hEmpty, diff_empty]

/-- A set of finite vertical fibers is its own fiberwise frontier. -/
theorem fiberFrontier_eq_self_of_finite {m : ℕ} {F : Set (Rn (m + 1))}
    (hFinite : ∀ x, (coordinateFiber x F).Finite) : fiberFrontier F = F := by
  ext z
  rw [← fin_append_scalar_split z, fin_append_mem_fiberFrontier]
  let x := (splitAtEquiv m 1 z).1
  let t := rn1ToScalar (splitAtEquiv m 1 z).2
  change t ∈ frontier (realFiber F x) ↔ t ∈ realFiber F x
  have hFinite' : (realFiber F x).Finite := by
    change (scalarToRn1 ⁻¹' coordinateFiber x F).Finite
    exact (hFinite x).preimage realEquivRn1.injective.injOn
  rw [frontier_real_of_finite hFinite']

/-- A compact set has the same projection as its frontier when the projection
forgets the last coordinate. -/
theorem prefixProjection_frontier_eq_of_isCompact {m : ℕ} {A : Set (Rn (m + 1))}
    (hA : IsCompact A) : prefixProjection m 1 (frontier A) = prefixProjection m 1 A := by
  apply subset_antisymm
  · intro x
    rintro ⟨r, hr⟩
    exact ⟨r, hA.isClosed.closure_eq ▸ frontier_subset_closure hr⟩
  · rintro x ⟨y, hy⟩
    let B := realFiber A x
    have hClosed : IsClosed B := hA.isClosed.preimage (continuous_lastSlice x)
    let coord (z : Rn (m + 1)) := z (Fin.last m)
    have hImage : IsCompact (coord '' A) := hA.image (continuous_apply _)
    have hSub : B ⊆ coord '' A := by
      intro r hr
      refine ⟨Fin.append x (scalarToRn1 r), hr, ?_⟩
      change Fin.append x (scalarToRn1 r) (Fin.natAdd m (0 : Fin 1)) = r
      rw [Fin.append_right]
      rfl
    have hNonempty : B.Nonempty := ⟨rn1ToScalar y, by simpa [B, realFiber] using hy⟩
    obtain ⟨r, hr, hMax⟩ :=
      (hImage.of_isClosed_subset hClosed hSub).exists_isMaxOn hNonempty continuousOn_id
    refine ⟨scalarToRn1 r, fiberFrontier_subset_frontier A (fin_append_mem_fiberFrontier.mpr ?_)⟩
    rw [frontier, hClosed.closure_eq]
    refine ⟨hr, ?_⟩
    intro hi
    obtain ⟨a, b, ⟨har, hrb⟩, hab⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds hi)
    obtain ⟨s, hrs, hsb⟩ := exists_between hrb
    have hs : s ∈ B := interior_subset (hab ⟨har.trans hrs, hsb⟩)
    exact hrs.not_ge (hMax hs)

private theorem fiberFrontierUnion_subset_of_subset_fiberFrontier {m : ℕ}
    {sets : List (Set (Rn (m + 1)))} {F : Set (Rn (m + 1))}
    (hSub : ∀ A ∈ sets, fiberFrontier A ⊆ F) : fiberFrontierUnion sets ⊆ F := by
  induction sets with
  | nil => exact empty_subset _
  | cons A sets ih =>
    exact union_subset
      (hSub A List.mem_cons_self)
      (ih fun B hB => hSub B (List.mem_cons_of_mem _ hB))

/-- A decomposition of a finite-fiber frontier arrangement retains the graph and
gap sections over every base cell. -/
structure FrontierStackDecomposition (S : OMinStructure) {m : ℕ}
    (F : Set (Rn (m + 1))) (sets : List (Set (Rn (m + 1)))) where
  top : SplitCdcdOf S.Definable m 1
  base : CdcdOf S.Definable m
  size : {b // b ∈ base.cells} → ℕ
  cut : ∀ b : {b // b ∈ base.cells}, Fin (size b) → Rn m → ℝ
  stack : ∀ b : {b // b ∈ base.cells}, SplitStack b.val (cut b)
  adapted : top.AdaptedTo (F :: sets)
  base_cylindrical : ∀ b ∈ base.cells, IsCylindricalCell S b
  base_shared : base.HasSharedPrefixes
  cells_eq : top.cells = base.cells.attach.flatMap (fun b => (stack b).cells)
  cut_definable : ∀ b i, S.DefinableMap b.val.carrier (cut b i)
  cut_continuous : ∀ b i, ContinuousOn (cut b i) b.val.carrier
  cut_strictMono : ∀ b x, x ∈ b.val.carrier → StrictMono (fun i => cut b i x)
  frontier_mem : ∀ b x, x ∈ b.val.carrier → ∀ t,
    Fin.append x (scalarToRn1 t) ∈ F ↔ ∃ i, t = cut b i x

namespace FrontierStackDecomposition

variable {S : OMinStructure} {m : ℕ} {F : Set (Rn (m + 1))} {sets : List (Set (Rn (m + 1)))}
  (D : FrontierStackDecomposition S F sets)

theorem graph_subset_frontier (b : {b // b ∈ D.base.cells}) (i : Fin (D.size b)) :
    ((D.stack b).graph i).core.carrier ⊆ F := by
  intro z hz
  rw [← fin_append_scalar_split z] at hz ⊢
  obtain ⟨hx, ht⟩ := ((D.stack b).mem_graph _ _ _).mp hz
  exact (D.frontier_mem b _ hx _).mpr ⟨i, ht⟩

theorem gap_disjoint_frontier (b : {b // b ∈ D.base.cells}) (i : Fin (D.size b + 1)) :
    Disjoint ((D.stack b).gap i).core.carrier F := by
  apply disjoint_of_fin_append_scalar
  intro x t hGap hF
  obtain ⟨hx, ht⟩ := ((D.stack b).mem_gap _ _ _).mp hGap
  obtain ⟨j, hj⟩ := (D.frontier_mem b _ hx _).mp hF
  exact disjoint_left.mp (cutGap_disjoint_range _ i) ht ⟨j, hj.symm⟩

end FrontierStackDecomposition

/-- A finite-fiber arrangement containing all last-coordinate fiber
frontiers provides ordered graph sections and gaps adapted to the targets. -/
theorem OMinStructure.exists_frontierStackDecomposition_of_fiberFrontiers (S : OMinStructure) {m : ℕ}
    {F : Set (Rn (m + 1))} (hF : S.Definable F)
    (hFinite : ∀ x, (coordinateFiber x F).Finite)
    (sets : List (Set (Rn (m + 1)))) (hSets : ∀ A ∈ sets, S.Definable A)
    (hFrontier : ∀ A ∈ sets, fiberFrontier A ⊆ F) :
    Nonempty (FrontierStackDecomposition S F sets) := by
  have hUnion : fiberFrontierUnion (F :: sets) = F := by
    change fiberFrontier F ∪ fiberFrontierUnion sets = F
    rw [fiberFrontier_eq_self_of_finite hFinite]
    exact union_eq_left.mpr (fiberFrontierUnion_subset_of_subset_fiberFrontier hFrontier)
  have hSets' : ∀ A ∈ F :: sets, S.Definable A := by
    intro A hA
    rcases List.mem_cons.mp hA with rfl | hA
    · exact hF
    · exact hSets A hA
  obtain ⟨top, base, size, cut, stack, hadapt, _, hShared, hCyl, hCells, hDef, hCont, hMono, hMem⟩ :=
    S.cellDecomposition_step_with_stack_data CdcdOf.HasSharedPrefixes (IsCylindricalCell S)
      (IsCylindricalCell S) (fun b f => ContinuousOn f b.carrier)
      (fun hC hDef hCont hMono =>
        ⟨SplitStack.ofCuts hC hDef hCont hMono, fun _ hc => SplitStack.cylindrical _ hc⟩)
      (S.hasUniformFiniteness m)
      (S.cellDecomposition_refined_with_invariant CdcdOf.HasSharedPrefixes
        (S.hasSharedPrefixCellDecomposition m) (fun hA hf => S.hasRecursivePiecewiseContinuity m hA hf))
      (F :: sets) hSets'
  rw [hUnion] at hMem
  exact ⟨⟨top, base, size, cut, stack, hadapt, hCyl, hShared, hCells, hDef, hCont, hMono, hMem⟩⟩

/-- Coste 4.4's frontier arrangement. If the given sets have their ambient
frontiers inside a common definable set of finite vertical fibers, the
decomposition retains the ordered points of that frontier as graph sections. -/
theorem OMinStructure.exists_frontierStackDecomposition (S : OMinStructure) {m : ℕ}
    {F : Set (Rn (m + 1))} (hF : S.Definable F)
    (hFinite : ∀ x, (coordinateFiber x F).Finite)
    (sets : List (Set (Rn (m + 1)))) (hSets : ∀ A ∈ sets, S.Definable A)
    (hFrontier : ∀ A ∈ sets, frontier A ⊆ F) :
    Nonempty (FrontierStackDecomposition S F sets) :=
  S.exists_frontierStackDecomposition_of_fiberFrontiers hF hFinite sets hSets
    (fun A hA => (fiberFrontier_subset_frontier A).trans (hFrontier A hA))

end LeanOMIN
