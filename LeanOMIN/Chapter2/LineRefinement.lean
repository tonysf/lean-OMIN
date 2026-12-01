import LeanOMIN.Chapter2.ContinuityLocus
import LeanOMIN.Chapter2.FiberFrontier
import LeanOMIN.Chapter2.FiberStacks
import LeanOMIN.Chapter2.LineDecomposition
import LeanOMIN.Chapter2.LowDimensionalContinuity

open Set

namespace LeanOMIN

/-- A single cylindrical decomposition adapts to all prescribed sets and map domains,
and makes each map continuous on every cell contained in its domain. -/
theorem OMinStructure.cellDecomposition_one_refined (S : OMinStructure) [DefinableRealField S]
    (sets : List (Set (Rn 1))) (maps : List (Set (Rn 1) × (Rn 1 → ℝ)))
    (hsets : ∀ A ∈ sets, S.Definable A)
    (hmaps : ∀ p ∈ maps, S.Definable p.1 ∧ S.DefinableMap p.1 p.2) :
    ∃ D : CdcdOf S.Definable 1, D.AdaptedTo (sets ++ maps.map Prod.fst) ∧
      (∀ c ∈ D.cells, IsCylindricalCell S c) ∧
      ∀ p ∈ maps, ∀ c ∈ D.cells, c.carrier ⊆ p.1 → ContinuousOn p.2 c.carrier := by
  let C (p : Set (Rn 1) × (Rn 1 → ℝ)) := {x ∈ p.1 | ContinuousWithinAt p.2 p.1 x}
  let domains := sets ++ maps.map Prod.fst
  have hdomains : ∀ A ∈ domains, S.Definable A := by
    intro A hA
    rcases List.mem_append.mp hA with hA | hA
    · exact hsets A hA
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA
      exact (hmaps p hp).1
  obtain ⟨D, hadapt, hCells⟩ := S.cellDecomposition_one (domains ++ maps.map C) (by
    intro A hA
    rcases List.mem_append.mp hA with hA | hA
    · exact hdomains A hA
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA
      exact S.definableContinuousWithinAtLocus (hmaps p hp).2)
  refine ⟨D, fun A hA => hadapt A (List.mem_append_left _ hA), hCells, ?_⟩
  intro p hp c hc hsub
  rcases (hCells c hc).dimension_dichotomy with ⟨_, hopen⟩ | ⟨hdim, _⟩
  · have hfc := S.definable_restrict hsub c.definable (hmaps p hp).2
    obtain ⟨U, hU, _, hUopen, ⟨x, hx⟩, hcont⟩ :=
      S.openSubsetContinuity_one c.definable hfc hopen c.isConnected.1
    have hxC : x ∈ C p := ⟨hsub (hU hx),
      ((hcont x hx).continuousAt (hUopen.mem_nhds hx)).continuousWithinAt⟩
    have hmem : C p ∈ domains ++ maps.map C :=
      List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hcC : c.carrier ⊆ C p := (hadapt (C p) hmem c hc).resolve_right
      (fun hdis => Set.disjoint_left.mp hdis (hU hx) hxC)
    exact fun y hy => ((hcC hy).2).mono hsub
  · obtain ⟨x, hx⟩ := c.isConnected.1
    have hsingle := c.subsingleton_of_dimension_zero (Nat.lt_one_iff.mp hdim)
    exact continuousOn_const.congr fun y hy => congrArg p.2 (hsingle hy hx)

/-- The base points where one definable family is fiberwise contained in another
form a definable set. This tests membership of either a graph or a band. -/
theorem OMinStructure.definableFiberSubsetLocus (S : OMinStructure) {m : ℕ}
    {A B : Set (Rn (m + 1))} (hA : S.Definable A) (hB : S.Definable B) :
    S.Definable {x | realFiber B x ⊆ realFiber A x} := by
  have heq : {x | realFiber B x ⊆ realFiber A x} = (prefixProjection m 1 (B \ A))ᶜ := by
    ext x
    change (realFiber B x ⊆ realFiber A x) ↔
      ¬ ∃ y : Rn 1, Fin.append x y ∈ B \ A
    constructor
    · rintro hsub ⟨y, hyB, hyA⟩
      rw [← scalarToRn1_rn1ToScalar y] at hyB hyA
      exact hyA (hsub hyB)
    · intro hnone t ht
      by_contra htA
      exact hnone ⟨scalarToRn1 t, ht, htA⟩
  rw [heq]
  exact S.definable_compl (S.definable_projection (S.definable_inter hB (S.definable_compl hA)))

/-- A preconnected portion of a fiber avoids changes in membership when it
avoids all boundary points of that fiber. -/
theorem realFiber_subset_or_disjoint_of_avoids_frontier {m : ℕ} {A : Set (Rn (m + 1))}
    {x : Rn m} {T : Set ℝ} (hT : IsPreconnected T)
    (hAvoid : ∀ t ∈ T, Fin.append x (scalarToRn1 t) ∉ fiberFrontier A) :
    T ⊆ realFiber A x ∨ Disjoint T (realFiber A x) := by
  have hdis : Disjoint T (frontier (realFiber A x)) :=
    Set.disjoint_left.mpr fun t ht hFront => hAvoid t ht (fin_append_mem_fiberFrontier.mpr hFront)
  rcases isPreconnected_subset_or_subset_compl_of_disjoint_frontier hT hdis with hsub | hsub
  · exact Or.inl hsub
  · exact Or.inr (subset_compl_iff_disjoint_right.mp hsub)

/-- The gap at index `i` in the family of cuts above the domain `D`. -/
def gapFamily {m k : ℕ} (D : Set (Rn m)) (f : Fin k → Rn m → ℝ)
    (i : Fin (k + 1)) : Set (Rn (m + 1)) :=
  encodeSet (Rn m × ℝ) {p : Rn m × ℝ | p.1 ∈ D ∧ p.2 ∈ cutGap (fun j => f j p.1) i}

@[simp] theorem fin_append_mem_gapFamily {m k : ℕ} {D : Set (Rn m)}
    {f : Fin k → Rn m → ℝ} {i : Fin (k + 1)} {x : Rn m} {t : ℝ} :
    Fin.append x (scalarToRn1 t) ∈ gapFamily D f i ↔ x ∈ D ∧ t ∈ cutGap (fun j => f j x) i := by
  rw [gapFamily, mem_encodeSet_rn_prod_real, splitAtEquiv_fin_append, rn1ToScalar_scalarToRn1]
  rfl

theorem realFiber_gapFamily_of_mem {m k : ℕ} {D : Set (Rn m)}
    {f : Fin k → Rn m → ℝ} {i : Fin (k + 1)} {x : Rn m} (hx : x ∈ D) :
    realFiber (gapFamily D f i) x = cutGap (fun j => f j x) i := by
  ext t
  change Fin.append x (scalarToRn1 t) ∈ gapFamily D f i ↔ _
  simp [hx]

theorem gapFamily_mono {m k : ℕ} {D E : Set (Rn m)}
    {f : Fin k → Rn m → ℝ} {i : Fin (k + 1)} (h : D ⊆ E) :
    gapFamily D f i ⊆ gapFamily E f i := by
  intro z hz
  exact ⟨h hz.1, hz.2⟩

theorem prefixProjection_gapFamily_subset {m k : ℕ} (D : Set (Rn m))
    (f : Fin k → Rn m → ℝ) (i : Fin (k + 1)) :
    prefixProjection m 1 (gapFamily D f i) ⊆ D := by
  rintro x ⟨y, hy⟩
  rw [← scalarToRn1_rn1ToScalar y, fin_append_mem_gapFamily] at hy
  exact hy.1

/-- Every gap of a finite family of definable cuts is definable. -/
theorem OMinStructure.definable_gapFamily (S : OMinStructure) {m k : ℕ} {D : Set (Rn m)}
    {f : Fin k → Rn m → ℝ} (hD : S.Definable D)
    (hf : ∀ j, S.DefinableMap D (f j)) (i : Fin (k + 1)) :
    S.Definable (gapFamily D f i) := by
  let C := rawProdSet m 1 D univ
  let base (z : Rn (m + 1)) := (splitAtEquiv m 1 z).1
  let height (z : Rn (m + 1)) := rn1ToScalar (splitAtEquiv m 1 z).2
  let cuts (j : Fin k) (z : Rn (m + 1)) := f j (base z)
  have hC : S.Definable C := S.definable_prod hD S.definable_univ
  have hBase : S.DefinableMap C base :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb 1) hC
  have hHeight : S.DefinableMap C height :=
    S.definable_restrict (Set.subset_univ C) hC (S.definableCoordinateEval (Fin.last m))
  have hCuts (j : Fin k) : S.DefinableMap C (cuts j) :=
    S.definable_comp hBase (hf j) (fun _ hz => (mem_rawProdSet.mp hz).1)
  let crosses (j : Fin k) (z : Rn (m + 1)) :=
    (j.val < i.val → cuts j z < height z) ∧ (i.val ≤ j.val → height z < cuts j z)
  have hcrosses (j : Fin k) : S.Definable {z | z ∈ C ∧ crosses j z} := by
    by_cases hj : j.val < i.val
    · simpa only [crosses, hj, true_implies, not_le.mpr hj, false_implies, and_true] using
        S.definable_lt_of_definableMaps (hCuts j) hHeight
    · simpa only [crosses, hj, false_implies, le_of_not_gt hj, true_implies, true_and] using
        S.definable_lt_of_definableMaps hHeight (hCuts j)
  have hAll := S.definable_inter hC (S.definable_setOf_forall hcrosses)
  convert hAll using 1
  ext z
  rw [gapFamily, mem_encodeSet_rn_prod_real, mem_inter_iff]
  change (base z ∈ D ∧ ((∀ j : Fin k, j.val < i.val → cuts j z < height z) ∧
      ∀ j : Fin k, i.val ≤ j.val → height z < cuts j z)) ↔
    z ∈ C ∧ ∀ j : Fin k, z ∈ C ∧ crosses j z
  have hzC : z ∈ C ↔ base z ∈ D := by simp [C, base]
  rw [hzC]
  constructor
  · rintro ⟨hz, hbelow, habove⟩
    exact ⟨hz, fun j => ⟨hz, hbelow j, habove j⟩⟩
  · rintro ⟨hz, h⟩
    exact ⟨hz, fun j => (h j).2.1, fun j => (h j).2.2⟩

/-- Adaptedness to a fiber-containment locus lifts to an entire family above that base
when each individual fiber is either contained in or disjoint from the target fiber. -/
theorem subset_or_disjoint_of_fiberSubsetLocus {m : ℕ} {A B B' : Set (Rn (m + 1))}
    {C : Set (Rn m)} (hB' : B' ⊆ B) (hproj : prefixProjection m 1 B' ⊆ C)
    (hbase : C ⊆ {x | realFiber B x ⊆ realFiber A x} ∨
      Disjoint C {x | realFiber B x ⊆ realFiber A x})
    (hfiber : ∀ x ∈ C, realFiber B x ⊆ realFiber A x ∨
      Disjoint (realFiber B x) (realFiber A x)) :
    B' ⊆ A ∨ Disjoint B' A := by
  have hcoords {z : Rn (m + 1)} (hz : z ∈ B') :
      ∃ x ∈ C, ∃ t : ℝ, Fin.append x (scalarToRn1 t) = z := by
    let p := splitAtEquiv m 1 z
    have heq : Fin.append p.1 p.2 = z := by
      rw [← splitAtEquiv_symm_apply]
      exact (splitAtEquiv m 1).symm_apply_apply z
    exact ⟨p.1, hproj ⟨p.2, heq ▸ hz⟩, rn1ToScalar p.2, by simpa only
      [scalarToRn1_rn1ToScalar] using heq⟩
  rcases hbase with hsub | hdis
  · left
    intro z hz
    obtain ⟨x, hx, t, rfl⟩ := hcoords hz
    exact hsub hx (hB' hz)
  · right
    refine Set.disjoint_left.mpr fun z hz hzA => ?_
    obtain ⟨x, hx, t, rfl⟩ := hcoords hz
    have hd := (hfiber x hx).resolve_left (Set.disjoint_left.mp hdis hx)
    exact Set.disjoint_left.mp hd (hB' hz) hzA

end LeanOMIN
