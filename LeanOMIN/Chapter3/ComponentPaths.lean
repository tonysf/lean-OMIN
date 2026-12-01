import LeanOMIN.Chapter3.ConnectedComponents
import LeanOMIN.Chapter3.CurveSelection
import LeanOMIN.Chapter3.DefinableChoice
import Mathlib.Topology.Connected.PathConnected

open Set

namespace LeanOMIN

private theorem isPathConnected_rn_univ (n : ℕ) : IsPathConnected (Set.univ : Set (Rn n)) := by
  refine ⟨0, Set.mem_univ _, ?_⟩
  intro y _
  let g : ℝ → Rn n := fun t i => t * y i
  have hg : Continuous g := continuous_pi fun i => continuous_id.mul continuous_const
  exact JoinedIn.ofLine (f := g) hg.continuousOn (by ext i; simp [g])
    (by ext i; simp [g]) (Set.subset_univ _)

/-- Every cell is path connected through its homeomorphism with a Euclidean space. -/
theorem CellOf.isPathConnected {Def : ∀ {n : ℕ}, Set (Rn n) → Prop} {n : ℕ}
    (c : CellOf Def n) : IsPathConnected c.carrier := by
  let chart : Rn c.shape.dim → Rn n := fun x => c.homeomorph.symm x
  have heq : chart '' Set.univ = c.carrier := by
    ext y
    constructor
    · rintro ⟨x, _, rfl⟩
      exact (c.homeomorph.symm x).property
    · intro hy
      refine ⟨c.homeomorph ⟨y, hy⟩, Set.mem_univ _, ?_⟩
      simp [chart]
  rw [← heq]
  exact (isPathConnected_rn_univ c.shape.dim).image
    (continuous_subtype_val.comp c.homeomorph.symm.continuous)

namespace OMinStructure

private theorem exists_joinedIn_of_mem_closure (S : OMinStructure) [DefinableRealField S] {n : ℕ}
    {C A : Set (Rn n)} {x : Rn n} (hC : S.Definable C) (hCA : C ⊆ A)
    (hx : x ∈ A) (hxC : x ∈ closure C) : ∃ y ∈ C, JoinedIn A x y := by
  obtain ⟨γ, _, hcont, hzero, hmem⟩ :=
    S.curveSelection_of_definableChoice (fun h => S.definableChoice_of_cellDecomposition h) hC hxC
  let g : ℝ → Rn n := fun t => γ (t / 2)
  have hrescale : MapsTo (fun t : ℝ => t / 2) (Icc 0 1) (Ico 0 1) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hg : ContinuousOn g (Icc 0 1) :=
    hcont.comp (continuous_id.div_const 2).continuousOn hrescale
  have hmaps : g '' Icc 0 1 ⊆ A := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with h | h
    · have ht0 : t = 0 := h.symm
      simpa [g, ht0, hzero] using hx
    · exact hCA (hmem ⟨half_pos h, (hrescale ht).2⟩)
  exact ⟨g 1, hmem (by norm_num [Set.mem_Ioo]), JoinedIn.ofLine hg (by simp [g, hzero]) rfl hmaps⟩

private theorem mem_of_mem_relativeClosure_of_cell_saturated {S : OMinStructure}
    {n : ℕ} (D : CdcdOf S.Definable n) {A T : Set (Rn n)}
    (hD : D.AdaptedTo [A]) (hTA : T ⊆ A)
    (hcell : ∀ c ∈ D.cells, c.carrier ⊆ A → (c.carrier ∩ T).Nonempty → c.carrier ⊆ T)
    (hclosure : ∀ c ∈ D.cells, c.carrier ⊆ T → closure c.carrier ∩ A ⊆ T)
    {z : Rn n} (hzA : z ∈ A) (hzcl : z ∈ closure T) : z ∈ T := by
  let cells : Set (CellOf S.Definable n) := {c | c ∈ D.cells ∧ c.carrier ⊆ T}
  have hfinite : cells.Finite := D.cells.finite_toSet.subset (fun _ hc => hc.1)
  have heq : T = ⋃ c ∈ cells, c.carrier := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hx
      obtain ⟨c, hc, hxc⟩ := D.cover x
      have hcA : c.carrier ⊆ A := (hD A (by simp) c hc).resolve_right
        (fun hdis => Set.disjoint_left.mp hdis hxc (hTA hx))
      exact ⟨c, ⟨hc, hcell c hc hcA ⟨x, hxc, hx⟩⟩, hxc⟩
    · rintro ⟨c, hc, hx⟩
      exact hc.2 hx
  rw [heq, hfinite.closure_biUnion (fun c => c.carrier)] at hzcl
  obtain ⟨c, hc, hz⟩ : ∃ c ∈ cells, z ∈ closure c.carrier := by
    simpa only [Set.mem_iUnion, exists_prop] using hzcl
  exact hclosure c hc.1 hc.2 ⟨hz, hzA⟩

end OMinStructure

/-- An equivalence on a set contains the connected-component relation
if it relates points within each adapted cell and relates each relative
closure point of such a cell to some point in the cell. -/
theorem CdcdOf.connectedComponentIn_subset_of_relation {S : OMinStructure}
    {n : ℕ} (D : CdcdOf S.Definable n) {A : Set (Rn n)}
    (hD : D.AdaptedTo [A]) {r : Rn n → Rn n → Prop}
    (hrefl : ∀ x ∈ A, r x x) (hsymm : Symmetric r)
    (htrans : ∀ ⦃x y z⦄, r x y → r y z → r x z)
    (hmem : ∀ ⦃x y⦄, r x y → y ∈ A)
    (hcell : ∀ c ∈ D.cells, c.carrier ⊆ A → ∀ ⦃x y⦄, x ∈ c.carrier → y ∈ c.carrier → r x y)
    (hclosure : ∀ c ∈ D.cells, c.carrier ⊆ A →
      ∀ ⦃x⦄, x ∈ closure c.carrier → x ∈ A → ∃ y ∈ c.carrier, r y x)
    (x : Rn n) : connectedComponentIn A x ⊆ {y | r x y} := by
  by_cases hx : x ∈ A
  · let P := {y | r x y}
    let Q := A \ P
    let C := connectedComponentIn A x
    have hPA : P ⊆ A := fun _ hy => hmem hy
    have hQA : Q ⊆ A := diff_subset
    have hCA : C ⊆ A := connectedComponentIn_subset A x
    have hxP : x ∈ P := hrefl x hx
    have hclosed {T : Set (Rn n)} (hTA : T ⊆ A)
        (hT : ∀ ⦃y z⦄, y ∈ T → r y z → z ∈ T) : closure T ∩ A ⊆ T := by
      rintro z ⟨hzcl, hzA⟩
      refine OMinStructure.mem_of_mem_relativeClosure_of_cell_saturated D hD hTA ?_ ?_ hzA hzcl
      · rintro c hc hcA ⟨u, huc, huT⟩ v hvc
        exact hT huT (hcell c hc hcA huc hvc)
      · rintro c hc hcT v ⟨hvcl, hvA⟩
        obtain ⟨u, huc, huv⟩ := hclosure c hc (hcT.trans hTA) hvcl hvA
        exact hT (hcT huc) huv
    have hPcl : closure P ∩ A ⊆ P := hclosed hPA fun {_ _} hy hyz => htrans hy hyz
    have hQcl : closure Q ∩ A ⊆ Q := hclosed hQA fun {_ _} hy hyz =>
      ⟨hmem hyz, fun hz => hy.2 (htrans hz (hsymm hyz))⟩
    intro y hy
    change y ∈ P
    by_contra hyP
    have hcover : C ⊆ closure P ∪ closure Q := by
      intro z hz
      by_cases hzP : z ∈ P
      · exact Or.inl (subset_closure hzP)
      · exact Or.inr (subset_closure ⟨hCA hz, hzP⟩)
    have hxC : (C ∩ closure P).Nonempty :=
      ⟨x, mem_connectedComponentIn hx, subset_closure hxP⟩
    have hyC : (C ∩ closure Q).Nonempty := ⟨y, hy, subset_closure ⟨hCA hy, hyP⟩⟩
    obtain ⟨z, hzC, hzP, hzQ⟩ :=
      isPreconnected_closed_iff.mp
        (isPreconnected_connectedComponentIn : IsPreconnected C) _ _
        isClosed_closure isClosed_closure hcover hxC hyC
    exact (hQcl ⟨hzQ, hCA hzC⟩).2 (hPcl ⟨hzP, hCA hzC⟩)
  · rw [connectedComponentIn_eq_empty hx]
    exact empty_subset _

namespace OMinStructure

/-- In a definable set, a path component and its connected component coincide. -/
theorem pathComponentIn_eq_connectedComponentIn (S : OMinStructure) [DefinableRealField S] {n : ℕ}
    {A : Set (Rn n)} (hA : S.Definable A) (x : Rn n) :
    pathComponentIn A x = connectedComponentIn A x := by
  apply subset_antisymm
  · by_cases hx : x ∈ A
    · exact (isPathConnected_pathComponentIn hx).isConnected.isPreconnected.subset_connectedComponentIn
        (mem_pathComponentIn_self hx) pathComponentIn_subset
    · intro y hy
      exact (hx (JoinedIn.source_mem hy)).elim
  · obtain ⟨D, hD, _⟩ := (S.chapter2 n).2.2.1 [A] (by simpa using hA)
    apply D.connectedComponentIn_subset_of_relation hD
      (r := JoinedIn A) (fun _ => JoinedIn.refl) (fun _ _ => JoinedIn.symm)
      (fun {_ _ _} => JoinedIn.trans) (fun {_ _} h => h.target_mem)
    · intro c _ hcA u v hu hv
      exact (c.isPathConnected.joinedIn u hu v hv).mono hcA
    · intro c _ hcA z hzcl hzA
      obtain ⟨y, hy, h⟩ := S.exists_joinedIn_of_mem_closure c.definable hcA hzA hzcl
      exact ⟨y, hy, h.symm⟩

/-- Every connected component of a definable set is path connected. -/
theorem isPathConnected_connectedComponentIn (S : OMinStructure) [DefinableRealField S] {n : ℕ}
    {A : Set (Rn n)} {x : Rn n} (hA : S.Definable A) (hx : x ∈ A) :
    IsPathConnected (connectedComponentIn A x) := by
  rw [← S.pathComponentIn_eq_connectedComponentIn hA]
  exact isPathConnected_pathComponentIn hx

end OMinStructure

end LeanOMIN
