import LeanOMIN.Chapter5.FamilyPrismModels

/-!
# Adaptation of lifted stack prisms

Each open prism maps into one cell of the original frontier stack. Compact
vertical fibers lie between frontier cuts, so the prisms cover the pullback
of the compact target and of its selected subfamilies.
-/

open Set Function Geometry

namespace LeanOMIN

/-- Change the horizontal coordinates in a parameter fiber, keeping its
parameter and its last coordinate. -/
def familyLiftBaseMap {m n : ℕ} (φ : Rn m × Rn n → Rn n) (q : Rn m × Rn (n + 1)) : Rn (n + 1) :=
  liftBaseMap (fun x => φ (q.1, x)) q.2

@[simp] theorem familyLiftBaseMap_append {m n : ℕ} (φ : Rn m × Rn n → Rn n)
    (t : Rn m) (x : Rn n) (r : Rn 1) :
    familyLiftBaseMap φ (t, Fin.append x r) = Fin.append (φ (t, x)) r :=
  liftBaseMap_append _ _ _

/-- Membership in the pulled family can be read after lifting its base map. -/
theorem mem_familyBaseFiberPreimage_iff {m n : ℕ} {C : Set (Rn m)} {K : Set (Rn n)}
    {φ : Rn m × Rn n → Rn n} {A : Set (Rn (m + (n + 1)))} {q : Rn m × Rn (n + 1)} :
    q ∈ familyBaseFiberPreimage C K φ A ↔
      q.1 ∈ C ∧ (splitAtEquiv n 1 q.2).1 ∈ K ∧ Fin.append q.1 (familyLiftBaseMap φ q) ∈ A := Iff.rfl

theorem familySlice_familyBaseFiberPreimage {m n : ℕ} {C : Set (Rn m)} {K : Set (Rn n)}
    {φ : Rn m × Rn n → Rn n} {A : Set (Rn (m + (n + 1)))} {t : Rn m} (ht : t ∈ C) :
    familySlice (familyBaseFiberPreimage C K φ A) t =
      baseFiberPreimage K (fun x => φ (t, x)) (coordinateFiber t A) := by
  ext z
  exact and_iff_right ht

namespace FrontierStackDecomposition

variable {S : OMinStructure} {m n : ℕ}
  {F : Set (Rn (m + (n + 1)))} {targets : List (Set (Rn ((m + n) + 1)))}
  (D : FrontierStackDecomposition S (m := m + n) F targets)
  {C B : Set (Rn m)} {K : SimplicialComplex ℝ (Rn n)} {φ : Rn m × Rn n → Rn n}
  (E : FamilySimplexSections S C K (familyBaseFiberPreimage C K.space φ F))
  (hBC : B ⊆ C)
  (b : SimplexFace K → {b // b ∈ D.base.cells})
  (hMap : ∀ s t, t ∈ C → MapsTo (fun x => Fin.append t (φ (t, x))) s.interior (b s).val.carrier)
  (hSize : E.size = fun s => D.size (b s))
  (hCuts : ∀ s i, EqOn (E.cut s (Fin.cast (congrFun hSize s).symm i))
      (fun q => D.cut (b s) i (Fin.append q.1 (φ q))) (C ×ˢ s.interior))

include b hMap hSize hCuts in
private theorem exists_topCell_for_openPrism (i : E.Prism) :
    ∃ c ∈ D.top.cells,
      MapsTo (fun q => Fin.append q.1 (familyLiftBaseMap φ q)) (E.openPrismFamily hBC i) c.core.carrier := by
  let s := i.1
  let l := i.2.val.1
  let u := i.2.val.2
  let e := Fin.cast (congrFun hSize s)
  let a := e l
  let d := e u
  let Q := D.stack (b s)
  have hMem {c} (hc : c ∈ Q.cells) : c ∈ D.top.cells := by
    rw [D.cells_eq]
    exact List.mem_flatMap.mpr ⟨b s, List.mem_attach _ _, hc⟩
  have hCut (j : Fin (E.size s)) (t : Rn m) (ht : t ∈ C) (x : Rn n) (hx : x ∈ s.interior) :
      E.cut s j (t, x) = D.cut (b s) (e j) (Fin.append t (φ (t, x))) := by
    have he := hCuts s (e j) (show (t, x) ∈ C ×ˢ s.interior from ⟨ht, hx⟩)
    change E.cut s (Fin.cast (congrFun hSize s).symm (e j)) (t, x) = _ at he
    have hCancel : Fin.cast (congrFun hSize s).symm (e j) = j := Fin.ext rfl
    rw [hCancel] at he
    exact he
  by_cases hEq : l = u
  · refine ⟨Q.graph a, hMem (Q.mem_cells_iff.mpr (Or.inl ⟨a, rfl⟩)), ?_⟩
    rintro ⟨t, z⟩ ⟨ht, ⟨x, r⟩, hp, rfl⟩
    change Fin.append t (familyLiftBaseMap φ (t, appendRealLinearEquiv n (x, r))) ∈ _
    rw [appendRealLinearEquiv_apply, familyLiftBaseMap_append]
    have he : Fin.append t (Fin.append (φ (t, x)) (scalarToRn1 r)) =
        Fin.append (Fin.append t (φ (t, x))) (scalarToRn1 r) := by
      simpa using (Fin.append_assoc t (φ (t, x)) (scalarToRn1 r)).symm
    rw [he]
    have hx : x ∈ s.interior := hp.1
    have hBound : r ∈ Icc (E.cut s l (t, x)) (E.cut s u (t, x)) := hp.2.1
    have hr : r = E.cut s l (t, x) := (hEq.symm ▸ hBound.2).antisymm hBound.1
    exact (Q.mem_graph _ _ _).mpr ⟨hMap s t (hBC ht) hx, hr.trans (hCut l t (hBC ht) x hx)⟩
  · let j : Fin (D.size (b s) + 1) := ⟨d.val, Nat.lt_succ_of_lt d.isLt⟩
    refine ⟨Q.gap j, hMem (Q.mem_cells_iff.mpr (Or.inr ⟨j, rfl⟩)), ?_⟩
    rintro ⟨t, z⟩ ⟨ht, ⟨x, r⟩, hp, rfl⟩
    change Fin.append t (familyLiftBaseMap φ (t, appendRealLinearEquiv n (x, r))) ∈ _
    rw [appendRealLinearEquiv_apply, familyLiftBaseMap_append]
    have he : Fin.append t (Fin.append (φ (t, x)) (scalarToRn1 r)) =
        Fin.append (Fin.append t (φ (t, x))) (scalarToRn1 r) := by
      simpa using (Fin.append_assoc t (φ (t, x)) (scalarToRn1 r)).symm
    rw [he]
    have hx : x ∈ s.interior := hp.1
    have hxCell := hMap s t (hBC ht) hx
    have hStrict := D.cut_strictMono (b s) _ hxCell
    have hlt : l.val < u.val := i.2.property.1.lt_of_ne hEq
    have hAdj : u.val ≤ l.val + 1 := i.2.property.2
    have hr : r ∈ Ioo (E.cut s l (t, x)) (E.cut s u (t, x)) := hp.2.2 hEq
    have hL := (hCut l t (hBC ht) x hx) ▸ hr.1
    have hU := (hCut u t (hBC ht) x hx) ▸ hr.2
    refine (Q.mem_gap _ _ _).mpr ⟨hxCell, ?_, ?_⟩
    · intro k hk
      have hk' : k.val < u.val := hk
      have hLe : k ≤ a := by change k.val ≤ l.val; omega
      exact (hStrict.monotone hLe).trans_lt hL
    · intro k hk
      exact hU.trans_le (hStrict.monotone (show d ≤ k from hk))

include b hMap hSize hCuts in
/-- The adapted stack makes membership in each target constant on every
open prism after pulling back the base map. -/
theorem openPrismFamily_subset_of_meets_target {A : Set (Rn (m + (n + 1)))} (hA : A ∈ targets)
    (i : E.Prism) {q : Rn m × Rn (n + 1)} (hq : q ∈ E.openPrismFamily hBC i)
    (hqA : q ∈ familyBaseFiberPreimage B K.space φ A) :
    E.openPrismFamily hBC i ⊆ familyBaseFiberPreimage B K.space φ A := by
  obtain ⟨c, hc, hMapC⟩ := D.exists_topCell_for_openPrism E hBC b hMap hSize hCuts i
  have hCell : c.core ∈ D.top.toCdcd.cells := List.mem_map.mpr ⟨c, hc, rfl⟩
  have hqA' := (mem_familyBaseFiberPreimage_iff.mp hqA).2.2
  have hC : c.core.carrier ⊆ A := by
    rcases D.adapted A (List.mem_cons_of_mem _ hA) c.core hCell with h | h
    · exact h
    · exact (disjoint_left.mp h (hMapC hq) hqA').elim
  intro q hq
  refine mem_familyBaseFiberPreimage_iff.mpr ⟨hq.choose, ?_, hC (hMapC hq)⟩
  obtain ⟨⟨x, r⟩, hx, he⟩ := hq.choose_spec
  rw [← he, appendRealLinearEquiv_apply, splitAtEquiv_fin_append]
  exact i.1.hull_subset_space (i.1.interior_subset_hull hx.1)

/-- A compact target whose vertical frontiers occur among the cuts is
covered by the open prisms of the pulled arrangement. -/
theorem exists_openPrismFamily_of_mem_pullback [DefinableRealField S] (hK : K.faces.Finite)
    {A : Set (Rn (m + (n + 1)))} (hCompact : ∀ t ∈ B, IsCompact (coordinateFiber t A))
    (hFrontier : ∀ t ∈ B, fiberFrontier (coordinateFiber t A) ⊆ coordinateFiber t F)
    {q : Rn m × Rn (n + 1)} (hq : q ∈ familyBaseFiberPreimage B K.space φ A) :
    ∃ i : E.Prism, q ∈ E.openPrismFamily hBC i := by
  obtain ⟨t, z⟩ := q
  obtain ⟨⟨x, r⟩, rfl⟩ := (appendRealLinearEquiv n).surjective z
  obtain ⟨ht, hz⟩ := hq
  have hz' : Fin.append x (scalarToRn1 r) ∈ baseFiberPreimage K.space (fun x => φ (t, x))
      (coordinateFiber t A) := by simpa only [appendRealLinearEquiv_apply] using hz
  obtain ⟨hx, hr⟩ := fin_append_mem_baseFiberPreimage.mp hz'
  obtain ⟨s, hs, _⟩ := SimplexFace.existsUnique_of_mem_space hK hx
  obtain ⟨l, u, hl, hu, hBounds⟩ := realFiber_fiberFrontier_bounds (hCompact t ht)
    (show r ∈ realFiber (coordinateFiber t A) (φ (t, x)) from hr)
  have hlF : (t, Fin.append x (scalarToRn1 l)) ∈ familyBaseFiberPreimage C K.space φ F :=
    ⟨hBC ht, fin_append_mem_baseFiberPreimage.mpr ⟨hx, hFrontier t ht hl⟩⟩
  have huF : (t, Fin.append x (scalarToRn1 u)) ∈ familyBaseFiberPreimage C K.space φ F :=
    ⟨hBC ht, fin_append_mem_baseFiberPreimage.mpr ⟨hx, hFrontier t ht hu⟩⟩
  obtain ⟨a, ha⟩ := (E.frontier_mem t (hBC ht) s x hs l).mp hlF
  obtain ⟨b, hb⟩ := (E.frontier_mem t (hBC ht) s x hs u).mp huF
  have hI : r ∈ Icc (E.cut s a (t, x)) (E.cut s b (t, x)) := by rwa [← ha, ← hb]
  obtain ⟨i, _, hi⟩ := StackPrism.exists_openPart_of_localBounds (E.fiber (hBC ht)).actualHeights hs hI
  exact ⟨i, ht, mem_image_of_mem _ hi⟩

end FrontierStackDecomposition

end LeanOMIN
