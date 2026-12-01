import LeanOMIN.Chapter3.DefinableChoice

open Set Function

namespace LeanOMIN

namespace OMinStructure

/-- The predicate in Coste's Definition 3.14: a definable injection from
`Rn d` has its image in `A`. -/
def InjectsRn (S : OMinStructure) {n : ℕ} (d : ℕ) (A : Set (Rn n)) : Prop :=
  ∃ φ : Rn d → Rn n, S.DefinableMap univ φ ∧ InjOn φ univ ∧ MapsTo φ univ A

variable {S : OMinStructure} {n m d e : ℕ} {A B : Set (Rn n)}

theorem injectsRn_zero_iff : S.InjectsRn 0 A ↔ A.Nonempty := by
  constructor
  · rintro ⟨φ, _, _, hφ⟩
    exact ⟨φ 0, hφ (mem_univ _)⟩
  · rintro ⟨a, ha⟩
    refine ⟨fun _ => a, S.definable_const _ a S.definable_univ, ?_, fun _ _ => ha⟩
    intro x _ y _ _
    exact funext fun i => i.elim0

theorem InjectsRn.mono (h : S.InjectsRn d A) (hAB : A ⊆ B) : S.InjectsRn d B := by
  obtain ⟨φ, hφ, hInj, hMap⟩ := h
  exact ⟨φ, hφ, hInj, fun _ hx => hAB (hMap hx)⟩

theorem InjectsRn.of_le (h : S.InjectsRn d A) (hed : e ≤ d) : S.InjectsRn e A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hed
  obtain ⟨φ, hφ, hInj, hMap⟩ := h
  let j : Rn e → Rn (e + k) := fun x => Fin.append x (0 : Rn k)
  have hDefJ : S.DefinableMap univ j :=
    S.definableMap_graphCell_section (S.definable_const _ (0 : Rn k) S.definable_univ)
  have hJ : Injective j := by
    intro x y heq
    have he := congrArg (fun z => (splitAtEquiv e k z).1) heq
    simpa only [j, splitAtEquiv_fin_append] using he
  refine ⟨φ ∘ j, S.definable_comp hDefJ hφ (mapsTo_univ _ _), ?_, fun _ _ => hMap (mem_univ _)⟩
  exact hInj.comp hJ.injOn (mapsTo_univ _ _)

theorem injectsRn_univ (S : OMinStructure) (n : ℕ) : S.InjectsRn n (univ : Set (Rn n)) :=
  ⟨fun x => x, S.definableMap_coordinateEmbedding (Embedding.refl (Fin n)) S.definable_univ,
    injective_id.injOn, mapsTo_univ _ _⟩

/-- A definable map that is injective on its domain preserves injections into it. -/
theorem InjectsRn.image (h : S.InjectsRn d A) {f : Rn n → Rn m}
    (hf : S.DefinableMap A f) (hinj : InjOn f A) : S.InjectsRn d (f '' A) := by
  obtain ⟨φ, hφ, hInj, hMap⟩ := h
  exact ⟨f ∘ φ, S.definable_comp hφ hf hMap, hinj.comp hInj hMap,
    fun x hx => ⟨φ x, hMap hx, rfl⟩⟩

private theorem mem_swappedGraph {f : Rn n → Rn m} {x : Rn n} {y : Rn m} :
    Fin.append y x ∈ reindexSet finAddFlip (graphCell A f) ↔ x ∈ A ∧ y = f x := by
  let flip : Fin (n + m) ≃ Fin (m + n) := finAddFlip
  have hswap : (reindexRn flip).symm (Fin.append y x) = Fin.append x y := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [flip]
  change Fin.append y x ∈ reindexSet flip (graphCell A f) ↔ _
  rw [mem_reindexSet, hswap, fin_append_mem_graphCell]

/-- Definable choice lifts an injection from the image to the original domain. -/
theorem InjectsRn.of_image [DefinableRealField S] {f : Rn n → Rn m}
    (h : S.InjectsRn d (f '' A)) (hf : S.DefinableMap A f) : S.InjectsRn d A := by
  let T : Set (Rn (m + n)) := reindexSet finAddFlip (graphCell A f)
  have hDefT : S.Definable T := S.definable_reindex _ (S.definableGraphCell hf)
  have hProj : prefixProjection m n T = f '' A := by
    ext y
    simp only [T, mem_prefixProjection, mem_swappedGraph, mem_image]
    exact ⟨fun ⟨x, hx, hy⟩ => ⟨x, hx, hy.symm⟩, fun ⟨x, hx, hy⟩ => ⟨x, hx, hy.symm⟩⟩
  obtain ⟨g, hg, hMaps⟩ := S.definableChoice_of_cellDecomposition hDefT
  rw [hProj] at hg hMaps
  have hSection {y : Rn m} (hy : y ∈ f '' A) : g y ∈ A ∧ y = f (g y) :=
    mem_swappedGraph.mp (hMaps hy)
  obtain ⟨φ, hφ, hInj, hMap⟩ := h
  refine ⟨g ∘ φ, S.definable_comp hφ hg hMap, ?_, fun _ hx => (hSection (hMap hx)).1⟩
  intro x hx y hy he
  apply hInj hx hy
  exact (hSection (hMap hx)).2.trans (congrArg f he) |>.trans (hSection (hMap hy)).2.symm

theorem injectsRn_image_iff [DefinableRealField S] {f : Rn n → Rn m}
    (hf : S.DefinableMap A f) (hinj : InjOn f A) :
    S.InjectsRn d (f '' A) ↔ S.InjectsRn d A :=
  ⟨fun h => h.of_image hf, fun h => h.image hf hinj⟩

end OMinStructure

/-- The definable chart of a cylindrical cell attains its recursive dimension. -/
theorem IsCylindricalCell.injectsRn {S : OMinStructure} [DefinableRealField S]
    {n : ℕ} {c : CellOf S.Definable n} (hc : IsCylindricalCell S c) :
    S.InjectsRn c.shape.dim c.carrier := by
  obtain ⟨φ, hφ, hBij⟩ := hc.exists_definableBijection
  exact ⟨φ, hφ, hBij.injOn, hBij.mapsTo⟩

namespace OMinStructure

variable {S : OMinStructure} {n d : ℕ} {A B : Set (Rn n)}

/-- A set with nonempty interior admits a definable injection from its ambient space. -/
theorem injectsRn_of_interior_nonempty [DefinableRealField S] (hA : (interior A).Nonempty) :
    S.InjectsRn n A := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
  let U := Metric.ball x r
  obtain ⟨D, hAdapt, hCells⟩ := (S.chapter2 n).2.2.1 [U]
    (by simpa using S.definableOpenBall x r)
  obtain ⟨y, hy, c, hc, hDim, hyc⟩ := dense_iff_inter_open.mp
    (D.dense_fullDimension hCells) U Metric.isOpen_ball ⟨x, Metric.mem_ball_self hr⟩
  have hSub : c.carrier ⊆ U := (hAdapt U (by simp) c hc).resolve_right
    (fun hdis => disjoint_left.mp hdis hyc hy)
  have hInj := (hCells c hc).injectsRn.mono (hSub.trans (hBall.trans interior_subset))
  rwa [hDim] at hInj

/-- Every dimension attained in a definable union is attained in one member. -/
theorem InjectsRn.union [DefinableRealField S] (h : S.InjectsRn d (A ∪ B))
    (hA : S.Definable A) (hB : S.Definable B) :
    S.InjectsRn d A ∨ S.InjectsRn d B := by
  obtain ⟨φ, hφ, hInj, hMap⟩ := h
  let U := {z ∈ univ | φ z ∈ A}
  let V := {z ∈ univ | φ z ∈ B}
  have hU : S.Definable U := S.definable_preimageOn hφ hA
  have hV : S.Definable V := S.definable_preimageOn hφ hB
  obtain ⟨D, hAdapt, hCells⟩ := (S.chapter2 d).2.2.1 [U, V] (by
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact hU
    · exact hV)
  obtain ⟨x, _, c, hc, hDim, hxc⟩ := dense_iff_inter_open.mp
    (D.dense_fullDimension hCells) univ isOpen_univ ⟨0, mem_univ _⟩
  have hCell := (hCells c hc).injectsRn
  rw [hDim] at hCell
  have hInto {T : Set (Rn n)} (hMem : {z ∈ univ | φ z ∈ T} ∈ [U, V])
      (hx : φ x ∈ T) : S.InjectsRn d T := by
    have hSub : c.carrier ⊆ {z ∈ univ | φ z ∈ T} :=
      (hAdapt _ hMem c hc).resolve_right (fun hdis => disjoint_left.mp hdis hxc ⟨mem_univ _, hx⟩)
    have hRestr : S.DefinableMap c.carrier φ :=
      S.definable_restrict (subset_univ _) c.definable hφ
    exact (hCell.image hRestr (hInj.mono (subset_univ _))).mono
      (image_subset_iff.mpr fun _ hy => (hSub hy).2)
  rcases hMap (x := x) (mem_univ _) with hx | hx
  · exact Or.inl (hInto (by simp [U]) hx)
  · exact Or.inr (hInto (by simp [V]) hx)

/-- In a finite definable union, an injection dimension is attained in a member. -/
theorem injectsRn_sUnion_list_iff [DefinableRealField S] {sets : List (Set (Rn n))}
    (hsets : ∀ B ∈ sets, S.Definable B) :
    S.InjectsRn d (⋃₀ {B | B ∈ sets}) ↔ ∃ B ∈ sets, S.InjectsRn d B := by
  have hAux (L : List (Set (Rn n))) (hL : ∀ B ∈ L, S.Definable B) :
      S.Definable (⋃₀ {B | B ∈ L}) ∧
        (S.InjectsRn d (⋃₀ {B | B ∈ L}) ↔ ∃ B ∈ L, S.InjectsRn d B) := by
    induction L with
    | nil =>
      have hEmpty : ¬ S.InjectsRn d (∅ : Set (Rn n)) :=
        fun h => (injectsRn_zero_iff.mp (h.of_le (Nat.zero_le _))).ne_empty rfl
      simpa using And.intro (S.definable_empty (n := n)) hEmpty
    | cons C L ih =>
      obtain ⟨hDef, hInj⟩ := ih (fun B hB => hL B (List.mem_cons_of_mem _ hB))
      have hEq : ⋃₀ {B | B ∈ C :: L} = C ∪ ⋃₀ {B | B ∈ L} := by
        ext x
        simp only [mem_sUnion, mem_setOf_eq, List.mem_cons, mem_union]
        constructor
        · rintro ⟨B, rfl | hB, hx⟩
          · exact Or.inl hx
          · exact Or.inr ⟨B, hB, hx⟩
        · rintro (hx | ⟨B, hB, hx⟩)
          · exact ⟨C, Or.inl rfl, hx⟩
          · exact ⟨B, Or.inr hB, hx⟩
      have hC := hL C List.mem_cons_self
      rw [hEq]
      refine ⟨S.definable_union hC hDef, ?_⟩
      constructor
      · intro h
        rcases h.union hC hDef with h | h
        · exact ⟨C, List.mem_cons_self, h⟩
        · obtain ⟨B, hB, h⟩ := hInj.mp h
          exact ⟨B, List.mem_cons_of_mem _ hB, h⟩
      · rintro ⟨B, hB, h⟩
        rcases List.mem_cons.mp hB with rfl | hB
        · exact h.mono subset_union_left
        · exact h.mono (subset_sUnion_of_mem hB |>.trans subset_union_right)
  exact (hAux sets hsets).2

/-- An infinite definable set has an embedded definable copy of the real line. -/
theorem injectsRn_one_iff_infinite [DefinableRealField S] (hA : S.Definable A) :
    S.InjectsRn 1 A ↔ A.Infinite := by
  constructor
  · rintro ⟨φ, _, hInj, hMap⟩
    letI : Infinite (Rn 1) := Infinite.of_injective realEquivRn1 realEquivRn1.injective
    exact infinite_of_injOn_mapsTo hInj hMap infinite_univ
  · intro hInf
    by_contra hNoInj
    classical
    obtain ⟨D, hAdapt, hCells⟩ := (S.chapter2 n).2.2.1 [A] (by simpa using hA)
    let cells := D.cells.filter (fun c => decide (c.carrier ⊆ A))
    have hFinite : (⋃ c ∈ {c | c ∈ cells}, c.carrier).Finite :=
      cells.finite_toSet.biUnion fun c hc => by
        have hmem := List.mem_filter.mp (show c ∈ cells from hc)
        have hSub : c.carrier ⊆ A := of_decide_eq_true hmem.2
        have hDim : c.shape.dim = 0 := by
          by_contra hNonzero
          exact hNoInj (((hCells c hmem.1).injectsRn.mono hSub).of_le (Nat.pos_of_ne_zero hNonzero))
        exact (c.subsingleton_of_dimension_zero hDim).finite
    apply hInf (hFinite.subset ?_)
    intro x hx
    obtain ⟨c, hc, hxc⟩ := D.cover x
    have hSub : c.carrier ⊆ A := (hAdapt A (by simp) c hc).resolve_right
      (fun hdis => disjoint_left.mp hdis hxc hx)
    exact mem_iUnion₂.mpr ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true hSub⟩, hxc⟩

end OMinStructure
end LeanOMIN
