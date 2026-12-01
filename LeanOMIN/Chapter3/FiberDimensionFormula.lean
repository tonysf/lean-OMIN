import LeanOMIN.Chapter3.FiberDimension

open Set

namespace LeanOMIN

private theorem exists_dim_eq_of_sUnion_list {S : OMinStructure} {n : ℕ}
    {L : List (Set (Rn n))} (hL : ∀ B ∈ L, S.Definable B) (hU : (⋃₀ {B | B ∈ L}).Nonempty) :
    ∃ B ∈ L, S.dim (⋃₀ {C | C ∈ L}) = S.dim B := by
  obtain ⟨k, hk, hInj⟩ := OMinStructure.exists_dim_eq (S := S) hU
  obtain ⟨B, hB, hInjB⟩ := (OMinStructure.injectsRn_sUnion_list_iff hL).mp hInj
  refine ⟨B, hB, le_antisymm ?_ (OMinStructure.dim_mono (subset_sUnion_of_mem hB))⟩
  rw [hk]
  exact OMinStructure.coe_le_dim_iff.mpr hInjB

/-- The dimension of a cylindrical cell is the sum of the dimensions of its
prefix projection and any nonempty fiber. -/
theorem IsCylindricalCell.dim_eq_prefix_add_dim_coordinateFiber {S : OMinStructure} {m n : ℕ}
    {C : CellOf S.Definable (m + n)} (hC : IsCylindricalCell S C)
    {a : Rn m} (ha : (coordinateFiber a C.carrier).Nonempty) :
    S.dim C.carrier = S.dim (prefixProjection m n C.carrier) + S.dim (coordinateFiber a C.carrier) := by
  obtain ⟨p, k, hp, hk, hSum⟩ := hC.exists_coordinateFiber_dim ha
  rw [hC.dim_eq, hp, hk, ← hSum]
  rfl

/-- Over a definable parameter set on which the fiber dimension is constant,
the total dimension is the parameter dimension plus the fiber dimension. -/
theorem OMinStructure.dim_inter_rawProdSet_univ_of_const_coordinateFiberDim (S : OMinStructure)
    {m n : ℕ} {A : Set (Rn (m + n))} {X : Set (Rn m)}
    (hA : S.Definable A) (hX : S.Definable X) {d : WithBot ℕ}
    (hDim : ∀ a ∈ X, S.dim (coordinateFiber a A) = d) :
    S.dim (A ∩ rawProdSet m n X univ) = S.dim X + d := by
  classical
  let T := A ∩ rawProdSet m n X univ
  have hProjSub : prefixProjection m n T ⊆ X := by
    rintro a ⟨y, hy⟩
    have h := (mem_rawProdSet.mp hy.2).1
    simpa only [splitAtEquiv_fin_append] using h
  have hFiber (a : Rn m) (ha : a ∈ X) : coordinateFiber a T = coordinateFiber a A := by
    ext y
    simp [T, coordinateFiber, ha]
  have hTopEmpty (h : ∀ a ∈ X, coordinateFiber a A = ∅) : T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨⟨a, y⟩, rfl⟩ := (splitAtEquiv m n).symm.surjective z
    rw [splitAtEquiv_symm_apply] at hz
    have ha := hProjSub ⟨y, hz⟩
    have hy : y ∈ coordinateFiber a A := hz.1
    rw [h a ha] at hy
    exact hy
  change S.dim T = S.dim X + d
  by_cases hd : d = ⊥
  · rw [hTopEmpty (fun a ha => OMinStructure.dim_eq_bot_iff.mp ((hDim a ha).trans hd)), hd]
    simp
  by_cases hXEmpty : X = ∅
  · rw [hTopEmpty (fun a ha => (hXEmpty ▸ ha : a ∈ (∅ : Set (Rn m))).elim), hXEmpty]
    simp
  have hXne := nonempty_iff_ne_empty.mpr hXEmpty
  have hProjT : prefixProjection m n T = X := by
    apply Subset.antisymm hProjSub
    intro a ha
    apply coordinateFiber_nonempty_iff.mp
    rw [hFiber a ha]
    apply nonempty_iff_ne_empty.mpr
    intro hEmpty
    exact hd ((hDim a ha).symm.trans (OMinStructure.dim_eq_bot_iff.mpr hEmpty))
  have hT : S.Definable T := S.definable_inter hA (S.definable_prod hX S.definable_univ)
  obtain ⟨D, hAdapt, hCells, hShared⟩ := S.hasSharedPrefixCellDecomposition (m + n) [T] (by simpa using hT)
  let contained := D.cells.filter (fun c => decide (c.carrier ⊆ T))
  have hContained {c : CellOf S.Definable (m + n)} (hc : c ∈ contained) :
      c ∈ D.cells ∧ c.carrier ⊆ T := by
    simpa [contained] using hc
  have hCover {z : Rn (m + n)} (hz : z ∈ T) : ∃ c ∈ contained, z ∈ c.carrier := by
    obtain ⟨c, hc, hzc⟩ := D.cover z
    have hSub : c.carrier ⊆ T := (hAdapt T (by simp) c hc).resolve_right
      (fun hdis => disjoint_left.mp hdis hzc hz)
    exact ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true hSub⟩, hzc⟩
  have hProjCell {c : CellOf S.Definable (m + n)} (hSub : c.carrier ⊆ T) :
      prefixProjection m n c.carrier ⊆ X := by
    rintro a ⟨y, hy⟩
    exact hProjSub ⟨y, hSub hy⟩
  have hTne : T.Nonempty := by
    obtain ⟨a, ha⟩ := hXne
    rw [← hProjT] at ha
    obtain ⟨y, hy⟩ := ha
    exact ⟨Fin.append a y, hy⟩
  obtain ⟨B, _, hProj, _⟩ := hShared.exists_prefixDecomposition
  apply le_antisymm
  · obtain ⟨c, hc, hSub, hDimT⟩ := OMinStructure.exists_dim_eq_cell D hAdapt hCells hTne
    obtain ⟨b, _, hProjEq⟩ := hProj c hc
    obtain ⟨a, ha⟩ := b.isConnected.1
    have haProj : a ∈ prefixProjection m n c.carrier := hProjEq.symm ▸ ha
    have haX := hProjCell hSub haProj
    rw [hDimT, ← (hCells c hc).dim_eq,
      (hCells c hc).dim_eq_prefix_add_dim_coordinateFiber (coordinateFiber_nonempty_iff.mpr haProj),
      ← hDim a haX]
    exact add_le_add (OMinStructure.dim_mono (hProjCell hSub))
      (OMinStructure.dim_mono (fun _ hy => (hSub hy).1))
  · let projections := contained.map (fun c => prefixProjection m n c.carrier)
    have hDefProjection : ∀ P ∈ projections, S.Definable P := by
      intro P hP
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hP
      exact S.definable_projection c.definable
    have hUnionProjection : ⋃₀ {P | P ∈ projections} = X := by
      ext a
      constructor
      · rintro ⟨P, hP, ha⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hP
        exact hProjCell (hContained hc).2 ha
      · intro ha
        rw [← hProjT] at ha
        obtain ⟨y, hy⟩ := ha
        obtain ⟨c, hc, hcy⟩ := hCover hy
        exact ⟨_, List.mem_map_of_mem hc, ⟨y, hcy⟩⟩
    obtain ⟨P, hP, hDimP⟩ := exists_dim_eq_of_sUnion_list hDefProjection (hUnionProjection.symm ▸ hXne)
    rw [hUnionProjection] at hDimP
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hP
    obtain ⟨b, hb, hProjC⟩ := hProj c (hContained hc).1
    obtain ⟨a, ha⟩ := b.isConnected.1
    have haProj : a ∈ prefixProjection m n c.carrier := hProjC.symm ▸ ha
    have haX := hProjCell (hContained hc).2 haProj
    let fibers := contained.map (fun c => coordinateFiber a c.carrier)
    have hDefFibers : ∀ F ∈ fibers, S.Definable F := by
      intro F hF
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hF
      exact S.definableCoordinateFiber u.definable a
    have hUnionFiber : ⋃₀ {F | F ∈ fibers} = coordinateFiber a T := by
      ext y
      constructor
      · rintro ⟨F, hF, hy⟩
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hF
        exact (hContained hu).2 hy
      · intro hy
        obtain ⟨u, hu, huy⟩ := hCover hy
        exact ⟨_, List.mem_map_of_mem hu, huy⟩
    have hFiberTne : (coordinateFiber a T).Nonempty := coordinateFiber_nonempty_iff.mpr (hProjT.symm ▸ haX)
    obtain ⟨F, hF, hMax⟩ := exists_dim_eq_of_sUnion_list hDefFibers (hUnionFiber.symm ▸ hFiberTne)
    rw [hUnionFiber, hFiber a haX, hDim a haX] at hMax
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hF
    have hUne : (coordinateFiber a u.carrier).Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro hEmpty
      exact hd (hMax.trans (OMinStructure.dim_eq_bot_iff.mpr hEmpty))
    obtain ⟨b', hb', hProjU⟩ := hProj u (hContained hu).1
    have ha' : a ∈ b'.carrier := hProjU ▸ coordinateFiber_nonempty_iff.mp hUne
    have hEq : b' = b := by
      by_contra hNe
      exact disjoint_left.mp (B.disjoint.forall (fun _ _ h => h.symm) hb' hb hNe) ha' ha
    have hDimProjU : S.dim (prefixProjection m n u.carrier) = S.dim X := by
      rw [hProjU, hEq, ← hProjC, ← hDimP]
    have hDimU : S.dim u.carrier = S.dim X + d := by
      rw [(hCells u (hContained hu).1).dim_eq_prefix_add_dim_coordinateFiber hUne, hDimProjU, ← hMax]
    rw [← hDimU]
    exact OMinStructure.dim_mono (hContained hu).2

/-- The additive dimension formula of Coste's Theorem 3.18. -/
theorem OMinStructure.dim_inter_fiberDimensionLevel (S : OMinStructure)
    {m n : ℕ} {A : Set (Rn (m + n))} (hA : S.Definable A) (d : WithBot ℕ) :
    let X := {a : Rn m | S.dim (coordinateFiber a A) = d}
    S.dim (A ∩ rawProdSet m n X univ) = S.dim X + d :=
  S.dim_inter_rawProdSet_univ_of_const_coordinateFiberDim hA
    (S.definable_dim_coordinateFiber_eq hA d) (fun _ ha => ha)

end LeanOMIN
