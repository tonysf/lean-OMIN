import LeanOMIN.Chapter5.FamilyConeCorrection

/-!
# Uniform assembly of cone-cell charts

The model cells and their incidence relation are fixed. On each real fiber,
the open target cells have the same incidence. Correcting the charts along
the boundary in increasing rank gives a definable family of bijections.
-/

open Set Function

namespace LeanOMIN

/-- A fixed finite cone-cell arrangement and a family of target arrangements
with the same incidence. The preliminary charts preserve a linear projection. -/
structure FamilyConicCells (S : OMinStructure) {m n k : ℕ} (C : Set (Rn m))
    (L : Rn n →ₗ[ℝ] Rn k) (ι : Type*) where
  model : ι → Set (Rn n)
  modelOpen : ι → Set (Rn n)
  target : ι → Set (Rn m × Rn n)
  targetOpen : ι → Set (Rn m × Rn n)
  center : ι → Rn n
  face : ι → ι → Prop
  rank : ι → ℕ
  face_trans : ∀ {i j k}, face i j → face j k → face i k
  rank_lt : ∀ {i j}, face i j → i ≠ j → rank i < rank j
  modelOpen_subset : ∀ i, modelOpen i ⊆ model i
  targetOpen_subset : ∀ i, targetOpen i ⊆ target i
  model_cover : ∀ i u, u ∈ model i → ∃ j, u ∈ modelOpen j ∧ face j i
  target_cover : ∀ i q, q ∈ target i → ∃ j, q ∈ targetOpen j ∧ face j i
  model_mem_iff_face : ∀ {i j u}, u ∈ modelOpen j → (u ∈ model i ↔ face j i)
  target_mem_iff_face : ∀ {i j q}, q ∈ targetOpen j → (q ∈ target i ↔ face j i)
  model_compact : ∀ i, IsCompact (model i)
  model_definable : ∀ i, S.Definable (model i)
  modelOpen_definable : ∀ i, S.Definable (modelOpen i)
  target_definable : ∀ i, DefinableSetOf S.Definable (target i)
  target_base : ∀ i q, q ∈ target i → q.1 ∈ C
  center_mem_open : ∀ i, center i ∈ modelOpen i
  model_cone : ∀ i, model i = insert (center i) (coneOver (center i) (model i \ modelOpen i))
  model_rays : ∀ i, HasUniqueRays (center i) (model i \ modelOpen i)
  chart : ∀ i, ∃ f : DefinableFamilyMap S (C ×ˢ model i) (target i),
    (∀ t ∈ C, ContinuousOn (fun u => f.toFun (t, u)) (model i)) ∧
    (∀ t ∈ C, BijOn (fun u => f.toFun (t, u)) (model i) (familySlice (target i) t)) ∧
    (∀ t ∈ C, BijOn (fun u => f.toFun (t, u)) (modelOpen i) (familySlice (targetOpen i) t)) ∧
    ∀ q ∈ C ×ˢ model i, L (f.toFun q) = L q.2

namespace FamilyConicCells

variable {S : OMinStructure} {m n k : ℕ} {C : Set (Rn m)}
  {L : Rn n →ₗ[ℝ] Rn k} {ι : Type*} (D : FamilyConicCells S C L ι)

abbrev modelBoundary (i : ι) := D.model i \ D.modelOpen i
abbrev targetBoundary (i : ι) := D.target i \ D.targetOpen i
abbrev ProperFace (i : ι) := {j // D.face j i ∧ j ≠ i}

/-- Restrict to a family of cells closed under taking faces. -/
def restrict (P : Set ι) (hFaces : ∀ ⦃i j⦄, i ∈ P → D.face j i → j ∈ P) : FamilyConicCells S C L P where
  model i := D.model i.val
  modelOpen i := D.modelOpen i.val
  target i := D.target i.val
  targetOpen i := D.targetOpen i.val
  center i := D.center i.val
  face j i := D.face j.val i.val
  rank i := D.rank i.val
  face_trans := D.face_trans
  rank_lt h hn := D.rank_lt h fun he => hn (Subtype.ext he)
  modelOpen_subset i := D.modelOpen_subset i.val
  targetOpen_subset i := D.targetOpen_subset i.val
  model_cover i u hu := by
    obtain ⟨j, hj, hFace⟩ := D.model_cover i.val u hu
    exact ⟨⟨j, hFaces i.property hFace⟩, hj, hFace⟩
  target_cover i q hq := by
    obtain ⟨j, hj, hFace⟩ := D.target_cover i.val q hq
    exact ⟨⟨j, hFaces i.property hFace⟩, hj, hFace⟩
  model_mem_iff_face := D.model_mem_iff_face
  target_mem_iff_face := D.target_mem_iff_face
  model_compact i := D.model_compact i.val
  model_definable i := D.model_definable i.val
  modelOpen_definable i := D.modelOpen_definable i.val
  target_definable i := D.target_definable i.val
  target_base i := D.target_base i.val
  center_mem_open i := D.center_mem_open i.val
  model_cone i := D.model_cone i.val
  model_rays i := D.model_rays i.val
  chart i := D.chart i.val

private theorem modelOpen_disjoint {i j : ι} (h : i ≠ j) : Disjoint (D.modelOpen i) (D.modelOpen j) := by
  refine disjoint_left.mpr fun x hi hj => ?_
  have hij := (D.model_mem_iff_face hi).mp (D.modelOpen_subset j hj)
  have hji := (D.model_mem_iff_face hj).mp (D.modelOpen_subset i hi)
  exact (D.rank_lt hij h).not_gt (D.rank_lt hji h.symm)

private theorem targetOpen_disjoint {i j : ι} (h : i ≠ j) : Disjoint (D.targetOpen i) (D.targetOpen j) := by
  refine disjoint_left.mpr fun x hi hj => ?_
  have hij := (D.target_mem_iff_face hi).mp (D.targetOpen_subset j hj)
  have hji := (D.target_mem_iff_face hj).mp (D.targetOpen_subset i hi)
  exact (D.rank_lt hij h).not_gt (D.rank_lt hji h.symm)

private theorem modelBoundary_eq_union_open (i : ι) :
    D.modelBoundary i = ⋃ j : D.ProperFace i, D.modelOpen j.val := by
  ext x
  constructor
  · rintro ⟨hx, hNot⟩
    obtain ⟨j, hxj, hFace⟩ := D.model_cover i x hx
    exact mem_iUnion.mpr ⟨⟨j, hFace, fun h => hNot (h ▸ hxj)⟩, hxj⟩
  · intro hx
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
    exact ⟨(D.model_mem_iff_face hxj).mpr j.property.1,
      fun hi => disjoint_left.mp (D.modelOpen_disjoint j.property.2) hxj hi⟩

private theorem targetBoundary_slice_eq_union_open (i : ι) (t : Rn m) :
    familySlice (D.targetBoundary i) t = ⋃ j : D.ProperFace i, familySlice (D.targetOpen j.val) t := by
  ext x
  change (t, x) ∈ D.targetBoundary i ↔ _
  constructor
  · rintro ⟨hx, hNot⟩
    obtain ⟨j, hxj, hFace⟩ := D.target_cover i (t, x) hx
    exact mem_iUnion.mpr ⟨⟨j, hFace, fun h => hNot (h ▸ hxj)⟩, hxj⟩
  · intro hx
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
    exact ⟨(D.target_mem_iff_face hxj).mpr j.property.1,
      fun hi => disjoint_left.mp (D.targetOpen_disjoint j.property.2) hxj hi⟩

private theorem modelBoundary_eq_union_closed (i : ι) :
    D.modelBoundary i = ⋃ j : D.ProperFace i, D.model j.val := by
  ext x
  constructor
  · rw [D.modelBoundary_eq_union_open]
    intro hx
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨j, D.modelOpen_subset j hxj⟩
  · intro hx
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
    have hvMem : x ∈ D.model i := by
      have hJi : D.model j.val ⊆ D.model i := by
        intro y hy
        obtain ⟨w, hw, hWj⟩ := D.model_cover j y hy
        exact (D.model_mem_iff_face hw).mpr (D.face_trans hWj j.property.1)
      exact hJi hxj
    refine ⟨hvMem, fun hi => ?_⟩
    have he := (D.model_mem_iff_face hi).mp hxj
    exact (D.rank_lt j.property.1 j.property.2).not_gt (D.rank_lt he j.property.2.symm)

private theorem bijOn_iUnion_of_disjoint_targets {α β κ : Type*} {f : α → β}
    {A : κ → Set α} {B : κ → Set β} (hf : ∀ i, BijOn f (A i) (B i))
    (hD : ∀ {i j}, i ≠ j → Disjoint (B i) (B j)) : BijOn f (⋃ i, A i) (⋃ i, B i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, (hf i).mapsTo hi⟩
  · intro x hx y hy he
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    have hij : i = j := by
      by_contra hn
      exact disjoint_left.mp (hD hn) ((hf i).mapsTo hi) (he.symm ▸ (hf j).mapsTo hj)
    subst j
    exact (hf i).injOn hi hj he
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    obtain ⟨x, hx, rfl⟩ := (hf i).surjOn hi
    exact ⟨x, mem_iUnion.mpr ⟨i, hx⟩, rfl⟩

private theorem bijOn_sdiff {α β : Type*} {f : α → β} {A A' : Set α} {B B' : Set β}
    (h : BijOn f A B) (h' : BijOn f A' B') (hSub : A' ⊆ A) : BijOn f (A \ A') (B \ B') := by
  refine ⟨?_, h.injOn.mono diff_subset, ?_⟩
  · intro x hx
    refine ⟨h.mapsTo hx.1, fun hOut => ?_⟩
    obtain ⟨y, hy, he⟩ := h'.surjOn hOut
    exact hx.2 ((h.injOn (hSub hy) hx.1 he) ▸ hy)
  · intro y hy
    obtain ⟨x, hx, he⟩ := h.surjOn hy.1
    exact ⟨x, ⟨hx, fun hX => hy.2 (he ▸ h'.mapsTo hX)⟩, he⟩

private def layer (d : ℕ) : Set (Rn n) := ⋃ i : {i // D.rank i < d}, D.model i.val

private theorem mem_layer {d : ℕ} {x : Rn n} : x ∈ D.layer d ↔ ∃ i, D.rank i < d ∧ x ∈ D.model i := by
  simp only [layer, mem_iUnion, Subtype.exists, exists_prop]

private structure PartialChart (d : ℕ) where
  map : Rn m × Rn n → Rn n
  definable : S.DefinableMap (C ×ˢ D.layer d) map
  continuous : ∀ t ∈ C, ContinuousOn (fun u => map (t, u)) (D.layer d)
  preserves : ∀ q ∈ C ×ˢ D.layer d, L (map q) = L q.2
  bijOpen : ∀ i, D.rank i < d → ∀ t ∈ C,
    BijOn (fun u => map (t, u)) (D.modelOpen i) (familySlice (D.targetOpen i) t)

private theorem boundary_subset_layer {i : ι} {d : ℕ} (h : D.rank i = d) :
    D.modelBoundary i ⊆ D.layer d := by
  intro x hx
  rw [D.modelBoundary_eq_union_open] at hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  exact D.mem_layer.mpr ⟨j.val, h ▸ D.rank_lt j.property.1 j.property.2, D.modelOpen_subset j hj⟩

private theorem exists_correctedChart [Finite ι] (hC : S.Definable C) {d : ℕ}
    (P : D.PartialChart d) (i : ι) (hi : D.rank i = d) :
    ∃ f : Rn m × Rn n → Rn n, S.DefinableMap (C ×ˢ D.model i) f ∧
      (∀ t ∈ C, ContinuousOn (fun u => f (t, u)) (D.model i)) ∧
      (∀ t ∈ C, BijOn (fun u => f (t, u)) (D.modelOpen i) (familySlice (D.targetOpen i) t)) ∧
      EqOn f P.map (C ×ˢ D.modelBoundary i) ∧ ∀ q ∈ C ×ˢ D.model i, L (f q) = L q.2 := by
  classical
  obtain ⟨θ, hθc, hθbij, hθopen, hProjθ⟩ := D.chart i
  let B := D.modelBoundary i
  have hBSub := D.boundary_subset_layer hi
  have hBdef : S.Definable B := S.definable_inter (D.model_definable i) (S.definable_compl (D.modelOpen_definable i))
  have hBCompact : IsCompact B := by
    change IsCompact (D.modelBoundary i)
    rw [D.modelBoundary_eq_union_closed]
    exact isCompact_iUnion fun j => D.model_compact j.val
  have hBP : C ×ˢ B ⊆ C ×ˢ D.layer d := fun _ h => ⟨h.1, hBSub h.2⟩
  have hOld (t : Rn m) (ht : t ∈ C) : BijOn (fun u => P.map (t, u)) B (familySlice (D.targetBoundary i) t) := by
    change BijOn (fun u => P.map (t, u)) (D.modelBoundary i) (familySlice (D.targetBoundary i) t)
    rw [D.modelBoundary_eq_union_open, D.targetBoundary_slice_eq_union_open]
    apply bijOn_iUnion_of_disjoint_targets
    · intro j
      exact P.bijOpen j.val (hi ▸ D.rank_lt j.property.1 j.property.2) t ht
    · intro j k hNe
      exact disjoint_left.mpr fun u hu hv => disjoint_left.mp
        (D.targetOpen_disjoint (fun he => hNe (Subtype.ext he))) hu hv
  by_cases hNe : B.Nonempty
  · obtain ⟨x, hx⟩ := hNe
    have hCenter : D.center i ∈ coneOver (D.center i) B :=
      ⟨(0, x), ⟨⟨le_rfl, zero_le_one⟩, hx⟩, conePoint_zero _ _⟩
    have hCone : D.model i = coneOver (D.center i) B := (D.model_cone i).trans (insert_eq_of_mem hCenter)
    have hChartBoundary (t : Rn m) (ht : t ∈ C) :
        BijOn (fun u => θ.toFun (t, u)) B (familySlice (D.targetBoundary i) t) :=
      bijOn_sdiff (hθbij t ht) (hθopen t ht) (D.modelOpen_subset i)
    let θ' : DefinableFamilyMap S (C ×ˢ coneOver (D.center i) B) (D.target i) := {
      toFun := θ.toFun
      definable_domain := by rw [← hCone]; exact θ.definable_domain
      definable_toFun := by rw [← hCone]; exact θ.definable_toFun
      mapsInto := by rw [← hCone]; exact θ.mapsInto }
    have hφ := S.definable_restrict hBP (S.definable_prod hC hBdef) P.definable
    obtain ⟨f, hf, hfc, hfb, hEq, hProj⟩ := S.exists_familyConeCellCorrection L hC hBdef hBCompact
      (fun h => h.2 (D.center_mem_open i)) (D.model_rays i) (D.target_definable i) (D.target_base i) θ'
      (fun t ht => by
        change ContinuousOn (fun u => θ.toFun (t, u)) _
        rw [← hCone]
        exact hθc t ht)
      (fun t ht => by
        change BijOn (fun u => θ.toFun (t, u)) _ _
        rw [← hCone]
        exact hθbij t ht) hChartBoundary P.map hφ
      (fun t ht => (P.continuous t ht).mono hBSub) hOld
      (fun t ht u hu => hProjθ (t, u) ⟨ht, hCone.symm ▸ hu⟩)
      (fun t ht u hu => P.preserves (t, u) ⟨ht, hBSub hu⟩)
    refine ⟨f, hCone.symm ▸ hf, (fun t ht => hCone.symm ▸ hfc t ht), ?_, hEq,
      fun q hq => hProj q.1 hq.1 q.2 (hCone ▸ hq.2)⟩
    intro t ht
    have hB : BijOn (fun u => f (t, u)) B (familySlice (D.targetBoundary i) t) :=
      (hOld t ht).congr (fun _ hx => (hEq (show (t, _) ∈ C ×ˢ B from ⟨ht, hx⟩)).symm)
    have hFin := bijOn_sdiff (hCone.symm ▸ hfb t ht : BijOn (fun u => f (t, u)) (D.model i) (familySlice (D.target i) t))
      hB (diff_subset : B ⊆ D.model i)
    have hE : D.model i \ B = D.modelOpen i := diff_diff_cancel_left (D.modelOpen_subset i)
    have hE' : familySlice (D.target i) t \ familySlice (D.targetBoundary i) t = familySlice (D.targetOpen i) t :=
      diff_diff_cancel_left (fun _ hx => D.targetOpen_subset i hx)
    rw [hE, hE'] at hFin
    exact hFin
  · exact ⟨θ.toFun, θ.definable_toFun, hθc, hθopen, fun _ h => (hNe ⟨_, h.2⟩).elim, hProjθ⟩

private theorem exists_partialChart [Finite ι] (hC : S.Definable C) (d : ℕ) : Nonempty (D.PartialChart d) := by
  classical
  induction d with
  | zero =>
      have hE : D.layer 0 = ∅ := by
        ext x
        rw [D.mem_layer]
        exact ⟨fun ⟨_, hi, _⟩ => (Nat.not_lt_zero _ hi).elim, fun h => (notMem_empty _ h).elim⟩
      refine ⟨⟨fun _ => 0, ?_, ?_, ?_, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩⟩
      · rw [hE, prod_empty]
        exact S.definable_const _ _ (show DefinableSetOf S.Definable (∅ : Set (Rn m × Rn n)) from S.definable_empty)
      · rw [hE]
        exact fun _ _ => continuousOn_empty _
      · rw [hE, prod_empty]
        exact fun x hx => (notMem_empty x hx).elim
  | succ d ih =>
      obtain ⟨P⟩ := ih
      let J := {i // D.rank i < d + 1}
      let X (i : J) := C ×ˢ D.model i.val
      have hCase (i : J) : ∃ f : Rn m × Rn n → Rn n,
          S.DefinableMap (X i) f ∧
          (∀ t ∈ C, ContinuousOn (fun u => f (t, u)) (D.model i.val)) ∧
          (∀ t ∈ C, BijOn (fun u => f (t, u)) (D.modelOpen i.val) (familySlice (D.targetOpen i.val) t)) ∧
          (D.rank i.val < d → EqOn f P.map (X i)) ∧
          (D.rank i.val = d → EqOn f P.map (C ×ˢ D.modelBoundary i.val)) ∧
          ∀ q ∈ X i, L (f q) = L q.2 := by
        by_cases hi : D.rank i.val < d
        · have hSub : X i ⊆ C ×ˢ D.layer d := fun _ hx => ⟨hx.1, D.mem_layer.mpr ⟨i, hi, hx.2⟩⟩
          exact ⟨P.map, S.definable_restrict hSub (S.definable_prod hC (D.model_definable i)) P.definable,
            fun t ht => (P.continuous t ht).mono (fun _ hx => D.mem_layer.mpr ⟨i, hi, hx⟩),
            P.bijOpen i hi, fun _ _ _ => rfl, fun _ _ _ => rfl,
            fun q hq => P.preserves q (hSub hq)⟩
        · have hRank : D.rank i.val = d := by have := i.property; omega
          obtain ⟨f, hf, hfc, hfb, hEq, hPr⟩ := D.exists_correctedChart hC P i hRank
          exact ⟨f, hf, hfc, hfb, fun h => (hi h).elim, fun _ => hEq, hPr⟩
      choose f hf hfc hfb hOld hBd hPr using hCase
      have hAgree (i j : J) : EqOn (f i) (f j) (X i ∩ X j) := by
        by_cases he : i = j
        · subst j
          exact fun _ _ => rfl
        intro q hq
        have hAux (a b : J) (hn : a ≠ b) (ha : q ∈ X a) (hb : q ∈ X b) : f a q = P.map q := by
          by_cases hRank : D.rank a.val < d
          · exact hOld a hRank ha
          have haRank : D.rank a.val = d := by have := a.property; omega
          refine hBd a haRank ⟨ha.1, ha.2, fun hopen => ?_⟩
          have hFace := (D.model_mem_iff_face hopen).mp hb.2
          have h := D.rank_lt hFace (fun hv => hn (Subtype.ext hv))
          have := b.property
          omega
        exact (hAux i j he hq.1 hq.2).trans (hAux j i (Ne.symm he) hq.2 hq.1).symm
      have hSlice (i : J) (t : Rn m) : familySlice (X i) t = if t ∈ C then D.model i.val else ∅ := by
        by_cases ht : t ∈ C <;> ext x <;> simp only [X, familySlice, mem_setOf_eq, mem_prod, ht, true_and, false_and,
          if_true, if_false, mem_empty_iff_false]
      have hCl (i : J) (t : Rn m) : IsClosed (familySlice (X i) t) := by
        by_cases ht : t ∈ C
        · rw [hSlice, if_pos ht]
          exact (D.model_compact i).isClosed
        · rw [hSlice, if_neg ht]
          exact isClosed_empty
      have hCf (i : J) (t : Rn m) : ContinuousOn (fun u => f i (t, u)) (familySlice (X i) t) := by
        by_cases ht : t ∈ C
        · rw [hSlice, if_pos ht]
          exact hfc i t ht
        · rw [hSlice, if_neg ht]
          exact continuousOn_empty _
      obtain ⟨g, hg, hgc, hEq⟩ := S.exists_familyMap_glue_finite_slices hf hCl hCf hAgree
      have hUnion : (⋃ i, X i) = C ×ˢ D.layer (d + 1) := by
        ext q
        rw [mem_iUnion, mem_prod, D.mem_layer]
        exact ⟨fun ⟨i, hi⟩ => ⟨hi.1, i.val, i.property, hi.2⟩,
          fun ⟨ht, i, hi, hx⟩ => ⟨⟨i, hi⟩, ht, hx⟩⟩
      rw [hUnion] at hg hgc
      refine ⟨⟨g, hg, ?_, ?_, ?_⟩⟩
      · intro t ht
        have he : familySlice (C ×ˢ D.layer (d + 1)) t = D.layer (d + 1) := by
          ext x
          exact and_iff_right ht
        exact he ▸ hgc t
      · intro q hq
        obtain ⟨i, hi, hx⟩ := D.mem_layer.mp hq.2
        let j : J := ⟨i, hi⟩
        have hq' : q ∈ X j := ⟨hq.1, hx⟩
        rw [hEq j hq']
        exact hPr j q hq'
      · intro i hi t ht
        let j : J := ⟨i, hi⟩
        exact (hfb j t ht).congr (fun x hx => (hEq j (show (t, x) ∈ X j from ⟨ht, D.modelOpen_subset i hx⟩)).symm)

/-- Assemble the charts on the full fixed model. Each real fiber map is
continuous and bijective, preserves the projection, and matches all open cells. -/
theorem exists_familyChart [Finite ι] (hC : S.Definable C) :
    ∃ f : Rn m × Rn n → Rn n, S.DefinableMap (C ×ˢ ⋃ i, D.model i) f ∧
      (∀ t ∈ C, ContinuousOn (fun u => f (t, u)) (⋃ i, D.model i)) ∧
      (∀ t ∈ C, BijOn (fun u => f (t, u)) (⋃ i, D.model i) (⋃ i, familySlice (D.target i) t)) ∧
      (∀ q ∈ C ×ˢ ⋃ i, D.model i, L (f q) = L q.2) ∧
      ∀ i t, t ∈ C → BijOn (fun u => f (t, u)) (D.modelOpen i) (familySlice (D.targetOpen i) t) := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let d := (Finset.univ.sup D.rank) + 1
  have hRank (i : ι) : D.rank i < d := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
  have hLayer : D.layer d = ⋃ i, D.model i := by
    ext x
    rw [D.mem_layer, mem_iUnion]
    exact ⟨fun ⟨i, _, hx⟩ => ⟨i, hx⟩, fun ⟨i, hx⟩ => ⟨i, hRank i, hx⟩⟩
  obtain ⟨P⟩ := D.exists_partialChart hC d
  refine ⟨P.map, hLayer ▸ P.definable, fun t ht => hLayer ▸ P.continuous t ht, ?_,
    fun q hq => P.preserves q (hLayer.symm ▸ hq), fun i t ht => P.bijOpen i (hRank i) t ht⟩
  intro t ht
  have hM : (⋃ i, D.model i) = ⋃ i, D.modelOpen i := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨i, hx⟩ => let ⟨j, hj, _⟩ := D.model_cover i x hx; ⟨j, hj⟩,
      fun ⟨i, hx⟩ => ⟨i, D.modelOpen_subset i hx⟩⟩
  have hT : (⋃ i, familySlice (D.target i) t) = ⋃ i, familySlice (D.targetOpen i) t := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨i, hx⟩ => let ⟨j, hj, _⟩ := D.target_cover i (t, x) hx; ⟨j, hj⟩,
      fun ⟨i, hx⟩ => ⟨i, D.targetOpen_subset i hx⟩⟩
  rw [hM, hT]
  exact bijOn_iUnion_of_disjoint_targets (fun i => P.bijOpen i (hRank i) t ht)
    (fun hNe => disjoint_left.mpr fun _ hu hv => disjoint_left.mp (D.targetOpen_disjoint hNe) hu hv)

end FamilyConicCells

end LeanOMIN
