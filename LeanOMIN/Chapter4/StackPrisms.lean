import LeanOMIN.Chapter4.ModelSections
import LeanOMIN.Chapter4.RadialBands

open Set Geometry

namespace LeanOMIN

/-- A point or consecutive pair of cuts in a finite vertical stack. -/
abbrev StackSlot (k : ℕ) :=
  {p : Fin k × Fin k // p.1 ≤ p.2 ∧ p.2.val ≤ p.1.val + 1}

/-- An open graph or an open band over a specified open simplex. -/
abbrev StackPrism {S : OMinStructure} {n : ℕ}
    {K : SimplicialComplex ℝ (Rn n)} {F : Set (Rn (n + 1))}
    (D : SimplexSectionFamily S K F) := Σ s : SimplexFace K, StackSlot (D.size s)

/-- Heights on the faces, with both order and restriction information. Both
the actual sections and their integer-height model satisfy this interface. -/
structure StackHeights {S : OMinStructure} {n : ℕ} {K : SimplicialComplex ℝ (Rn n)}
    {F : Set (Rn (n + 1))} (D : SimplexSectionFamily S K F) where
  height : ∀ s : SimplexFace K, Fin (D.size s) → Rn n → ℝ
  continuous : ∀ s i, ContinuousOn (height s i) s.hull
  definable : ∀ s i, S.DefinableMap s.hull (height s i)
  strictMono : ∀ s x, x ∈ s.interior → StrictMono (fun i => height s i x)
  monotone : ∀ s x, x ∈ s.hull → Monotone (fun i => height s i x)
  restrict : ∀ {s t : SimplexFace K} (h : t.val ⊆ s.val) i,
    EqOn (height s i) (height t (D.restrictionIndex h i)) t.hull

namespace SimplexSectionFamily

variable {S : OMinStructure} {n : ℕ} {K : SimplicialComplex ℝ (Rn n)} {F : Set (Rn (n + 1))}
  (D : SimplexSectionFamily S K F)

def actualHeights : StackHeights D where
  height := D.cut
  continuous := D.cut_continuous
  definable := D.cut_definable
  strictMono := fun s _ hx => D.cut_strictMono s hx
  monotone := fun s _ hx => D.cut_monotone s hx
  restrict := D.cut_eqOn_restrictionIndex

noncomputable def modelHeights (hFinite : K.faces.Finite) : StackHeights D where
  height := D.modelCut
  continuous := D.modelCut_continuous hFinite
  definable := D.modelCut_definable hFinite
  strictMono := fun s _ hx => D.modelCut_strictMono hFinite s hx
  monotone := D.modelCut_monotone hFinite
  restrict := D.modelCut_eqOn_restrictionIndex hFinite

end SimplexSectionFamily

namespace StackPrism

variable {S : OMinStructure} {n : ℕ} {K : SimplicialComplex ℝ (Rn n)} {F : Set (Rn (n + 1))}
  {D : SimplexSectionFamily S K F}

abbrev face (i : StackPrism D) := i.1
abbrev lower (i : StackPrism D) := i.2.val.1
abbrev upper (i : StackPrism D) := i.2.val.2

theorem lower_le_upper (i : StackPrism D) : i.lower ≤ i.upper := i.2.property.1

theorem upper_le_succ (i : StackPrism D) : i.upper.val ≤ i.lower.val + 1 := i.2.property.2

theorem finite (hFinite : K.faces.Finite) : Finite (StackPrism D) := by
  letI : Finite (SimplexFace K) := hFinite
  infer_instance

/-- The order on prisms depends only on the simplex face and the restriction
indices of its two vertical endpoints. -/
def IsFaceOf (i j : StackPrism D) : Prop :=
  ∃ h : i.face.val ⊆ j.face.val,
    D.restrictionIndex h j.lower ≤ i.lower ∧ i.upper ≤ D.restrictionIndex h j.upper

theorem isFaceOf_refl (i : StackPrism D) : i.IsFaceOf i := by
  refine ⟨Finset.Subset.refl _, ?_⟩
  rw [D.restrictionIndex_refl, D.restrictionIndex_refl]
  exact ⟨le_rfl, le_rfl⟩

theorem IsFaceOf.trans {i j k : StackPrism D} (hij : i.IsFaceOf j) (hjk : j.IsFaceOf k) :
    i.IsFaceOf k := by
  obtain ⟨hij, hil, hiu⟩ := hij
  obtain ⟨hjk, hjl, hju⟩ := hjk
  refine ⟨hij.trans hjk, ?_⟩
  rw [D.restrictionIndex_comp hjk hij, D.restrictionIndex_comp hjk hij]
  exact ⟨(D.restrictionIndex_monotone hij hjl).trans hil,
    hiu.trans (D.restrictionIndex_monotone hij hju)⟩

theorem eq_of_isFaceOf_same_base {s : SimplexFace K} {i j : StackSlot (D.size s)}
    (h₁ : IsFaceOf (⟨s, i⟩ : StackPrism D) ⟨s, j⟩)
    (h₂ : IsFaceOf (⟨s, j⟩ : StackPrism D) ⟨s, i⟩) : i = j := by
  obtain ⟨_, h1l, h1u⟩ := h₁
  obtain ⟨_, h2l, h2u⟩ := h₂
  change D.restrictionIndex (Finset.Subset.refl s.val) j.val.1 ≤ i.val.1 at h1l
  change i.val.2 ≤ D.restrictionIndex (Finset.Subset.refl s.val) j.val.2 at h1u
  change D.restrictionIndex (Finset.Subset.refl s.val) i.val.1 ≤ j.val.1 at h2l
  change j.val.2 ≤ D.restrictionIndex (Finset.Subset.refl s.val) i.val.2 at h2u
  simp only [D.restrictionIndex_refl] at h1l h1u h2l h2u
  exact Subtype.ext (Prod.ext (h2l.antisymm h1l) (h1u.antisymm h2u))

theorem IsFaceOf.antisymm {i j : StackPrism D} (hij : i.IsFaceOf j) (hji : j.IsFaceOf i) :
    i = j := by
  rcases i with ⟨s, i⟩
  rcases j with ⟨t, j⟩
  have he : s = t := Subtype.ext (Finset.Subset.antisymm hij.choose hji.choose)
  subst t
  exact congrArg (fun a : StackSlot (D.size s) => (⟨s, a⟩ : StackPrism D))
    (eq_of_isFaceOf_same_base hij hji)

def rank (i : StackPrism D) : ℕ := i.face.val.card + if i.lower = i.upper then 0 else 1

theorem rank_lt_of_proper_face {i j : StackPrism D} (hij : i.IsFaceOf j) (hne : i ≠ j) :
    i.rank < j.rank := by
  rcases i with ⟨s, i⟩
  rcases j with ⟨t, j⟩
  obtain ⟨hSub, hLo, hUp⟩ := hij
  change s.val ⊆ t.val at hSub
  change D.restrictionIndex hSub j.val.1 ≤ i.val.1 at hLo
  change i.val.2 ≤ D.restrictionIndex hSub j.val.2 at hUp
  by_cases hst : s = t
  · subst t
    simp only [D.restrictionIndex_refl] at hLo hUp
    have hNe : i ≠ j := fun h => hne (by rw [h])
    have hIL : i.val.1 ≤ i.val.2 := i.property.1
    have hIR : i.val.2.val ≤ i.val.1.val + 1 := i.property.2
    have hJR : j.val.2.val ≤ j.val.1.val + 1 := j.property.2
    have he : i.val.1 = i.val.2 := by
      by_contra hf
      apply hNe
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext
      · omega
      · omega
    have hj : j.val.1 ≠ j.val.2 := by
      intro h
      apply hNe
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext <;> omega
    simp only [rank, lower, upper, face, he, hj, if_true, if_false]
    omega
  · have hCard := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hSub, fun h => hst (Subtype.ext h)⟩)
    change s.val.card + (if i.val.1 = i.val.2 then 0 else 1) <
      t.val.card + (if j.val.1 = j.val.2 then 0 else 1)
    by_cases hj : j.val.1 = j.val.2
    · have hI : i.val.1 = i.val.2 := by
        rw [← hj] at hUp
        exact i.property.1.antisymm (hUp.trans hLo)
      simp [hj, hI, hCard]
    · simp [hj]
      split <;> omega

/-- The closed graph or band spanned by the prism. -/
def closedPart (H : StackHeights D) (i : StackPrism D) : Set (Rn n × ℝ) :=
  closedVerticalBand i.face.hull (H.height i.face i.lower) (H.height i.face i.upper)

/-- The graph or strict band over the intrinsic interior of the base face. -/
def openPart (H : StackHeights D) (i : StackPrism D) : Set (Rn n × ℝ) :=
  {p | p.1 ∈ i.face.interior ∧
    p.2 ∈ Icc (H.height i.face i.lower p.1) (H.height i.face i.upper p.1) ∧
    (i.lower ≠ i.upper → p.2 ∈ Ioo (H.height i.face i.lower p.1) (H.height i.face i.upper p.1))}

theorem openPart_subset_closedPart (H : StackHeights D) (i : StackPrism D) :
    i.openPart H ⊆ i.closedPart H :=
  fun _ hp => ⟨i.face.interior_subset_hull hp.1, hp.2.1⟩

theorem closedPart_compact (H : StackHeights D) (i : StackPrism D) :
    IsCompact (i.closedPart H) :=
  isCompact_closedVerticalBand i.face.compact_hull (H.continuous _ _) (H.continuous _ _)

theorem closedPart_definable (H : StackHeights D) (i : StackPrism D) :
    DefinableSetOf S.Definable (i.closedPart H) :=
  S.definableClosedVerticalBand (i.face.definable_hull S) (H.definable _ _) (H.definable _ _)

theorem closure_openPart (H : StackHeights D) (i : StackPrism D) :
    closure (i.openPart H) = i.closedPart H := by
  by_cases h : i.lower = i.upper
  · let f (x : Rn n) := (x, H.height i.face i.lower x)
    have hFc : ContinuousOn f i.face.hull :=
      continuousOn_id.prodMk (H.continuous _ _)
    have hC : i.closedPart H = f '' i.face.hull := by
      ext ⟨x, y⟩
      change (x ∈ i.face.hull ∧ y ∈ Icc _ _) ↔ _
      rw [← h, Icc_self]
      constructor
      · rintro ⟨hx, hy⟩
        exact ⟨x, hx, Prod.ext rfl (mem_singleton_iff.mp hy).symm⟩
      · rintro ⟨x', hx', he⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp he
        exact ⟨hx', rfl⟩
    have hO : i.openPart H = f '' i.face.interior := by
      ext ⟨x, y⟩
      constructor
      · intro hp
        have hIcc := hp.2.1
        rw [← h, Icc_self] at hIcc
        exact ⟨x, hp.1, Prod.ext rfl (mem_singleton_iff.mp hIcc).symm⟩
      · rintro ⟨x', hx', he⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp he
        exact ⟨hx', ⟨le_rfl, h ▸ le_rfl⟩, fun h' => (h' h).elim⟩
    apply Subset.antisymm (closure_minimal (i.openPart_subset_closedPart H) (i.closedPart_compact H).isClosed)
    rw [hO, hC, ← i.face.closure_interior]
    exact (i.face.closure_interior.symm ▸ hFc : ContinuousOn f (closure i.face.interior)).image_closure
  · have hO : i.openPart H = {p : Rn n × ℝ | p.1 ∈ i.face.interior ∧
          p.2 ∈ Ioo (H.height i.face i.lower p.1) (H.height i.face i.upper p.1)} := by
      ext p
      exact ⟨fun hp => ⟨hp.1, hp.2.2 h⟩, fun hp => ⟨hp.1, Ioo_subset_Icc_self hp.2, fun _ => hp.2⟩⟩
    rw [hO]
    simpa only [i.face.closure_interior] using
      (closure_band_eq_closedBand
        (i.face.closure_interior.symm ▸ H.continuous i.face i.lower :
          ContinuousOn (H.height i.face i.lower) (closure i.face.interior))
        (i.face.closure_interior.symm ▸ H.continuous i.face i.upper :
          ContinuousOn (H.height i.face i.upper) (closure i.face.interior))
        (fun x hx => H.strictMono _ x hx (i.lower_le_upper.lt_of_ne h)))

/-- Testing a point in an open prism against a closed prism recovers exactly
the combinatorial face relation. -/
theorem mem_closedPart_iff_isFaceOf (H : StackHeights D) {i j : StackPrism D} {p : Rn n × ℝ}
    (hp : p ∈ i.openPart H) : p ∈ j.closedPart H ↔ i.IsFaceOf j := by
  constructor
  · intro hM
    have hSub := SimplexFace.subset_of_mem_interior_of_mem_hull hp.1 hM.1
    have hHull := i.face.interior_subset_hull hp.1
    let l := D.restrictionIndex hSub j.lower
    let u := D.restrictionIndex hSub j.upper
    have hBounds : p.2 ∈ Icc (H.height i.face l p.1) (H.height i.face u p.1) := by
      rw [← H.restrict hSub j.lower hHull, ← H.restrict hSub j.upper hHull]
      exact hM.2
    have hMono := H.strictMono i.face p.1 hp.1
    refine ⟨hSub, ?_⟩
    by_cases he : i.lower = i.upper
    · have hEqual : H.height i.face i.lower p.1 = p.2 :=
        hp.2.1.1.antisymm (he.symm ▸ hp.2.1.2)
      exact ⟨hMono.le_iff_le.mp (hBounds.1.trans_eq hEqual.symm),
        hMono.le_iff_le.mp ((he ▸ hEqual).trans_le hBounds.2)⟩
    · have hLt := hMono.lt_iff_lt.mp (hBounds.1.trans_lt (hp.2.2 he).2)
      have hLt' := hMono.lt_iff_lt.mp ((hp.2.2 he).1.trans_le hBounds.2)
      have hAdj := i.upper_le_succ
      constructor <;> omega
  · rintro ⟨hSub, hL, hU⟩
    have hHull := i.face.interior_subset_hull hp.1
    have hMono := H.monotone i.face p.1 hHull
    refine ⟨SimplexFace.hull_mono hSub hHull, ?_⟩
    rw [H.restrict hSub j.lower hHull, H.restrict hSub j.upper hHull]
    exact ⟨(hMono hL).trans hp.2.1.1, hp.2.1.2.trans (hMono hU)⟩

theorem disjoint_openParts (H : StackHeights D) {i j : StackPrism D} (hne : i ≠ j) :
    Disjoint (i.openPart H) (j.openPart H) := by
  apply disjoint_left.mpr
  intro p hpi hpj
  exact hne (((mem_closedPart_iff_isFaceOf H hpi).mp (j.openPart_subset_closedPart H hpj)).antisymm
    ((mem_closedPart_iff_isFaceOf H hpj).mp (i.openPart_subset_closedPart H hpi)))

theorem openPart_nonempty (H : StackHeights D) (i : StackPrism D) : (i.openPart H).Nonempty := by
  let x := i.face.centroid
  let l := H.height i.face i.lower x
  let u := H.height i.face i.upper x
  have hx : x ∈ i.face.interior := i.face.centroid_mem_interior
  by_cases h : i.lower = i.upper
  · have he : l = u := congrArg (fun j => H.height i.face j x) h
    exact ⟨(x, l), hx, ⟨le_rfl, he.le⟩, fun h' => (h' h).elim⟩
  · have hlt : l < u := H.strictMono _ x hx (i.lower_le_upper.lt_of_ne h)
    obtain ⟨t, hlt, htu⟩ := exists_between hlt
    exact ⟨(x, t), hx, ⟨hlt.le, htu.le⟩, fun _ => ⟨hlt, htu⟩⟩

theorem openPart_definable (H : StackHeights D) (i : StackPrism D) :
    DefinableSetOf S.Definable (i.openPart H) := by
  let l := H.height i.face i.lower
  let u := H.height i.face i.upper
  have hL : S.DefinableMap i.face.interior l :=
    S.definable_restrict i.face.interior_subset_hull (i.face.definable_interior S) (H.definable _ _)
  have hU : S.DefinableMap i.face.interior u :=
    S.definable_restrict i.face.interior_subset_hull (i.face.definable_interior S) (H.definable _ _)
  by_cases h : i.lower = i.upper
  · have he : i.openPart H = rawGraph i.face.interior l := by
      ext ⟨x, t⟩
      change (x ∈ i.face.interior ∧ t ∈ Icc _ _ ∧ (_ → t ∈ Ioo _ _)) ↔ x ∈ i.face.interior ∧ t = l x
      rw [← h, Icc_self]
      simp [l]
    rw [he]
    exact hL
  · have he : i.openPart H = {p : Rn n × ℝ | p.1 ∈ i.face.interior ∧ p.2 ∈ Ioo (l p.1) (u p.1)} := by
      ext p
      exact ⟨fun hp => ⟨hp.1, hp.2.2 h⟩,
        fun hp => ⟨hp.1, Ioo_subset_Icc_self hp.2, fun _ => hp.2⟩⟩
    rw [he]
    exact S.definableBoundedBand hL hU

theorem exists_openPart_of_localBounds (H : StackHeights D) {s : SimplexFace K}
    {x : Rn n} (hx : x ∈ s.interior) {t : ℝ} {a b : Fin (D.size s)}
    (ht : t ∈ Icc (H.height s a x) (H.height s b x)) :
    ∃ i : StackPrism D, i.face = s ∧ (x, t) ∈ i.openPart H := by
  let c (i : Fin (D.size s)) := H.height s i x
  rcases mem_range_or_exists_mem_cutGap (H.strictMono s x hx) t with ⟨j, hj⟩ | ⟨g, hg⟩
  · change c j = t at hj
    refine ⟨⟨s, ⟨(j, j), le_rfl, Nat.le_succ j.val⟩⟩, rfl, ?_⟩
    exact ⟨hx, hj.symm ▸ ⟨le_rfl, le_rfl⟩, fun h => (h rfl).elim⟩
  · have hg' : t ∈ cutGap c g := hg
    have ha : a.val < g.val := by
      by_contra! h
      exact ht.1.not_gt (hg'.2 a h)
    have hb : g.val ≤ b.val := by
      by_contra! h
      exact ht.2.not_gt (hg'.1 b h)
    let l : Fin (D.size s) := ⟨g.val - 1, by omega⟩
    let u : Fin (D.size s) := ⟨g.val, hb.trans_lt b.isLt⟩
    have hlu : l ≤ u := by change g.val - 1 ≤ g.val; omega
    have hAdj : u.val ≤ l.val + 1 := by change g.val ≤ g.val - 1 + 1; omega
    have hLt : c l < t := hg'.1 l (by change g.val - 1 < g.val; omega)
    have hUt : t < c u := hg'.2 u le_rfl
    exact ⟨⟨s, ⟨(l, u), hlu, hAdj⟩⟩, rfl, hx, ⟨hLt.le, hUt.le⟩, fun _ => ⟨hLt, hUt⟩⟩

theorem exists_openPart_of_mem_closedPart (H : StackHeights D) (hFinite : K.faces.Finite)
    {j : StackPrism D} {p : Rn n × ℝ} (hp : p ∈ j.closedPart H) :
    ∃ i : StackPrism D, p ∈ i.openPart H ∧ i.IsFaceOf j := by
  obtain ⟨s, hs, _⟩ := SimplexFace.existsUnique_of_mem_space hFinite (j.face.hull_subset_space hp.1)
  have hj := SimplexFace.subset_of_mem_interior_of_mem_hull hs hp.1
  have hS := s.interior_subset_hull hs
  have ht : p.2 ∈ Icc (H.height s (D.restrictionIndex hj j.lower) p.1)
      (H.height s (D.restrictionIndex hj j.upper) p.1) := by
    rw [← H.restrict hj j.lower hS, ← H.restrict hj j.upper hS]
    exact hp.2
  obtain ⟨i, _, hi⟩ := exists_openPart_of_localBounds H hs ht
  exact ⟨i, hi, (mem_closedPart_iff_isFaceOf H hi).mp hp⟩

theorem closedPart_mono (H : StackHeights D) {i j : StackPrism D} (h : i.IsFaceOf j) :
    i.closedPart H ⊆ j.closedPart H := by
  rw [← i.closure_openPart H]
  exact closure_minimal (fun _ hx => (mem_closedPart_iff_isFaceOf H hx).mpr h) (j.closedPart_compact H).isClosed

theorem closedPart_diff_openPart_eq_iUnion (H : StackHeights D) (hFinite : K.faces.Finite)
    (j : StackPrism D) :
    j.closedPart H \ j.openPart H =
      ⋃ i : {i : StackPrism D // i.IsFaceOf j ∧ i ≠ j}, i.val.closedPart H := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi, hij⟩ := exists_openPart_of_mem_closedPart H hFinite hp.1
    have hne : i ≠ j := fun h => hp.2 (h ▸ hi)
    exact mem_iUnion.mpr ⟨⟨i, hij, hne⟩, i.openPart_subset_closedPart H hi⟩
  · intro hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    refine ⟨closedPart_mono H i.property.1 hi, fun hj => i.property.2 ?_⟩
    exact i.property.1.antisymm ((mem_closedPart_iff_isFaceOf H hj).mp hi)

theorem exists_common_face_of_mem_inter (H : StackHeights D) (hFinite : K.faces.Finite)
    {i j : StackPrism D} {p : Rn n × ℝ} (hp : p ∈ i.closedPart H ∩ j.closedPart H) :
    ∃ k : StackPrism D, k.IsFaceOf i ∧ k.IsFaceOf j ∧ p ∈ k.closedPart H := by
  obtain ⟨k, hk, hki⟩ := exists_openPart_of_mem_closedPart H hFinite hp.1
  exact ⟨k, hki, (mem_closedPart_iff_isFaceOf H hk).mp hp.2, k.openPart_subset_closedPart H hk⟩

end StackPrism

end LeanOMIN
