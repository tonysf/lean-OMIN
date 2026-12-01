import LeanOMIN.Chapter4.PrismCellFamily
import LeanOMIN.Chapter5.FamilyBandCharts
import LeanOMIN.Chapter5.FamilyConicAssembly
import LeanOMIN.Chapter5.FamilySectionIncidence

/-!
# Uniform stack-prism charts

The stabilized face indices determine a fixed radial model for the whole
family. Every prism has a definable chart preserving its projection and
carrying its open part onto the corresponding target open prism.
-/

open Set Function Geometry

namespace LeanOMIN.FamilySimplexSections

variable {S : OMinStructure} {m n : ℕ} {C : Set (Rn m)}
  {K : SimplicialComplex ℝ (Rn n)} {F : Set (Rn m × Rn (n + 1))}
  (D : FamilySimplexSections S C K F)

/-- The prism index type depends on the number of cuts on each simplex. -/
abbrev Prism := Σ s : SimplexFace K, StackSlot (D.size s)

variable {B : Set (Rn m)} (hBC : B ⊆ C)

/-- The closed prism in each parameter fiber. -/
def closedPrismFamily (i : D.Prism) : Set (Rn m × Rn (n + 1)) :=
  {q | ∃ ht : q.1 ∈ B, q.2 ∈ StackPrism.encodedClosed (D.fiber (hBC ht)).actualHeights i}

/-- The open prism in each parameter fiber. -/
def openPrismFamily (i : D.Prism) : Set (Rn m × Rn (n + 1)) :=
  {q | ∃ ht : q.1 ∈ B, q.2 ∈ StackPrism.encodedOpen (D.fiber (hBC ht)).actualHeights i}

theorem slice_closedPrismFamily {t : Rn m} (ht : t ∈ B) (i : D.Prism) :
    familySlice (D.closedPrismFamily hBC i) t = StackPrism.encodedClosed (D.fiber (hBC ht)).actualHeights i := by
  ext z
  exact ⟨fun ⟨_, hz⟩ => hz, fun hz => ⟨ht, hz⟩⟩

theorem slice_openPrismFamily {t : Rn m} (ht : t ∈ B) (i : D.Prism) :
    familySlice (D.openPrismFamily hBC i) t = StackPrism.encodedOpen (D.fiber (hBC ht)).actualHeights i := by
  ext z
  exact ⟨fun ⟨_, hz⟩ => hz, fun hz => ⟨ht, hz⟩⟩

private theorem cutRestricted_definable (hBC : B ⊆ C) (hB : S.Definable B) (s : SimplexFace K) (i : Fin (D.size s)) :
    S.DefinableMap (B ×ˢ s.hull) (D.cut s i) := by
  have hSub : B ×ˢ s.hull ⊆ C ×ˢ s.hull := fun _ hx => ⟨hBC hx.1, hx.2⟩
  exact S.definable_restrict hSub (S.definable_prod hB (s.definable_hull S)) (D.cut_definable s i)

private theorem cut_eq_iff_cut_at_reference (hK : K.faces.Finite) {t₀ : Rn m} (ht₀ : t₀ ∈ B)
    (hStable : ∀ t (ht : t ∈ B) (s r : SimplexFace K) (h : r.val ⊆ s.val) (i : Fin (D.size s)),
      (D.fiber (hBC ht)).restrictionIndex h i = (D.fiber (hBC ht₀)).restrictionIndex h i)
    {t : Rn m} (ht : t ∈ B) (s : SimplexFace K) {x : Rn n} (hx : x ∈ s.hull) (i j : Fin (D.size s)) :
    D.cut s i (t, x) = D.cut s j (t, x) ↔ D.cut s i (t₀, x) = D.cut s j (t₀, x) := by
  obtain ⟨r, hr, _⟩ := SimplexFace.existsUnique_of_mem_space hK (s.hull_subset_space hx)
  have h := SimplexFace.subset_of_mem_interior_of_mem_hull hr hx
  have hHull := r.interior_subset_hull hr
  let E := D.fiber (hBC ht)
  let E₀ := D.fiber (hBC ht₀)
  change E.cut s i x = E.cut s j x ↔ E₀.cut s i x = E₀.cut s j x
  rw [E.cut_eqOn_restrictionIndex h i hHull, E.cut_eqOn_restrictionIndex h j hHull,
    E₀.cut_eqOn_restrictionIndex h i hHull, E₀.cut_eqOn_restrictionIndex h j hHull]
  rw [(E.cut_strictMono r hr).injective.eq_iff, (E₀.cut_strictMono r hr).injective.eq_iff]
  exact (hStable t ht s r h i).symm ▸ (hStable t ht s r h j).symm ▸ Iff.rfl

private noncomputable def appendRealHomeomorphDefinable (S : OMinStructure) (n : ℕ) :
    DefinableHomeomorph S (univ : Set (Rn n × ℝ)) (univ : Set (Rn (n + 1))) :=
  DefinableHomeomorph.ofEncoding S (Rn n × ℝ)
    (appendRealLinearEquiv n).continuous (appendRealLinearEquiv n).symm.continuous

private theorem definable_closedPrismFamily (hB : S.Definable B) (i : D.Prism) :
    DefinableSetOf S.Definable (D.closedPrismFamily hBC i) := by
  let e := appendRealLinearEquiv n
  let E := appendRealHomeomorphDefinable S n
  let l := D.cut i.1 i.2.val.1
  let u := D.cut i.1 i.2.val.2
  have hDef := S.definable_familyClosedBand hB (i.1.definable_hull S)
    (D.cutRestricted_definable hBC hB i.1 i.2.val.1) (D.cutRestricted_definable hBC hB i.1 i.2.val.2)
  let p (q : Rn m × Rn (n + 1)) := (q.1, e.symm q.2)
  have hp : S.DefinableMap univ p := S.definableMap_prodMk (S.definableMap_prod_fst _ _)
    (S.definable_comp (S.definableMap_prod_snd _ _) E.definable_inverse (mapsTo_univ _ _))
  have he : D.closedPrismFamily hBC i = p ⁻¹' familyClosedBand B i.1.hull l u := by
    ext ⟨t, z⟩
    change (∃ ht : t ∈ B, z ∈ e '' (_ : Set (Rn n × ℝ))) ↔ (t, e.symm z) ∈ familyClosedBand B i.1.hull l u
    constructor
    · rintro ⟨ht, w, hw, rfl⟩
      rw [e.symm_apply_apply]
      exact ⟨ht, hw⟩
    · intro hz
      exact ⟨hz.1, e.symm z, hz.2, e.apply_symm_apply z⟩
  rw [he]
  simpa only [mem_univ, true_and] using S.definable_preimageOn hp hDef

private theorem exists_closedPrismChart [DefinableRealField S] (hB : S.Definable B) (hK : K.faces.Finite) {t₀ : Rn m} (ht₀ : t₀ ∈ B)
    (hStable : ∀ t (ht : t ∈ B) (s r : SimplexFace K) (h : r.val ⊆ s.val) (i : Fin (D.size s)),
      (D.fiber (hBC ht)).restrictionIndex h i = (D.fiber (hBC ht₀)).restrictionIndex h i)
    (i : D.Prism) :
    let E₀ := D.fiber (hBC ht₀)
    let M := E₀.modelHeights hK
    ∃ f : DefinableFamilyMap S (B ×ˢ StackPrism.encodedClosed M i) (D.closedPrismFamily hBC i),
      (∀ t ∈ B, ContinuousOn (fun u => f.toFun (t, u)) (StackPrism.encodedClosed M i)) ∧
      (∀ t ∈ B, BijOn (fun u => f.toFun (t, u)) (StackPrism.encodedClosed M i) (familySlice (D.closedPrismFamily hBC i) t)) ∧
      (∀ t ∈ B, BijOn (fun u => f.toFun (t, u)) (StackPrism.encodedOpen M i) (familySlice (D.openPrismFamily hBC i) t)) ∧
      ∀ q ∈ B ×ˢ StackPrism.encodedClosed M i, prefixLinearMap n (f.toFun q) = prefixLinearMap n q.2 := by
  let E₀ := D.fiber (hBC ht₀)
  let M := E₀.modelHeights hK
  let s := i.1
  let a := i.2.val.1
  let b := i.2.val.2
  let l (q : Rn m × Rn n) := M.height s a q.2
  let u (q : Rn m × Rn n) := M.height s b q.2
  have hDomain : DefinableSetOf S.Definable (B ×ˢ s.hull) := S.definable_prod hB (s.definable_hull S)
  have hpr := S.definable_restrict (B := B ×ˢ s.hull) (subset_univ _) hDomain (S.definableMap_prod_snd (Rn m) (Rn n))
  have hl : S.DefinableMap (B ×ˢ s.hull) l := S.definable_comp hpr (M.definable s a) (fun _ h => h.2)
  have hu : S.DefinableMap (B ×ˢ s.hull) u := S.definable_comp hpr (M.definable s b) (fun _ h => h.2)
  obtain ⟨g, hg, hgc, hgb, hProj, hEnd⟩ := S.exists_familyClosedBandChart hB (s.definable_hull S) s.compact_hull
    hl hu (D.cutRestricted_definable hBC hB s a) (D.cutRestricted_definable hBC hB s b)
    (fun t ht => ⟨M.continuous s a, M.continuous s b, D.cut_continuous t (hBC ht) s a, D.cut_continuous t (hBC ht) s b⟩)
    (fun q hq => ⟨M.monotone s q.2 hq.2 i.2.property.1,
      (D.fiber (hBC hq.1)).cut_monotone s hq.2 i.2.property.1⟩)
    (fun q hq => (E₀.modelCut_eq_iff_cut_eq hK s hq.2 a b).trans
      (D.cut_eq_iff_cut_at_reference hBC hK ht₀ hStable hq.1 s hq.2 a b).symm)
  let e := appendRealLinearEquiv n
  let E := appendRealHomeomorphDefinable S n
  let P := B ×ˢ StackPrism.encodedClosed M i
  let Q := D.closedPrismFamily hBC i
  let p (q : Rn m × Rn (n + 1)) := (q.1, e.symm q.2)
  have hP : DefinableSetOf S.Definable P := S.definable_prod hB (StackPrism.encodedClosed_definable M i)
  have h2 := S.definable_restrict (B := P) (subset_univ _) hP (S.definableMap_prod_snd (Rn m) (Rn (n + 1)))
  have h1 := S.definable_restrict (B := P) (subset_univ _) hP (S.definableMap_prod_fst (Rn m) (Rn (n + 1)))
  have hp : S.DefinableMap P p := S.definableMap_prodMk h1 (S.definable_comp h2 E.definable_inverse (mapsTo_univ _ _))
  have hMaps : MapsTo p P (familyClosedBand B s.hull l u) := by
    rintro ⟨t, z⟩ ⟨ht, w, hw, rfl⟩
    change (t, e.symm (e w)) ∈ familyClosedBand B s.hull l u
    rw [e.symm_apply_apply]
    exact ⟨ht, hw⟩
  let f (q : Rn m × Rn (n + 1)) := e (g (p q))
  have hf : S.DefinableMap P f := S.definable_comp (S.definable_comp hp hg hMaps) E.definable_forward (mapsTo_univ _ _)
  have hBij (t : Rn m) (ht : t ∈ B) : BijOn (fun z => f (t, z)) (StackPrism.encodedClosed M i) (familySlice Q t) := by
    rw [D.slice_closedPrismFamily hBC ht]
    exact bijOn_appendRealConjugate (hgb t ht)
  have hOpen (t : Rn m) (ht : t ∈ B) :
      BijOn (fun z => f (t, z)) (StackPrism.encodedOpen M i) (familySlice (D.openPrismFamily hBC i) t) := by
    let A := (D.fiber (hBC ht)).actualHeights
    rw [D.slice_openPrismFamily hBC ht]
    refine bijOn_appendRealConjugate (f := fun z => g (t, z)) ?_
    have hb := hgb t ht
    have hMatch (w : Rn n × ℝ) (hw : w ∈ StackPrism.closedPart M i) :
        g (t, w) ∈ StackPrism.openPart A i ↔ w ∈ StackPrism.openPart M i := by
      have hw' : (t, w) ∈ familyClosedBand B s.hull l u := ⟨ht, hw⟩
      have hz := hb.mapsTo hw
      have hFirst : (g (t, w)).1 = w.1 := hProj (t, w) hw'
      have hEndpoint (v v' : ℝ) (hv : (w.1, v) ∈ StackPrism.closedPart M i)
          (hE : g (t, (w.1, v)) = (w.1, v')) : (g (t, w)).2 = v' ↔ w.2 = v := by
        constructor
        · intro he
          have hPair : g (t, w) = (w.1, v') := Prod.ext hFirst he
          have he' : g (t, w) = g (t, (w.1, v)) := hPair.trans hE.symm
          exact congrArg Prod.snd (hb.injOn hw hv he')
        · intro he
          have he' : w = (w.1, v) := Prod.ext rfl he
          exact congrArg Prod.snd ((congrArg (fun w => g (t, w)) he').trans hE)
      have hh := hEnd (t, w.1) ⟨ht, hw.1⟩
      have hLe := M.monotone s w.1 hw.1 i.2.property.1
      have hL := hEndpoint (l (t, w.1)) (D.cut s a (t, w.1)) ⟨hw.1, left_mem_Icc.mpr hLe⟩ hh.1
      have hU := hEndpoint (u (t, w.1)) (D.cut s b (t, w.1)) ⟨hw.1, right_mem_Icc.mpr hLe⟩ hh.2
      have hz' : (g (t, w)).2 ∈ Icc (D.cut s a (t, w.1)) (D.cut s b (t, w.1)) := by
        rw [← hFirst]
        exact hz.2
      have hSrc : w.2 ∈ Icc (l (t, w.1)) (u (t, w.1)) := hw.2
      simp only [StackPrism.openPart, mem_setOf_eq, hFirst]
      change (w.1 ∈ s.interior ∧ (g (t, w)).2 ∈ Icc (D.cut s a (t, w.1)) (D.cut s b (t, w.1)) ∧
        (a ≠ b → (g (t, w)).2 ∈ Ioo (D.cut s a (t, w.1)) (D.cut s b (t, w.1)))) ↔
        w.1 ∈ s.interior ∧ w.2 ∈ Icc (l (t, w.1)) (u (t, w.1)) ∧ (a ≠ b → w.2 ∈ Ioo (l (t, w.1)) (u (t, w.1)))
      simp only [hz', hSrc, true_and, mem_Ioo]
      refine and_congr_right fun _ => forall_congr' fun _ => and_congr ?_ ?_
      · rw [hz'.1.lt_iff_ne, hSrc.1.lt_iff_ne, ne_comm (a := D.cut s a (t, w.1)), ne_comm (a := l (t, w.1))]
        exact not_congr hL
      · rw [hz'.2.lt_iff_ne, hSrc.2.lt_iff_ne]
        exact not_congr hU
    refine ⟨fun w hw => (hMatch w (StackPrism.openPart_subset_closedPart M i hw)).mpr hw,
      hb.injOn.mono (StackPrism.openPart_subset_closedPart M i), ?_⟩
    intro z hz
    obtain ⟨w, hw, he⟩ := hb.surjOn (StackPrism.openPart_subset_closedPart A i hz)
    change g (t, w) = z at he
    have hMem : g (t, w) ∈ StackPrism.openPart A i := by rw [he]; exact hz
    exact ⟨w, (hMatch w hw).mp hMem, he⟩
  refine ⟨⟨f, hP, hf, fun q hq => (hBij q.1 hq.1).mapsTo hq.2⟩,
    fun t ht => continuousOn_appendRealConjugate (hgc t ht), hBij, hOpen, ?_⟩
  intro q hq
  change prefixLinearMap n (e (g (p q))) = prefixLinearMap n q.2
  rw [prefixLinearMap_appendReal, hProj _ (hMaps hq)]
  exact (prefixLinearMap_appendReal (e.symm q.2)).symm.trans
    (congrArg (prefixLinearMap n) (e.apply_symm_apply q.2))

set_option maxHeartbeats 400000 in
/-- The stabilized stacks give the fixed model and varying target cells for
uniform conic assembly. -/
noncomputable def conicCells [DefinableRealField S] (hB : S.Definable B) (hK : K.faces.Finite) {t₀ : Rn m} (ht₀ : t₀ ∈ B)
    (hStable : ∀ t (ht : t ∈ B) (s r : SimplexFace K) (h : r.val ⊆ s.val) (i : Fin (D.size s)),
      (D.fiber (hBC ht)).restrictionIndex h i = (D.fiber (hBC ht₀)).restrictionIndex h i) :
    FamilyConicCells S B (prefixLinearMap n) D.Prism := by
  let E₀ := D.fiber (hBC ht₀)
  let M := E₀.modelHeights hK
  have hFace (t : Rn m) (ht : t ∈ B) (i j : D.Prism) :
      (StackPrism.IsFaceOf (D := D.fiber (hBC ht)) i j) ↔ (StackPrism.IsFaceOf (D := E₀) i j) := by
    unfold StackPrism.IsFaceOf
    refine exists_congr fun h => ?_
    change ((D.fiber (hBC ht)).restrictionIndex h j.2.val.1 ≤ i.2.val.1 ∧
      i.2.val.2 ≤ (D.fiber (hBC ht)).restrictionIndex h j.2.val.2) ↔
      (D.fiber (hBC ht₀)).restrictionIndex h j.2.val.1 ≤ i.2.val.1 ∧
        i.2.val.2 ≤ (D.fiber (hBC ht₀)).restrictionIndex h j.2.val.2
    exact and_congr
      (Iff.of_eq (congrArg (fun v => v ≤ i.2.val.1) (hStable t ht j.1 i.1 h j.2.val.1)))
      (Iff.of_eq (congrArg (fun v => i.2.val.2 ≤ v) (hStable t ht j.1 i.1 h j.2.val.2)))
  have hCone (i : D.Prism) :
      StackPrism.encodedClosed M i = insert (appendRealLinearEquiv n (StackPrism.center (D := E₀) i))
        (coneOver (appendRealLinearEquiv n (StackPrism.center (D := E₀) i))
          (StackPrism.encodedClosed M i \ StackPrism.encodedOpen M i)) := by
    let e := appendRealLinearEquiv n
    change e '' StackPrism.closedPart M i = insert (e (StackPrism.center (D := E₀) i))
      (coneOver (e (StackPrism.center (D := E₀) i))
        (e '' StackPrism.closedPart M i \ e '' StackPrism.openPart M i))
    rw [← image_diff e.injective, ← appendRealLinearEquiv_image_coneOver, ← image_insert_eq]
    exact congrArg (fun A => e '' A) (StackPrism.modelPrism_radial (D := E₀) hK i).1
  have hRays (i : D.Prism) : HasUniqueRays (appendRealLinearEquiv n (StackPrism.center (D := E₀) i))
      (StackPrism.encodedClosed M i \ StackPrism.encodedOpen M i) := by
    let e := appendRealLinearEquiv n
    change HasUniqueRays (e (StackPrism.center (D := E₀) i)) (e '' StackPrism.closedPart M i \ e '' StackPrism.openPart M i)
    rw [← image_diff e.injective]
    exact (StackPrism.modelPrism_radial (D := E₀) hK i).2.appendRealLinearEquiv
  refine {
    model := fun i => StackPrism.encodedClosed M i
    modelOpen := fun i => StackPrism.encodedOpen M i
    target := D.closedPrismFamily hBC
    targetOpen := D.openPrismFamily hBC
    center := fun i => appendRealLinearEquiv n (StackPrism.center (D := E₀) i)
    face := StackPrism.IsFaceOf (D := E₀)
    rank := StackPrism.rank (D := E₀)
    face_trans := StackPrism.IsFaceOf.trans (D := E₀)
    rank_lt := StackPrism.rank_lt_of_proper_face (D := E₀)
    modelOpen_subset := StackPrism.encodedOpen_subset_encodedClosed M
    targetOpen_subset := fun i q hq => ⟨hq.choose,
      StackPrism.encodedOpen_subset_encodedClosed (D.fiber (hBC hq.choose)).actualHeights i hq.choose_spec⟩
    model_cover := fun i u hu => StackPrism.exists_encodedOpen_of_mem_encodedClosed M hK hu
    target_cover := ?_
    model_mem_iff_face := StackPrism.mem_encodedClosed_iff_isFaceOf M
    target_mem_iff_face := ?_
    model_compact := StackPrism.encodedClosed_compact M
    model_definable := StackPrism.encodedClosed_definable M
    modelOpen_definable := StackPrism.encodedOpen_definable M
    target_definable := D.definable_closedPrismFamily hBC hB
    target_base := fun _ _ h => h.choose
    center_mem_open := fun i => mem_image_of_mem _ (StackPrism.center_mem_modelOpen (D := E₀) hK i)
    model_cone := hCone
    model_rays := hRays
    chart := D.exists_closedPrismChart hBC hB hK ht₀ hStable }
  · intro i q hq
    obtain ⟨ht, hz⟩ := hq
    obtain ⟨j, hj, hj'⟩ := StackPrism.exists_encodedOpen_of_mem_encodedClosed _ hK hz
    exact ⟨j, ⟨ht, hj⟩, (hFace q.1 ht j i).mp hj'⟩
  · intro i j q hq
    obtain ⟨ht, hz⟩ := hq
    constructor
    · rintro ⟨_, hz'⟩
      exact (hFace q.1 ht j i).mp ((StackPrism.mem_encodedClosed_iff_isFaceOf _ hz).mp hz')
    · intro h
      exact ⟨ht, (StackPrism.mem_encodedClosed_iff_isFaceOf _ hz).mpr ((hFace q.1 ht j i).mpr h)⟩

end LeanOMIN.FamilySimplexSections
