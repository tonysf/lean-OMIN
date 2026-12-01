import LeanOMIN.Chapter5.FamilyMapCalculus
import LeanOMIN.Chapter5.FiberwiseContinuity
import LeanOMIN.Ominimal.LinearAlgebra

/-!
# Continuity of generic maps

Coste, Exercise 5.16. Continuity can be tested using the closure of points
whose outputs avoid a given neighborhood. Those closures transfer to the
field of germs by the generic fiber closure theorem.
-/

open Set Filter Function Topology
open scoped LeanOMIN.DefinableGerm Topology

namespace LeanOMIN.DefinableFamilyMap

open DefinableGerm

private theorem continuous_iff_notMem_closure_of_avoiding_output_box
    {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [TopologicalSpace 𝕜] [OrderTopology 𝕜] {n k : ℕ} {D : Set (Fin n → 𝕜)}
    (g : D → Fin k → 𝕜) : Continuous g ↔ ∀ x : D, ∀ r : 𝕜, 0 < r →
      x.val ∉ closure {y | ∃ hy : y ∈ D, ¬ ∀ i, |g ⟨y, hy⟩ i - g x i| < r} := by
  rw [continuous_iff_continuousAt]
  apply forall_congr'
  intro x
  rw [ContinuousAt, (nhds_basis_coordinate_boxes (g x)).tendsto_right_iff]
  apply forall_congr'
  intro r
  apply imp_congr_right
  intro _
  let U : Set D := {y | ∀ i, |g y i - g x i| < r}
  have he : (Subtype.val : D → Fin n → 𝕜) '' Uᶜ =
      {y | ∃ hy : y ∈ D, ¬ ∀ i, |g ⟨y, hy⟩ i - g x i| < r} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · rintro ⟨hy, hOut⟩
      exact ⟨⟨y, hy⟩, hOut, rfl⟩
  change U ∈ 𝓝 x ↔ _
  rw [← he]
  change U ∈ 𝓝 x ↔ x ∉ (Subtype.val : D → Fin n → 𝕜) ⁻¹' closure (Subtype.val '' Uᶜ)
  rw [← IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  rw [← mem_interior_iff_mem_nhds, ← compl_compl U, interior_compl]
  simp only [compl_compl, mem_compl_iff]

variable {S : OMinStructure} {m n k : ℕ} {X : Set (Rn m × Rn n)} {Y : Set (Rn m × Rn k)}

private abbrev RadiusParameter (m k : ℕ) := (Rn m × Rn k) × ℝ

private def farFiberFamily (f : DefinableFamilyMap S X Y) : Set (RadiusParameter m k × Rn n) :=
  {p | (p.1.1.1, p.2) ∈ X ∧ ¬ dist (f.toFun (p.1.1.1, p.2)) p.1.1.2 < p.1.2}

private theorem definable_farFiberFamily [DefinableRealField S] (f : DefinableFamilyMap S X Y) :
    DefinableSetOf S.Definable (farFiberFamily f) := by
  let P := RadiusParameter m k
  let Q := P × Rn n
  have hP := S.definableMap_prod_fst P (Rn n)
  have hu := S.definableMap_prod_snd P (Rn n)
  have hTV := S.definable_comp hP (S.definableMap_prod_fst (Rn m × Rn k) ℝ) (mapsTo_univ _ _)
  have ht := S.definable_comp hTV (S.definableMap_prod_fst (Rn m) (Rn k)) (mapsTo_univ _ _)
  have hv := S.definable_comp hTV (S.definableMap_prod_snd (Rn m) (Rn k)) (mapsTo_univ _ _)
  have hr := S.definable_comp hP (S.definableMap_prod_snd (Rn m × Rn k) ℝ) (mapsTo_univ _ _)
  let g (p : Q) : Rn m × Rn n := (p.1.1.1, p.2)
  have hg : S.DefinableMap univ g := S.definableMap_prodMk ht hu
  let D := {p : Q | g p ∈ X}
  have hD : DefinableSetOf S.Definable D := by
    simpa only [D, mem_univ, true_and] using S.definable_preimageOn hg f.definable_domain
  have hG := S.definable_comp (S.definable_restrict (subset_univ D) hD hg) f.definable_toFun
    (show MapsTo g D X from fun _ hp => hp)
  have hDist := OMinStructure.definableMap_dist hG (S.definable_restrict (subset_univ D) hD hv)
  have hClose := S.definable_lt_of_definableMaps hDist (S.definable_restrict (subset_univ D) hD hr)
  have he : farFiberFamily f =
      D ∩ {p : Q | p ∈ D ∧ dist (f.toFun (g p)) p.1.1.2 < p.1.2}ᶜ := by
    ext p
    exact and_congr_right fun hp => by
      have hpD : p ∈ D := hp
      change (¬ dist (f.toFun (g p)) p.1.1.2 < p.1.2) ↔
        ¬ (p ∈ D ∧ dist (f.toFun (g p)) p.1.1.2 < p.1.2)
      rw [and_iff_right hpD]
  rw [he]
  exact S.definable_inter hD (S.definable_compl hClose)

private def fixedFarFamily (f : DefinableFamilyMap S X Y) (v : Rn m → Rn k) (r : Rn m → ℝ) :
    Set (Rn m × Rn n) :=
  {p | (((p.1, v p.1), r p.1), p.2) ∈ farFiberFamily f}

private theorem definable_fixedFarFamily [DefinableRealField S] (f : DefinableFamilyMap S X Y)
    {v : Rn m → Rn k} {r : Rn m → ℝ} (hv : S.DefinableMap univ v) (hr : S.DefinableMap univ r) :
    DefinableSetOf S.Definable (fixedFarFamily f v r) := by
  have ht := S.definableMap_prod_fst (Rn m) (Rn n)
  have hu := S.definableMap_prod_snd (Rn m) (Rn n)
  have hV := S.definable_comp ht hv (mapsTo_univ _ _)
  have hR := S.definable_comp ht hr (mapsTo_univ _ _)
  simpa only [fixedFarFamily, mem_univ, true_and] using S.definable_preimageOn
    (S.definableMap_prodMk (S.definableMap_prodMk (S.definableMap_prodMk ht hV) hR) hu)
    (definable_farFiberFamily f)

private def discontinuityWitness (f : DefinableFamilyMap S X Y) : Set (Rn m × (Rn n × ℝ)) :=
  {p | 0 < p.2.2 ∧ (p.1, p.2.1) ∈ X ∧
    (((p.1, f.toFun (p.1, p.2.1)), p.2.2), p.2.1) ∈ fiberClosureFamily (farFiberFamily f)}

private theorem definable_discontinuityWitness [DefinableRealField S] (f : DefinableFamilyMap S X Y) :
    DefinableSetOf S.Definable (discontinuityWitness f) := by
  let P := Rn m × (Rn n × ℝ)
  have ht := S.definableMap_prod_fst (Rn m) (Rn n × ℝ)
  have hUR := S.definableMap_prod_snd (Rn m) (Rn n × ℝ)
  have hu := S.definable_comp hUR (S.definableMap_prod_fst (Rn n) ℝ) (mapsTo_univ _ _)
  have hr := S.definable_comp hUR (S.definableMap_prod_snd (Rn n) ℝ) (mapsTo_univ _ _)
  let g (p : P) := (p.1, p.2.1)
  let D := {p : P | g p ∈ X}
  have hg : S.DefinableMap univ g := S.definableMap_prodMk ht hu
  have hD : DefinableSetOf S.Definable D := by
    simpa only [D, mem_univ, true_and] using S.definable_preimageOn hg f.definable_domain
  have hT := S.definable_restrict (subset_univ D) hD ht
  have hU := S.definable_restrict (subset_univ D) hD hu
  have hR := S.definable_restrict (subset_univ D) hD hr
  have hFun := S.definable_comp (S.definable_restrict (subset_univ D) hD hg) f.definable_toFun
    (show MapsTo g D X from fun _ hp => hp)
  have hPos : DefinableSetOf S.Definable {p : P | 0 < p.2.2} := by
    simpa only [mem_univ, true_and] using S.definable_preimageOn hr (S.definableIoi 0)
  have hClosure := S.definable_preimageOn
    (S.definableMap_prodMk (S.definableMap_prodMk (S.definableMap_prodMk hT hFun) hR) hU)
    (definable_fiberClosureFamily (definable_farFiberFamily f))
  exact S.definable_inter hPos hClosure

private theorem exists_discontinuityWitness_iff (f : DefinableFamilyMap S X Y) (t : Rn m) :
    (∃ w, (t, w) ∈ discontinuityWitness f) ↔
      ¬ ContinuousOn (fun u => f.toFun (t, u)) {u | (t, u) ∈ X} := by
  rw [continuousOn_iff_continuous_restrict, continuous_iff_notMem_closure_of_avoiding_output_box]
  push Not
  have hEq (u : Rn n) {r : ℝ} (hr : 0 < r) :
      {y | (t, y) ∈ X ∧ ∃ i, r ≤ |f.toFun (t, y) i - f.toFun (t, u) i|} =
      {y | ((((t, f.toFun (t, u)), r), y)) ∈ farFiberFamily f} := by
    ext y
    have hBox : dist (f.toFun (t, y)) (f.toFun (t, u)) < r ↔
        ∀ i, |f.toFun (t, y) i - f.toFun (t, u) i| < r := by
      simpa only [Real.dist_eq] using (dist_pi_lt_iff
        (f := f.toFun (t, y)) (g := f.toFun (t, u)) hr)
    change ((t, y) ∈ X ∧ ∃ i, r ≤ |f.toFun (t, y) i - f.toFun (t, u) i|) ↔
      ((t, y) ∈ X ∧ ¬ dist (f.toFun (t, y)) (f.toFun (t, u)) < r)
    simp only [hBox, not_forall, not_lt]
  constructor
  · rintro ⟨⟨u, r⟩, hr, hu, hBad⟩
    refine ⟨⟨u, hu⟩, r, hr, ?_⟩
    change u ∈ closure {y | ∃ _ : (t, y) ∈ X, ∃ i, r ≤ |f.toFun (t, y) i - f.toFun (t, u) i|}
    simp only [exists_prop]
    rw [hEq u hr]
    exact hBad
  · rintro ⟨⟨u, hu⟩, r, hr, hBad⟩
    refine ⟨(u, r), hr, hu, ?_⟩
    change u ∈ closure {y | ∃ _ : (t, y) ∈ X,
      ∃ i, r ≤ |f.toFun (t, y) i - f.toFun (t, u) i|} at hBad
    simp only [exists_prop, hEq u hr] at hBad
    exact hBad

variable {l : Filter (Rn m)}

/-- Representatives of a generic input and its mapped output satisfy the
real family graph eventually. -/
theorem genericMap_reps_eventually (f : DefinableFamilyMap S X Y)
    (x : genericFiber S l X) {u : Rn m → Rn n} {v : Rn m → Rn k}
    {hu : S.DefinableMap univ u} {hv : S.DefinableMap univ v}
    (hU : vectorOfFun u hu = x.val) (hV : vectorOfFun v hv = (f.genericMap l x).val) :
    ∀ᶠ t in l, (t, u t) ∈ X ∧ v t = f.toFun (t, u t) := by
  have h := f.genericMap_mem_graph x
  rw [← hU, ← hV, append_vectorOfFun_mem_genericFiber_iff hu hv] at h
  exact h.mono fun _ ht => f.mem_graph_append_iff.mp ht

private def genericFarSet (f : DefinableFamilyMap S X Y) (v : Fin k → DefinableGerm S l)
    [DecidesDefinable S l] (r : DefinableGerm S l) : Set (Fin n → DefinableGerm S l) :=
  {y | ∃ hy : y ∈ genericFiber S l X, ¬ ∀ i, |(f.genericMap l ⟨y, hy⟩).val i - v i| < r}

private theorem genericFiber_fixedFarFamily [DefinableRealField S] [DecidesDefinable S l]
    (f : DefinableFamilyMap S X Y) {v : Rn m → Rn k} {r : Rn m → ℝ}
    (hv : S.DefinableMap univ v) (hr : S.DefinableMap univ r) (hPos : 0 < ofFun (l := l) r hr) :
    genericFiber S l (fixedFarFamily f v r) = genericFarSet f (vectorOfFun v hv) (ofFun r hr) := by
  ext z
  obtain ⟨u, hu, rfl⟩ := exists_vectorRep z
  rw [vectorOfFun_mem_genericFiber_iff]
  change (∀ᶠ t in l, (t, u t) ∈ X ∧ ¬ dist (f.toFun (t, u t)) (v t) < r t) ↔ _
  by_cases hX : vectorOfFun (l := l) u hu ∈ genericFiber S l X
  · let x : genericFiber S l X := ⟨vectorOfFun u hu, hX⟩
    obtain ⟨w, hw, hW⟩ := exists_vectorRep (f.genericMap l x).val
    have hRep := f.genericMap_reps_eventually x (hu := hu) rfl hW
    have hLeft : (∀ᶠ t in l, (t, u t) ∈ X ∧ ¬ dist (f.toFun (t, u t)) (v t) < r t) ↔
        ∀ᶠ t in l, ¬ dist (w t) (v t) < r t := by
      apply eventually_congr
      filter_upwards [hRep] with t ht
      rw [ht.2, and_iff_right ht.1]
    have hRight : vectorOfFun (l := l) u hu ∈ genericFarSet f (vectorOfFun v hv) (ofFun r hr) ↔
        ¬ ∀ i : Fin k, |vectorOfFun (l := l) w hw i - vectorOfFun (l := l) v hv i| < ofFun r hr := by
      constructor
      · rintro ⟨h, hBad⟩
        exact hW.symm ▸ hBad
      · intro h
        exact ⟨hX, hW ▸ h⟩
    rw [hLeft, hRight, vectorOfFun_box_iff_eventually hv hw hr hPos]
    have hDist : S.DefinableMap (univ : Set (Rn m)) (fun t => dist (w t) (v t)) :=
      OMinStructure.definableMap_dist hw hv
    have hDef : S.Definable {t : Rn m | dist (w t) (v t) < r t} := by
      simpa only [mem_univ, true_and] using S.definable_lt_of_definableMaps hDist hr
    exact DecidesDefinable.compl_mem_iff hDef
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (hX ((vectorOfFun_mem_genericFiber_iff hu).mpr (h.mono fun _ ht => ht.1))).elim
    · exact (hX h.1).elim

private theorem mem_closure_genericFarSet_iff [DefinableRealField S] [DecidesDefinable S l]
    (f : DefinableFamilyMap S X Y) (x : genericFiber S l X)
    {u : Rn m → Rn n} {v : Rn m → Rn k} {r : Rn m → ℝ}
    {hu : S.DefinableMap univ u} {hv : S.DefinableMap univ v} {hr : S.DefinableMap univ r}
    (hU : vectorOfFun u hu = x.val) (hV : vectorOfFun v hv = (f.genericMap l x).val)
    (hPos : 0 < ofFun (l := l) r hr) :
    x.val ∈ closure (genericFarSet f (f.genericMap l x).val (ofFun r hr)) ↔
      ∀ᶠ t in l, u t ∈ closure {y | ((((t, v t), r t), y)) ∈ farFiberFamily f} := by
  rw [← hU, ← hV, ← genericFiber_fixedFarFamily f hv hr hPos]
  exact vectorOfFun_mem_closure_genericFiber_iff (definable_fixedFarFamily f hv hr) hu

/-- Coste, Exercise 5.16. The generic map is continuous exactly when the
real fiber maps are continuous on a large set of parameters. -/
theorem genericMap_continuous_iff_eventually [DefinableRealField S] [DecidesDefinable S l]
    (f : DefinableFamilyMap S X Y) :
    Continuous (f.genericMap l) ↔
      ∀ᶠ t in l, ContinuousOn (fun u => f.toFun (t, u)) {u | (t, u) ∈ X} := by
  classical
  letI : l.NeBot := DecidesDefinable.neBot (S := S)
  rw [IsEmbedding.subtypeVal.continuous_iff, continuous_iff_notMem_closure_of_avoiding_output_box]
  change (∀ x : genericFiber S l X, ∀ r : DefinableGerm S l, 0 < r →
      x.val ∉ closure (genericFarSet f (f.genericMap l x).val r)) ↔ _
  constructor
  · intro h
    let Bad : Set (Rn m) := {t | ∃ w, (t, w) ∈ discontinuityWitness f}
    have hDef : S.Definable Bad := S.definable_existsLast
      (P := fun t w => (t, w) ∈ discontinuityWitness f) (definable_discontinuityWitness f)
    rcases DecidesDefinable.mem_or_compl_mem (l := l) hDef with hBad | hGood
    · obtain ⟨w, hw, hW⟩ := S.exists_definable_witness_eventually (definable_discontinuityWitness f) hBad
      let u (t : Rn m) := (w t).1
      let r (t : Rn m) := (w t).2
      have hu : S.DefinableMap univ u := S.definable_comp hw
        (S.definableMap_prod_fst (Rn n) ℝ) (mapsTo_univ _ _)
      have hr : S.DefinableMap univ r := S.definable_comp hw
        (S.definableMap_prod_snd (Rn n) ℝ) (mapsTo_univ _ _)
      have hX : vectorOfFun (l := l) u hu ∈ genericFiber S l X :=
        (vectorOfFun_mem_genericFiber_iff hu).mpr (hW.mono fun _ ht => ht.2.1)
      let x : genericFiber S l X := ⟨vectorOfFun u hu, hX⟩
      have hPos : 0 < ofFun (l := l) r hr := (ofFun_pos_iff hr).mpr (hW.mono fun _ ht => ht.1)
      obtain ⟨v, hv, hV⟩ := exists_vectorRep (f.genericMap l x).val
      have hRep := f.genericMap_reps_eventually x (hu := hu) rfl hV
      have hClosure : ∀ᶠ t in l, u t ∈ closure {y | ((((t, v t), r t), y)) ∈ farFiberFamily f} := by
        filter_upwards [hW, hRep] with t ht hRepT
        rw [hRepT.2]
        exact ht.2.2
      exact (h x (ofFun r hr) hPos ((mem_closure_genericFarSet_iff f x (hu := hu) rfl hV hPos).mpr hClosure)).elim
    · exact (show ∀ᶠ t in l, t ∉ Bad from hGood).mono fun t ht =>
        not_not.mp (fun h => ht ((exists_discontinuityWitness_iff f t).mpr h))
  · intro h x ρ hρ hClose
    obtain ⟨u, hu, hU⟩ := exists_vectorRep x.val
    obtain ⟨v, hv, hV⟩ := exists_vectorRep (f.genericMap l x).val
    obtain ⟨r, hr, rfl⟩ := exists_rep ρ
    have hRep := f.genericMap_reps_eventually x hU hV
    have hCloseReal := (mem_closure_genericFarSet_iff f x hU hV hρ).mp hClose
    have hImpossible : ∀ᶠ _ in l, False := by
      filter_upwards [h, hRep, (ofFun_pos_iff hr).mp hρ, hCloseReal] with t hCont ht hPos hClosure
      apply (exists_discontinuityWitness_iff f t).mp _ hCont
      refine ⟨(u t, r t), hPos, ht.1, ?_⟩
      change u t ∈ closure {y | ((((t, f.toFun (t, u t)), r t), y)) ∈ farFiberFamily f}
      rwa [← ht.2]
    exact hImpossible.exists.choose_spec

/-- Restriction of the parameter-preserving map to both families over `C`. -/
def restrictedMap (f : DefinableFamilyMap S X Y) (C : Set (Rn m)) :
    restrictFamily X C → restrictFamily Y C := fun x =>
  ⟨(x.val.1, f.toFun x.val), x.property.1, f.mapsInto x.val x.property.2⟩

theorem continuous_restrictedMap_iff (f : DefinableFamilyMap S X Y) (C : Set (Rn m)) :
    Continuous (f.restrictedMap C) ↔ ContinuousOn f.toFun (restrictFamily X C) := by
  rw [IsEmbedding.subtypeVal.continuous_iff, continuousOn_iff_continuous_restrict]
  change Continuous (fun x : restrictFamily X C => (x.val.1, f.toFun x.val)) ↔
    Continuous (fun x : restrictFamily X C => f.toFun x.val)
  exact ⟨fun h => h.snd, fun h => (continuous_fst.comp continuous_subtype_val).prodMk h⟩

private theorem eventually_continuous_iff_exists_large_continuousOn [DefinableRealField S]
    (p : DefinableType S m) (f : DefinableFamilyMap S X Y) :
    (∀ᶠ t in p.toFilter, ContinuousOn (fun u => f.toFun (t, u)) {u | (t, u) ∈ X}) ↔
      ∃ C, p.large C ∧ ContinuousOn f.toFun (restrictFamily X C) := by
  let e := Fin.appendHomeomorph (X := ℝ) m n
  let A := encodeSet (Rn m × Rn n) X
  let F : Rn (m + n) → Rn k := f.toFun ∘ e.symm
  have hA : S.Definable A := f.definable_domain
  have he : S.DefinableMap (univ : Set (Rn (m + n))) (fun z => e.symm z) := by
    have hFst : S.DefinableMap (univ : Set (Rn (m + n))) (fun z => (e.symm z).1) :=
      S.definableMap_coordinateEmbedding (Fin.castAddEmb n) S.definable_univ
    have hSnd : S.DefinableMap (univ : Set (Rn (m + n))) (fun z => (e.symm z).2) :=
      S.definableMap_coordinateEmbedding (Fin.natAddEmb m) S.definable_univ
    exact S.definableMap_prodMk hFst hSnd
  have hF : S.DefinableMap A F := S.definable_comp
    (S.definable_restrict (B := A) (subset_univ A) hA he) f.definable_toFun (fun _ hz => hz)
  have hSlice (t : Rn m) : coordinateFiber t A = {u | (t, u) ∈ X} := by
    ext u
    change (t, u) ∈ coordinateFamily A ↔ (t, u) ∈ X
    rw [coordinateFamily_encodeSet]
  have hValue (t : Rn m) (u : Rn n) : F (Fin.append t u) = f.toFun (t, u) := by
    change f.toFun (e.symm (e (t, u))) = _
    rw [e.symm_apply_apply]
  have hReal : (∀ᶠ t in p.toFilter, ContinuousOn (fun u => f.toFun (t, u)) {u | (t, u) ∈ X}) ↔
      ∀ᶠ t in p.toFilter, ContinuousOn (fun u => F (Fin.append t u)) (coordinateFiber t A) := by
    apply eventually_congr
    exact Eventually.of_forall fun t => by simp only [hSlice, hValue]
  refine hReal.trans ((p.eventually_continuous_coordinateFiber_iff_exists_large_continuousOn_restrictBase
    hA hF).trans (exists_congr fun C => and_congr_right fun _ => ?_))
  have hRestrict : e ⁻¹' restrictBase A C = restrictFamily X C := by
    ext p
    obtain ⟨t, u⟩ := p
    change Fin.append t u ∈ restrictBase A C ↔ t ∈ C ∧ (t, u) ∈ X
    rw [fin_append_mem_restrictBase, and_comm]
    exact and_congr_right fun _ => by
      change (t, u) ∈ coordinateFamily A ↔ (t, u) ∈ X
      rw [coordinateFamily_encodeSet]
  constructor
  · intro h
    have hComp := h.comp e.continuous.continuousOn (mapsTo_preimage _ _)
    rw [hRestrict] at hComp
    exact hComp.congr fun x _ => by
      change f.toFun x = f.toFun (e.symm (e x))
      rw [e.symm_apply_apply]
  · intro h
    exact h.comp e.symm.continuous.continuousOn (fun z hz => by
      rw [← hRestrict]
      change e (e.symm z) ∈ restrictBase A C
      rwa [e.apply_symm_apply])

/-- Coste, Theorem 5.19. Continuity of the generic map is equivalent to
continuity of the family restricted to a large part of the base. -/
theorem genericMap_continuous_iff_exists_large_restrictedMap [DefinableRealField S]
    (p : DefinableType S m) (f : DefinableFamilyMap S X Y) :
    Continuous (f.genericMap p.toFilter) ↔ ∃ C, p.large C ∧ Continuous (f.restrictedMap C) :=
  (f.genericMap_continuous_iff_eventually).trans
    ((eventually_continuous_iff_exists_large_continuousOn p f).trans
      (exists_congr fun C => and_congr_right fun _ => (f.continuous_restrictedMap_iff C).symm))

end LeanOMIN.DefinableFamilyMap
