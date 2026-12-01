import LeanOMIN.Chapter4.Triangulation
import LeanOMIN.Chapter4.TriangulationGluing
import LeanOMIN.Ominimal.ProductMaps
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Order.Interval.Set.OrderIso

open Set Function Geometry

namespace LeanOMIN

private def scalarLineHomeomorph : ℝ ≃ₜ Rn 1 :=
  (Homeomorph.funUnique (Fin 1) ℝ).symm

private theorem convexHull_pair_onLine {a b : ℝ} (hab : a ≤ b) :
    convexHull ℝ ({scalarToRn1 a, scalarToRn1 b} : Set (Rn 1)) =
      scalarLineHomeomorph '' Icc a b := by
  let e := (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.toLinearMap
  have he : e '' ({a, b} : Set ℝ) = {scalarToRn1 a, scalarToRn1 b} := by
    exact (image_pair _ _ _)
  rw [← he, ← e.image_convexHull, convexHull_pair, segment_eq_Icc hab]
  rfl

private theorem intrinsicInterior_eq_interior_of_fullSpan {s : Set (Rn 1)}
    (hSpan : affineSpan ℝ s = ⊤) : intrinsicInterior ℝ s = interior s := by
  rw [intrinsicInterior, hSpan]
  let e := Homeomorph.Set.univ (Rn 1)
  change e '' interior (e ⁻¹' s) = interior s
  rw [← e.preimage_interior, e.image_preimage]

private theorem intrinsicInterior_pair_onLine {a b : ℝ} (hab : a < b) :
    intrinsicInterior ℝ (convexHull ℝ ({scalarToRn1 a, scalarToRn1 b} : Set (Rn 1))) =
      scalarLineHomeomorph '' Ioo a b := by
  let s := convexHull ℝ ({scalarToRn1 a, scalarToRn1 b} : Set (Rn 1))
  have hs : s = scalarLineHomeomorph '' Icc a b := convexHull_pair_onLine hab.le
  have hInt : interior s = scalarLineHomeomorph '' Ioo a b := by
    rw [hs, ← scalarLineHomeomorph.image_interior, interior_Icc]
  have hNe : (interior s).Nonempty :=
    hInt.symm ▸ (nonempty_Ioo.mpr hab).image scalarLineHomeomorph
  have hSpan : affineSpan ℝ s = ⊤ :=
    (convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top.mp hNe
  exact (intrinsicInterior_eq_interior_of_fullSpan hSpan).trans hInt

private abbrev LineFaceIndex (k : ℕ) := Fin (k + 2) ⊕ Fin (k + 1)

private def lineFaceLabels {k : ℕ} : LineFaceIndex k → Finset (Fin (k + 2))
  | .inl i => {i}
  | .inr j => {j.castSucc, j.succ}

private noncomputable def lineFace {k : ℕ} (p : Fin (k + 2) → ℝ)
    (i : LineFaceIndex k) : Finset (Rn 1) :=
  have := Classical.decEq (Rn 1)
  (lineFaceLabels i).image (scalarToRn1 ∘ p)

private def lineClosed {k : ℕ} (p : Fin (k + 2) → ℝ) : LineFaceIndex k → Set ℝ
  | .inl i => {p i}
  | .inr j => Icc (p j.castSucc) (p j.succ)

private def lineOpen {k : ℕ} (p : Fin (k + 2) → ℝ) : LineFaceIndex k → Set ℝ
  | .inl i => {p i}
  | .inr j => Ioo (p j.castSucc) (p j.succ)

private theorem lineOpen_subset_closed {k : ℕ} (p : Fin (k + 2) → ℝ) (i : LineFaceIndex k) :
    lineOpen p i ⊆ lineClosed p i := by
  cases i with
  | inl i => exact Subset.refl _
  | inr j => exact Ioo_subset_Icc_self

private theorem closure_lineOpen {k : ℕ} {p : Fin (k + 2) → ℝ} (hp : StrictMono p)
    (i : LineFaceIndex k) : closure (lineOpen p i) = lineClosed p i := by
  cases i with
  | inl i => exact isClosed_singleton.closure_eq
  | inr j => exact closure_Ioo (hp j.castSucc_lt_succ).ne

private theorem lineHull_eq {k : ℕ} {p : Fin (k + 2) → ℝ} (hp : StrictMono p)
    (i : LineFaceIndex k) : convexHull ℝ (lineFace p i : Set (Rn 1)) =
      scalarLineHomeomorph '' lineClosed p i := by
  classical
  cases i with
  | inl i =>
    have he : scalarLineHomeomorph (p i) = scalarToRn1 (p i) := rfl
    simp [lineFace, lineFaceLabels, lineClosed, he]
  | inr j =>
    simp only [lineFace, lineFaceLabels, Finset.image_insert, Finset.image_singleton,
      Function.comp_apply, Finset.coe_insert, Finset.coe_singleton, lineClosed]
    exact convexHull_pair_onLine (hp j.castSucc_lt_succ).le

private theorem lineInterior_eq {k : ℕ} {p : Fin (k + 2) → ℝ} (hp : StrictMono p)
    (i : LineFaceIndex k) : intrinsicInterior ℝ (convexHull ℝ (lineFace p i : Set (Rn 1))) =
      scalarLineHomeomorph '' lineOpen p i := by
  classical
  cases i with
  | inl i =>
    have he : scalarLineHomeomorph (p i) = scalarToRn1 (p i) := rfl
    simp [lineFace, lineFaceLabels, lineOpen, intrinsicInterior_singleton, he]
  | inr j =>
    simp only [lineFace, lineFaceLabels, Finset.image_insert, Finset.image_singleton,
      Function.comp_apply, Finset.coe_insert, Finset.coe_singleton, lineOpen]
    exact intrinsicInterior_pair_onLine (hp j.castSucc_lt_succ)

private theorem linePoint_mem_label {k : ℕ} {p : Fin (k + 2) → ℝ} (hp : StrictMono p)
    {i : Fin (k + 2)} {j : LineFaceIndex k} (h : p i ∈ lineClosed p j) : i ∈ lineFaceLabels j := by
  cases j with
  | inl j =>
    exact Finset.mem_singleton.mpr (hp.injective h)
  | inr j =>
    change p j.castSucc ≤ p i ∧ p i ≤ p j.succ at h
    have hl := hp.le_iff_le.mp h.1
    have hu := hp.le_iff_le.mp h.2
    have he : i = j.castSucc ∨ i = j.succ := by
      change j.val ≤ i.val at hl
      change i.val ≤ j.val + 1 at hu
      rcases (show i.val = j.val ∨ i.val = j.val + 1 by omega) with hv | hv
      · exact Or.inl (Fin.ext hv)
      · exact Or.inr (Fin.ext hv)
    simpa only [lineFaceLabels, Finset.mem_insert, Finset.mem_singleton] using he

private theorem lineClosed_inter_point {k : ℕ} {p : Fin (k + 2) → ℝ} (hp : StrictMono p)
    {i j : LineFaceIndex k} (hne : i ≠ j) {r : ℝ}
    (hi : r ∈ lineClosed p i) (hj : r ∈ lineClosed p j) :
    ∃ a : Fin (k + 2), a ∈ lineFaceLabels i ∧ a ∈ lineFaceLabels j ∧ r = p a := by
  rcases i with i | i
  · have he : r = p i := hi
    exact ⟨i, Finset.mem_singleton_self _, linePoint_mem_label hp (he ▸ hj), he⟩
  rcases j with j | j
  · have he : r = p j := hj
    exact ⟨j, linePoint_mem_label hp (he ▸ hi), Finset.mem_singleton_self _, he⟩
  have hne' : i ≠ j := by
    intro he
    exact hne (he ▸ rfl)
  have hOrder {a b : Fin (k + 1)} (hab : a < b)
      (ha : r ∈ lineClosed p (.inr a)) (hb : r ∈ lineClosed p (.inr b)) :
      r = p a.succ := by
    have h' : a.succ ≤ b.castSucc := by
      change a.val + 1 ≤ b.val
      exact Nat.succ_le_of_lt hab
    exact le_antisymm ha.2 ((hp.monotone h').trans hb.1)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have hEq := hOrder hlt hi hj
    exact ⟨i.succ, linePoint_mem_label hp (hEq ▸ hi), linePoint_mem_label hp (hEq ▸ hj), hEq⟩
  · have hEq := hOrder hgt hj hi
    exact ⟨j.succ, linePoint_mem_label hp (hEq ▸ hi), linePoint_mem_label hp (hEq ▸ hj), hEq⟩

private theorem lineHull_inter_eq {k : ℕ} {p : Fin (k + 2) → ℝ} (hp : StrictMono p)
    (i j : LineFaceIndex k) :
    convexHull ℝ (lineFace p i : Set (Rn 1)) ∩ convexHull ℝ (lineFace p j : Set (Rn 1)) =
      convexHull ℝ ((lineFace p i : Set (Rn 1)) ∩ lineFace p j) := by
  classical
  letI : DecidableEq (Rn 1) := Classical.decEq _
  apply subset_antisymm ?_ (subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right))
  intro x hx
  by_cases h : i = j
  · rw [← h, inter_self]
    exact hx.1
  obtain ⟨r, hir, rfl⟩ := (show x ∈ scalarLineHomeomorph '' lineClosed p i from lineHull_eq hp i ▸ hx.1)
  have hjr : r ∈ lineClosed p j := by
    have hj : scalarLineHomeomorph r ∈ scalarLineHomeomorph '' lineClosed p j :=
      lineHull_eq hp j ▸ hx.2
    obtain ⟨t, ht, htr⟩ := hj
    exact scalarLineHomeomorph.injective htr ▸ ht
  obtain ⟨a, ha, haj, rfl⟩ := lineClosed_inter_point hp h hir hjr
  apply subset_convexHull ℝ _
  exact ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ haj⟩

private theorem lineFace_nonempty {k : ℕ} (p : Fin (k + 2) → ℝ) (i : LineFaceIndex k) :
    (lineFace p i).Nonempty := by
  classical
  cases i <;> simp [lineFace, lineFaceLabels]

private theorem lineFace_card_le {k : ℕ} (p : Fin (k + 2) → ℝ) (i : LineFaceIndex k) :
    (lineFace p i).card ≤ 2 := by
  classical
  letI : DecidableEq (Rn 1) := Classical.decEq _
  cases i with
  | inl i => simp [lineFace, lineFaceLabels]
  | inr j =>
    exact Finset.card_image_le.trans (Finset.card_insert_le _ _ |>.trans (by simp))

private theorem lineFace_independent {k : ℕ} {p : Fin (k + 2) → ℝ} (hp : StrictMono p)
    (i : LineFaceIndex k) :
    AffineIndependent ℝ ((↑) : lineFace p i → Rn 1) := by
  classical
  cases i with
  | inl i =>
    have he : lineFace p (.inl i) = {scalarToRn1 (p i)} := by simp [lineFace, lineFaceLabels]
    rw [he]
    exact affineIndependent_of_subsingleton ℝ _
  | inr j =>
    let e : Fin 2 → Rn 1 := ![scalarToRn1 (p j.castSucc), scalarToRn1 (p j.succ)]
    have he : (lineFace p (.inr j) : Set (Rn 1)) = range e := by
      simp only [lineFace, lineFaceLabels, Finset.image_insert, Finset.image_singleton,
        Function.comp_apply, Finset.coe_insert, Finset.coe_singleton, e]
      simp only [Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union]
    have hNe := realEquivRn1.injective.ne (hp j.castSucc_lt_succ).ne
    have hAI : AffineIndependent ℝ e := affineIndependent_of_ne ℝ hNe
    change AffineIndependent ℝ ((↑) : ↥((lineFace p (.inr j) : Set (Rn 1))) → Rn 1)
    rw [he]
    exact hAI.range

private noncomputable def lineComplex {k : ℕ} (p : Fin (k + 2) → ℝ) (hp : StrictMono p)
    (indices : Set (LineFaceIndex k))
    (hSubfaces : ∀ i ∈ indices, ∀ j ∈ lineFaceLabels i, Sum.inl j ∈ indices) :
    SimplicialComplex ℝ (Rn 1) := by
  classical
  letI : DecidableEq (Rn 1) := Classical.decEq _
  refine ⟨⟨lineFace p '' indices, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    refine ⟨lineFace_nonempty p i, fun t ht hne => ?_⟩
    by_cases h : t = lineFace p i
    · exact ⟨i, hi, h.symm⟩
    have hc : t.card < (lineFace p i).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ht, h⟩)
    have hOne : t.card = 1 := by
      have hPos := Finset.card_pos.mpr hne
      have hTwo := lineFace_card_le p i
      omega
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hOne
    have hx : x ∈ lineFace p i := ht (Finset.mem_singleton_self _)
    obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hx
    refine ⟨Sum.inl j, hSubfaces i hi j hj, ?_⟩
    simpa only [lineFace, lineFaceLabels, Finset.image_singleton] using congrArg (fun z : Rn 1 => ({z} : Finset (Rn 1))) hjx
  · rintro _ ⟨i, _, rfl⟩
    exact lineFace_independent hp i
  · rintro _ _ ⟨i, _, rfl⟩ ⟨j, _, rfl⟩
    exact (lineHull_inter_eq hp i j).le

private theorem lineComplex_space_eq {k : ℕ} (p : Fin (k + 2) → ℝ) (hp : StrictMono p)
    (indices : Set (LineFaceIndex k))
    (hSubfaces : ∀ i ∈ indices, ∀ j ∈ lineFaceLabels i, Sum.inl j ∈ indices) :
    (lineComplex p hp indices hSubfaces).space =
      ⋃ i ∈ indices, convexHull ℝ (lineFace p i : Set (Rn 1)) := by
  ext z
  rw [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, ⟨i, hi, rfl⟩, hz⟩
    exact mem_iUnion₂.mpr ⟨i, hi, hz⟩
  · intro hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
    exact ⟨lineFace p i, ⟨i, hi, rfl⟩, hzi⟩

private noncomputable def lineAffine (a c : ℝ) : Rn 1 →ᵃ[ℝ] Rn 1 where
  toFun x := scalarToRn1 (a * rn1ToScalar x + c)
  linear := a • LinearMap.id
  map_vadd' := by
    intro x v
    funext j
    rw [Fin.eq_zero j]
    change a * (v 0 + x 0) + c = a * v 0 + (a * x 0 + c)
    ring

private theorem lineAffine_continuous (a c : ℝ) : Continuous (lineAffine a c) :=
  scalarLineHomeomorph.continuous.comp
    ((continuous_const.mul (continuous_apply (0 : Fin 1))).add continuous_const)

private theorem OMinStructure.definableMap_lineAffine (S : OMinStructure) (a c : ℝ) :
    S.DefinableMap univ (lineAffine a c) :=
  S.definableMap_scalarToRn1_iff.mpr (S.definableRealAffine a c)

private theorem lineAffine_injective {a c : ℝ} (ha : a ≠ 0) : Injective (lineAffine a c) := by
  intro x y h
  have he := congrArg rn1ToScalar h
  change a * rn1ToScalar x + c = a * rn1ToScalar y + c at he
  exact realEquivRn1.symm.injective (mul_left_cancel₀ ha (add_right_cancel he))

private noncomputable def lineMeshScale {k : ℕ} (p q : Fin (k + 2) → ℝ) : LineFaceIndex k → ℝ
  | .inl _ => 1
  | .inr j => (q j.succ - q j.castSucc) / (p j.succ - p j.castSucc)

private def lineMeshFirst {k : ℕ} : LineFaceIndex k → Fin (k + 2)
  | .inl i => i
  | .inr j => j.castSucc

private noncomputable def lineMeshMap {k : ℕ} (p q : Fin (k + 2) → ℝ) (i : LineFaceIndex k) :
    Rn 1 →ᵃ[ℝ] Rn 1 :=
  lineAffine (lineMeshScale p q i) (q (lineMeshFirst i) - lineMeshScale p q i * p (lineMeshFirst i))

private theorem lineMeshMap_injective {k : ℕ} {p q : Fin (k + 2) → ℝ}
    (hp : StrictMono p) (hq : StrictMono q) (i : LineFaceIndex k) :
    Injective (lineMeshMap p q i) := by
  apply lineAffine_injective
  cases i with
  | inl i => exact one_ne_zero
  | inr j =>
    exact div_ne_zero (sub_ne_zero.mpr (hq j.castSucc_lt_succ).ne.symm)
      (sub_ne_zero.mpr (hp j.castSucc_lt_succ).ne.symm)

private theorem lineMeshMap_vertex {k : ℕ} {p q : Fin (k + 2) → ℝ} (hp : StrictMono p)
    (i : LineFaceIndex k) {j : Fin (k + 2)} (hj : j ∈ lineFaceLabels i) :
    lineMeshMap p q i (scalarToRn1 (p j)) = scalarToRn1 (q j) := by
  have hFirst : lineMeshMap p q i (scalarToRn1 (p (lineMeshFirst i))) =
      scalarToRn1 (q (lineMeshFirst i)) := by
    apply congrArg scalarToRn1
    change lineMeshScale p q i * p (lineMeshFirst i) +
      (q (lineMeshFirst i) - lineMeshScale p q i * p (lineMeshFirst i)) = q (lineMeshFirst i)
    ring
  cases i with
  | inl i =>
    have he : j = i := Finset.mem_singleton.mp hj
    subst j
    exact hFirst
  | inr i =>
    rcases (show j = i.castSucc ∨ j = i.succ by
      simpa only [lineFaceLabels, Finset.mem_insert, Finset.mem_singleton] using hj) with rfl | rfl
    · exact hFirst
    apply congrArg scalarToRn1
    let a := (q i.succ - q i.castSucc) / (p i.succ - p i.castSucc)
    change a * p i.succ + (q i.castSucc - a * p i.castSucc) = q i.succ
    calc
      _ = a * (p i.succ - p i.castSucc) + q i.castSucc := by ring
      _ = q i.succ := by
        dsimp [a]
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (hp i.castSucc_lt_succ).ne.symm)]
        exact sub_add_cancel _ _

private theorem lineMeshMap_image_vertices {k : ℕ} {p q : Fin (k + 2) → ℝ}
    (hp : StrictMono p) (i : LineFaceIndex k) {J : Set (Fin (k + 2))}
    (hJ : J ⊆ lineFaceLabels i) :
    lineMeshMap p q i '' ((scalarToRn1 ∘ p) '' J) = (scalarToRn1 ∘ q) '' J := by
  rw [image_image]
  exact Set.image_congr (fun j hj => lineMeshMap_vertex hp i (hJ hj))

private theorem lineMeshMap_image_hull {k : ℕ} {p q : Fin (k + 2) → ℝ}
    (hp : StrictMono p) (i : LineFaceIndex k) {J : Set (Fin (k + 2))}
    (hJ : J ⊆ lineFaceLabels i) :
    lineMeshMap p q i '' convexHull ℝ ((scalarToRn1 ∘ p) '' J) =
      convexHull ℝ ((scalarToRn1 ∘ q) '' J) := by
  rw [AffineMap.image_convexHull, lineMeshMap_image_vertices hp i hJ]

private theorem lineMeshMap_image_face {k : ℕ} {p q : Fin (k + 2) → ℝ} (hp : StrictMono p)
    (i : LineFaceIndex k) :
    lineMeshMap p q i '' convexHull ℝ (lineFace p i : Set (Rn 1)) =
      convexHull ℝ (lineFace q i : Set (Rn 1)) := by
  classical
  letI : DecidableEq (Rn 1) := Classical.decEq _
  simp only [lineFace, Finset.coe_image]
  exact lineMeshMap_image_hull hp i (Subset.refl _)

private theorem lineMeshMap_hullOverlap {k : ℕ} {p : Fin (k + 2) → ℝ}
    (hp : StrictMono p) (i j : LineFaceIndex k) :
    convexHull ℝ (lineFace p i : Set (Rn 1)) ∩ convexHull ℝ (lineFace p j : Set (Rn 1)) =
      convexHull ℝ ((scalarToRn1 ∘ p) '' ((lineFaceLabels i : Set _) ∩ lineFaceLabels j)) := by
  classical
  letI : DecidableEq (Rn 1) := Classical.decEq _
  rw [lineHull_inter_eq hp]
  simp only [lineFace, Finset.coe_image]
  have hInj : Injective (scalarToRn1 ∘ p) := realEquivRn1.injective.comp hp.injective
  rw [image_inter hInj]

private theorem lineMeshMap_agree {k : ℕ} {p q : Fin (k + 2) → ℝ} (hp : StrictMono p)
    (i j : LineFaceIndex k) :
    EqOn (lineMeshMap p q i) (lineMeshMap p q j)
      (convexHull ℝ (lineFace p i : Set (Rn 1)) ∩ convexHull ℝ (lineFace p j : Set (Rn 1))) := by
  rw [lineMeshMap_hullOverlap hp]
  apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
  rintro _ ⟨a, ha, rfl⟩
  exact (lineMeshMap_vertex hp i ha.1).trans (lineMeshMap_vertex hp j ha.2).symm

private theorem lineInterior_edge_eq_diff {k : ℕ} {p : Fin (k + 2) → ℝ} (hp : StrictMono p)
    (j : Fin (k + 1)) : intrinsicInterior ℝ (convexHull ℝ (lineFace p (.inr j) : Set (Rn 1))) =
      convexHull ℝ (lineFace p (.inr j) : Set (Rn 1)) \ lineFace p (.inr j) := by
  classical
  letI : DecidableEq (Rn 1) := Classical.decEq _
  rw [lineInterior_eq hp, lineHull_eq hp]
  have hPair : (lineFace p (.inr j) : Set (Rn 1)) =
      scalarLineHomeomorph '' ({p j.castSucc, p j.succ} : Set ℝ) := by
    rw [image_pair]
    simp only [lineFace, lineFaceLabels, Finset.image_insert, Finset.image_singleton,
      Function.comp_apply, Finset.coe_insert, Finset.coe_singleton]
    rfl
  rw [hPair, ← image_diff scalarLineHomeomorph.injective]
  congr 1
  change Ioo (p j.castSucc) (p j.succ) =
    Icc (p j.castSucc) (p j.succ) \ {p j.castSucc, p j.succ}
  ext r
  simp only [mem_Ioo, mem_diff, mem_Icc, mem_insert_iff, mem_singleton_iff,
    not_or]
  constructor
  · intro h
    exact ⟨⟨h.1.le, h.2.le⟩, h.1.ne.symm, h.2.ne⟩
  · rintro ⟨⟨hl, hu⟩, hlne, hune⟩
    exact ⟨hl.lt_of_ne (fun he => hlne he.symm), hu.lt_of_ne hune⟩

private theorem lineMeshMap_image_open {k : ℕ} {p q : Fin (k + 2) → ℝ}
    (hp : StrictMono p) (hq : StrictMono q) (i : LineFaceIndex k) :
    lineMeshMap p q i '' intrinsicInterior ℝ (convexHull ℝ (lineFace p i : Set (Rn 1))) =
      intrinsicInterior ℝ (convexHull ℝ (lineFace q i : Set (Rn 1))) := by
  classical
  letI : DecidableEq (Rn 1) := Classical.decEq _
  cases i with
  | inl i =>
    have hPoint (r : Fin (k + 2) → ℝ) (hr : StrictMono r) :
        intrinsicInterior ℝ (convexHull ℝ (lineFace r (.inl i) : Set (Rn 1))) =
          convexHull ℝ (lineFace r (.inl i) : Set (Rn 1)) :=
      (lineInterior_eq hr (.inl i)).trans (lineHull_eq hr (.inl i)).symm
    rw [hPoint p hp, hPoint q hq]
    exact lineMeshMap_image_face hp _
  | inr j =>
    rw [lineInterior_edge_eq_diff hp, lineInterior_edge_eq_diff hq,
      image_diff (lineMeshMap_injective hp hq _), lineMeshMap_image_face hp]
    congr 1
    simp only [lineFace, Finset.coe_image]
    exact lineMeshMap_image_vertices hp _ (Subset.refl _)

private theorem OMinStructure.definable_lineHull (S : OMinStructure)
    {k : ℕ} {p : Fin (k + 2) → ℝ} (hp : StrictMono p) (i : LineFaceIndex k) :
    S.Definable (convexHull ℝ (lineFace p i : Set (Rn 1))) := by
  rw [lineHull_eq hp]
  have hEnc : scalarLineHomeomorph '' lineClosed p i = encodeSet ℝ (lineClosed p i) := by
    change realEquivRn1 '' lineClosed p i = _
    rw [Equiv.image_eq_preimage_symm]
    rfl
  rw [hEnc]
  cases i with
  | inl i =>
    have hS : encodeSet ℝ (lineClosed p (.inl i)) = {scalarToRn1 (p i)} := by
      rw [← hEnc]
      exact image_singleton
    rw [hS]
    exact S.definable_singleton _
  | inr j => exact S.definableIcc _ _

private theorem OMinStructure.exists_definableTriangulation_of_lineMesh (S : OMinStructure)
    {A : Set (Rn 1)} {sets : List (Set (Rn 1))} {k : ℕ}
    (q : Fin (k + 2) → ℝ) (hq : StrictMono q) (indices : Set (LineFaceIndex k))
    (hSubfaces : ∀ i ∈ indices, ∀ j ∈ lineFaceLabels i, Sum.inl j ∈ indices)
    (hA : A = ⋃ i ∈ indices, convexHull ℝ (lineFace q i : Set (Rn 1)))
    (hSets : ∀ B ∈ sets, ∃ U ⊆ indices,
      B = ⋃ i ∈ U, intrinsicInterior ℝ (convexHull ℝ (lineFace q i : Set (Rn 1)))) :
    Nonempty (DefinableTriangulation S A sets) := by
  classical
  letI : DecidableEq (Rn 1) := Classical.decEq _
  let p (i : Fin (k + 2)) : ℝ := i.val
  have hp : StrictMono p := by
    intro i j h
    change (i.val : ℝ) < j.val
    exact_mod_cast (show i.val < j.val from h)
  let K := lineComplex p hp indices hSubfaces
  let D (i : indices) := convexHull ℝ (lineFace p i.val : Set (Rn 1))
  let E (i : indices) := convexHull ℝ (lineFace q i.val : Set (Rn 1))
  let f (i : indices) := lineMeshMap p q i.val
  have hSource : K.space = ⋃ i : indices, D i := by
    ext x
    rw [SimplicialComplex.mem_space_iff, mem_iUnion]
    constructor
    · rintro ⟨s, ⟨i, hi, rfl⟩, hs⟩
      exact ⟨⟨i, hi⟩, hs⟩
    · rintro ⟨i, hi⟩
      exact ⟨lineFace p i.val, ⟨i.val, i.property, rfl⟩, hi⟩
  have hTarget : A = ⋃ i : indices, E i := by
    rw [hA]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩
    · intro hx
      obtain ⟨i, hx⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨i.val, i.property, hx⟩
  have hDef (i : indices) : S.DefinableMap (D i) (f i) :=
    S.definable_restrict (subset_univ _) (S.definable_lineHull hp i.val)
      (S.definableMap_lineAffine _ _)
  have hCont (i : indices) : ContinuousOn (f i) (D i) := (lineAffine_continuous _ _).continuousOn
  have hClosed (i : indices) : IsClosed (D i) := (lineFace p i.val).finite_toSet.isClosed_convexHull ℝ
  obtain ⟨g, hg, hgCont, hgOn⟩ := S.exists_definableMap_glue_finite_closed hClosed hDef hCont
    (fun i j => lineMeshMap_agree hp i.val j.val)
  have hBij (i : indices) : BijOn (f i) (D i) (E i) := by
    have he : f i '' D i = E i := lineMeshMap_image_face hp i.val
    exact ⟨fun _ hx => he ▸ mem_image_of_mem _ hx, (lineMeshMap_injective hp hq i.val).injOn,
      fun _ hy => he.symm ▸ hy⟩
  have hMeet (i j : indices) : f i '' (D i ∩ D j) = E i ∩ E j := by
    change lineMeshMap p q i.val '' (convexHull ℝ (lineFace p i.val : Set (Rn 1)) ∩
      convexHull ℝ (lineFace p j.val : Set (Rn 1))) = _
    rw [lineMeshMap_hullOverlap hp, lineMeshMap_image_hull hp i.val inter_subset_left]
    exact (lineMeshMap_hullOverlap hq i.val j.val).symm
  have hgBij := bijOn_iUnion_of_eqOn hgOn hBij hMeet
  have hFinite : K.faces.Finite := indices.toFinite.image _
  have hRat (x) (hx : x ∈ K.vertices) (i : Fin 1) : ∃ t : ℚ, (t : ℝ) = x i := by
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp (K.vertices_eq ▸ hx)
    obtain ⟨j, _, rfl⟩ : s ∈ lineFace p '' indices := hs
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxs
    refine ⟨r.val, ?_⟩
    norm_cast
  refine ⟨⟨K, hFinite, hRat, g, hSource.symm ▸ hg, hSource.symm ▸ hgCont,
    hSource.symm ▸ hTarget.symm ▸ hgBij, ?_⟩⟩
  intro B hB
  obtain ⟨U, hU, hB⟩ := hSets B hB
  refine ⟨lineFace p '' U, image_mono hU, ?_⟩
  have hOpen (i : LineFaceIndex k) (hi : i ∈ U) :
      g '' intrinsicInterior ℝ (convexHull ℝ (lineFace p i : Set (Rn 1))) =
        intrinsicInterior ℝ (convexHull ℝ (lineFace q i : Set (Rn 1))) :=
    (((hgOn ⟨i, hU hi⟩).mono intrinsicInterior_subset).image_eq).trans (lineMeshMap_image_open hp hq i)
  rw [hB]
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨i, hi, hx⟩
    exact ⟨lineFace p i, ⟨i, hi, rfl⟩, (hOpen i hi).symm ▸ hx⟩
  · rintro ⟨s, ⟨i, hi, rfl⟩, hx⟩
    exact ⟨i, hi, hOpen i hi ▸ hx⟩

private theorem lineLabel_mem_closed {k : ℕ} {p : Fin (k + 2) → ℝ} (hp : StrictMono p)
    {i : LineFaceIndex k} {j : Fin (k + 2)} (hj : j ∈ lineFaceLabels i) :
    p j ∈ lineClosed p i := by
  cases i with
  | inl i =>
    have he : j = i := Finset.mem_singleton.mp hj
    exact he ▸ mem_singleton _
  | inr i =>
    have h := (hp i.castSucc_lt_succ).le
    rcases (show j = i.castSucc ∨ j = i.succ by
      simpa only [lineFaceLabels, Finset.mem_insert, Finset.mem_singleton] using hj) with rfl | rfl
    · exact left_mem_Icc.mpr h
    · exact right_mem_Icc.mpr h

private theorem OMinStructure.exists_lineMesh (S : OMinStructure)
    {A : Set (Rn 1)} (hA : S.Definable A) (hClosed : IsClosed A) (hBound : Bornology.IsBounded A)
    (sets : List (Set (Rn 1))) (hSets : ∀ B ∈ sets, S.Definable B)
    (hSub : ∀ B ∈ sets, B ⊆ A) :
    ∃ (k : ℕ) (q : Fin (k + 2) → ℝ) (indices : Set (LineFaceIndex k)),
      StrictMono q ∧ (∀ i ∈ indices, ∀ j ∈ lineFaceLabels i, Sum.inl j ∈ indices) ∧
      A = (⋃ i ∈ indices, convexHull ℝ (lineFace q i : Set (Rn 1))) ∧
      (∀ B ∈ sets, ∃ U ⊆ indices,
        B = ⋃ i ∈ U, intrinsicInterior ℝ (convexHull ℝ (lineFace q i : Set (Rn 1)))) := by
  classical
  let R (B : Set (Rn 1)) := scalarToRn1 ⁻¹' B
  have hR (B : Set (Rn 1)) (hB : S.Definable B) : DefinableSetOf S.Definable (R B) := by
    change S.Definable (encodeSet ℝ (R B))
    convert hB using 1
    ext z
    rw [mem_encodeSet_real]
    simp [R]
  have hRCompact : IsCompact (R A) := by
    change IsCompact (scalarLineHomeomorph ⁻¹' A)
    have hImage : scalarLineHomeomorph.symm '' A = scalarLineHomeomorph ⁻¹' A := by
      simpa only [Homeomorph.symm_symm] using scalarLineHomeomorph.symm.image_eq_preimage_symm A
    rw [← hImage]
    exact (Metric.isCompact_of_isClosed_isBounded hClosed hBound).image scalarLineHomeomorph.symm.continuous
  let T := A :: sets
  have hDefT (B : Set (Rn 1)) (hB : B ∈ T) : S.Definable B := by
    rcases List.mem_cons.mp hB with rfl | hB
    · exact hA
    · exact hSets B hB
  let F : Set ℝ := ⋃ B ∈ (T.toFinset : Set (Set (Rn 1))), frontier (R B)
  have hF : F.Finite := (Finset.finite_toSet T.toFinset).biUnion fun B hB =>
    S.finiteFrontierReal (hR B (hDefT B (by simpa using hB)))
  have hCompact := hF.isCompact.union hRCompact
  obtain ⟨l, hl⟩ := hCompact.bddBelow
  obtain ⟨u, hu⟩ := hCompact.bddAbove
  let a := l - 1
  let b := max l u + 1
  have hab : a < b := by
    dsimp [a, b]
    linarith [le_max_left l u]
  have hInside : F ∪ R A ⊆ Ioo a b := by
    intro t ht
    exact ⟨(sub_lt_self l one_pos).trans_le (hl ht),
      (hu ht).trans_lt ((le_max_right l u).trans_lt (lt_add_one _))⟩
  let D := subdivisionOfFinset hab hF.toFinset
    (fun t ht => hInside (Or.inl (hF.mem_toFinset.mp ht)))
  let q := D.point
  have hq : StrictMono q := D.point.strictMono
  have hFsub : F ⊆ (D.breakpoints : Set ℝ) := by
    intro t ht
    simp [D, ht]
  have hFront (B : Set (Rn 1)) (hB : B ∈ T) : frontier (R B) ⊆ (D.breakpoints : Set ℝ) :=
    fun t ht => hFsub (mem_iUnion₂.mpr ⟨B, by simpa using hB, ht⟩)
  have hAdap (B : Set (Rn 1)) (hB : B ∈ T) (i : LineFaceIndex D.n) :
      lineOpen q i ⊆ R B ∨ Disjoint (lineOpen q i) (R B) := by
    cases i with
    | inl i =>
      by_cases h : q i ∈ R B
      · exact Or.inl (singleton_subset_iff.mpr h)
      · exact Or.inr (disjoint_left.mpr fun t ht hB' => h ((mem_singleton_iff.mp ht) ▸ hB'))
    | inr i =>
      have hDis : Disjoint (D.gap i) (frontier (R B)) :=
        (D.gap_disjoint_breakpoints i).mono_right (hFront B hB)
      rcases Ioo_subset_or_subset_compl_of_disjoint_frontier hDis with h | h
      · exact Or.inl h
      · exact Or.inr (disjoint_left.mpr fun t ht hB' => h ht hB')
  have hCover (t : ℝ) (ht : t ∈ Ioo a b) : ∃ i : LineFaceIndex D.n, t ∈ lineOpen q i := by
    by_cases h : t ∈ (D.breakpoints : Set ℝ)
    · obtain ⟨i, hi⟩ := D.mem_breakpoints_iff.mp h
      exact ⟨.inl i, hi.symm⟩
    · obtain ⟨i, hi⟩ := D.exists_mem_gap_of_mem_Ioo_not_mem_breakpoints ht h
      exact ⟨.inr i, hi⟩
  let indices := {i : LineFaceIndex D.n | lineOpen q i ⊆ R A}
  have hClosedPiece {i : LineFaceIndex D.n} (hi : i ∈ indices) : lineClosed q i ⊆ R A := by
    rw [← closure_lineOpen hq i]
    exact closure_minimal hi hRCompact.isClosed
  have hSubfaces (i : LineFaceIndex D.n) (hi : i ∈ indices)
      (j : Fin (D.n + 2)) (hj : j ∈ lineFaceLabels i) : Sum.inl j ∈ indices :=
    singleton_subset_iff.mpr (hClosedPiece hi (lineLabel_mem_closed hq hj))
  have hRealOpen (B : Set (Rn 1)) (hB : B ∈ T) (hBA : B ⊆ A) :
      B = ⋃ i ∈ {i : LineFaceIndex D.n | lineOpen q i ⊆ R B},
        intrinsicInterior ℝ (convexHull ℝ (lineFace q i : Set (Rn 1))) := by
    ext z
    constructor
    · intro hz
      let t := rn1ToScalar z
      have htB : t ∈ R B := by simpa [R, t] using hz
      obtain ⟨i, hi⟩ := hCover t (hInside (Or.inr (hBA htB)))
      have hiSub := (hAdap B hB i).resolve_right (fun h => disjoint_left.mp h hi htB)
      refine mem_iUnion₂.mpr ⟨i, hiSub, ?_⟩
      rw [lineInterior_eq hq]
      exact ⟨t, hi, scalarToRn1_rn1ToScalar z⟩
    · intro hz
      obtain ⟨i, hi, hz⟩ := mem_iUnion₂.mp hz
      rw [lineInterior_eq hq] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      exact hi ht
  have hMeshA : A = ⋃ i ∈ indices, convexHull ℝ (lineFace q i : Set (Rn 1)) := by
    apply subset_antisymm
    · intro z hz
      have hEq := hRealOpen A List.mem_cons_self (Subset.refl _)
      rw [hEq] at hz
      obtain ⟨i, hi, hz⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr ⟨i, hi, intrinsicInterior_subset hz⟩
    · intro z hz
      obtain ⟨i, hi, hz⟩ := mem_iUnion₂.mp hz
      rw [lineHull_eq hq] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      exact hClosedPiece hi ht
  refine ⟨D.n, q, indices, hq, hSubfaces, hMeshA, ?_⟩
  intro B hB
  exact ⟨{i | lineOpen q i ⊆ R B}, fun _ hi => hi.trans (preimage_mono (hSub B hB)),
    hRealOpen B (List.mem_cons_of_mem _ hB) (hSub B hB)⟩

/-- Coste's Theorem 4.4 in ambient dimension one. A compact definable set
admits a finite rational simplicial triangulation compatible with any
prescribed finite list of definable subsets. -/
theorem OMinStructure.exists_definableTriangulation_one (S : OMinStructure)
    {A : Set (Rn 1)} (hA : S.Definable A) (hClosed : IsClosed A) (hBound : Bornology.IsBounded A)
    (sets : List (Set (Rn 1))) (hSets : ∀ B ∈ sets, S.Definable B)
    (hSub : ∀ B ∈ sets, B ⊆ A) : Nonempty (DefinableTriangulation S A sets) := by
  obtain ⟨_, q, indices, hq, hSubfaces, hMeshA, hMeshSets⟩ :=
    S.exists_lineMesh hA hClosed hBound sets hSets hSub
  exact S.exists_definableTriangulation_of_lineMesh q hq indices hSubfaces hMeshA hMeshSets

/-- In the first-coordinate-preserving base case the same line mesh can
be used with its original real vertices and the identity as the chart. -/
theorem OMinStructure.exists_definableTriangulation_one_identity (S : OMinStructure)
    {A : Set (Rn 1)} (hA : S.Definable A) (hCompact : IsCompact A)
    (sets : List (Set (Rn 1))) (hSets : ∀ B ∈ sets, S.Definable B)
    (hSub : ∀ B ∈ sets, B ⊆ A) (vertexCondition : Rn 1 → Prop)
    (hVertices : ∀ x, vertexCondition x) :
    ∃ T : DefinableTriangulation S A sets vertexCondition, T.map = id := by
  classical
  obtain ⟨_, q, indices, hq, hSubfaces, hMeshA, hMeshSets⟩ :=
    S.exists_lineMesh hA hCompact.isClosed hCompact.isBounded sets hSets hSub
  let K := lineComplex q hq indices hSubfaces
  have hSpace : K.space = A := (lineComplex_space_eq q hq indices hSubfaces).trans hMeshA.symm
  have hDef : S.DefinableMap K.space (id : Rn 1 → Rn 1) := by
    rw [hSpace]
    exact S.definableMap_coordinateEmbedding (Function.Embedding.refl (Fin 1)) hA
  have hBij : BijOn (id : Rn 1 → Rn 1) K.space A := by
    rw [hSpace]
    exact ⟨fun _ h => h, fun _ _ _ _ h => h, fun x hx => ⟨x, hx, rfl⟩⟩
  refine ⟨⟨K, indices.toFinite.image _, fun x _ => hVertices x, id, hDef,
    continuous_id.continuousOn, hBij, ?_⟩, rfl⟩
  intro B hB
  obtain ⟨U, hU, he⟩ := hMeshSets B hB
  refine ⟨lineFace q '' U, image_mono hU, ?_⟩
  rw [he]
  ext z
  constructor
  · intro hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨lineFace q i, mem_image_of_mem _ hi, z, hzi, rfl⟩
  · intro hz
    obtain ⟨s, ⟨i, hi, rfl⟩, w, hw, rfl⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨i, hi, hw⟩

/-- On the line, an increasing definable change of parameter that sends
integer indices to the breakpoints restricts to the rational mesh chart. -/
theorem OMinStructure.exists_definableTriangulation_one_reparameterized (S : OMinStructure)
    {A : Set (Rn 1)} (hA : S.Definable A) (hCompact : IsCompact A)
    (sets : List (Set (Rn 1))) (hSets : ∀ B ∈ sets, S.Definable B)
    (hSub : ∀ B ∈ sets, B ⊆ A)
    (hAlign : ∀ {k : ℕ} (q : Fin (k + 2) → ℝ), StrictMono q →
      ∃ e : ℝ ≃o ℝ, S.DefinableMap (univ : Set ℝ) e ∧ S.DefinableMap (univ : Set ℝ) e.symm ∧
        ∀ i, e (i.val : ℝ) = q i) :
    ∃ (τ : ℝ ≃o ℝ), S.DefinableMap (univ : Set ℝ) τ ∧ S.DefinableMap (univ : Set ℝ) τ.symm ∧
      ∃ T : DefinableTriangulation S A sets,
        EqOn (fun z => τ (T.map z 0)) (fun z => z 0) T.complex.space := by
  classical
  letI : DecidableEq (Rn 1) := Classical.decEq _
  obtain ⟨k, q, indices, hq, hSubfaces, hMeshA, hMeshSets⟩ :=
    S.exists_lineMesh hA hCompact.isClosed hCompact.isBounded sets hSets hSub
  obtain ⟨e, heDef, heInvDef, he⟩ := hAlign q hq
  let p (i : Fin (k + 2)) : ℝ := i.val
  have hp : StrictMono p := by
    intro i j h
    change (i.val : ℝ) < j.val
    exact_mod_cast (show i.val < j.val from h)
  let K := lineComplex p hp indices hSubfaces
  let E := scalarLineHomeomorph.symm.trans (e.toHomeomorph.trans scalarLineHomeomorph)
  have hDef : S.DefinableMap (univ : Set (Rn 1)) E := by
    have h := (S.definableMap_iff_encoded (α := ℝ) (β := ℝ)).mp heDef
    simpa only [encodeSet, preimage_univ] using h
  have hLift (U : Set ℝ) : E '' (scalarLineHomeomorph '' U) = scalarLineHomeomorph '' (e '' U) := by
    rw [image_image, image_image]
    ext z
    simp only [mem_image, Homeomorph.trans_apply,
      Homeomorph.symm_apply_apply, OrderIso.coe_toHomeomorph, E]
  have hClosed (i : LineFaceIndex k) :
      E '' convexHull ℝ (lineFace p i : Set (Rn 1)) = convexHull ℝ (lineFace q i : Set (Rn 1)) := by
    rw [lineHull_eq hp, lineHull_eq hq, hLift]
    cases i with
    | inl i => rw [lineClosed, lineClosed, image_singleton, he i]
    | inr i => rw [lineClosed, lineClosed, e.image_Icc, he i.castSucc, he i.succ]
  have hOpen (i : LineFaceIndex k) :
      E '' intrinsicInterior ℝ (convexHull ℝ (lineFace p i : Set (Rn 1))) =
        intrinsicInterior ℝ (convexHull ℝ (lineFace q i : Set (Rn 1))) := by
    rw [lineInterior_eq hp, lineInterior_eq hq, hLift]
    cases i with
    | inl i => rw [lineOpen, lineOpen, image_singleton, he i]
    | inr i => rw [lineOpen, lineOpen, e.image_Ioo, he i.castSucc, he i.succ]
  have hImage : E '' K.space = A := by
    change E '' (lineComplex p hp indices hSubfaces).space = A
    rw [lineComplex_space_eq, image_iUnion]
    simp only [image_iUnion, hClosed]
    exact hMeshA.symm
  have hKDef : S.Definable K.space := by
    have hPre := S.definable_preimageOn hDef hA
    change S.Definable {z | z ∈ (univ : Set (Rn 1)) ∧ E z ∈ A} at hPre
    have hEq : {z | z ∈ (univ : Set (Rn 1)) ∧ E z ∈ A} = K.space := by
      ext z
      change (z ∈ univ ∧ E z ∈ A) ↔ z ∈ K.space
      rw [← hImage]
      simp [E.injective.mem_set_image]
    rw [hEq] at hPre
    exact hPre
  have hRat (x) (hx : x ∈ K.vertices) (i : Fin 1) : ∃ t : ℚ, (t : ℝ) = x i := by
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp (K.vertices_eq ▸ hx)
    obtain ⟨j, _, rfl⟩ : s ∈ lineFace p '' indices := hs
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxs
    refine ⟨r.val, ?_⟩
    norm_cast
  refine ⟨e.symm, heInvDef, heDef, ⟨K, indices.toFinite.image _, hRat, E,
    S.definable_restrict (subset_univ _) hKDef hDef, E.continuous.continuousOn,
    ⟨fun _ h => hImage ▸ mem_image_of_mem _ h, E.injective.injOn, fun _ h => hImage.symm ▸ h⟩, ?_⟩, ?_⟩
  · intro B hB
    obtain ⟨U, hU, hB⟩ := hMeshSets B hB
    refine ⟨lineFace p '' U, image_mono hU, ?_⟩
    rw [hB]
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr ⟨lineFace p i, mem_image_of_mem _ hi, (hOpen i).symm ▸ hzi⟩
    · intro hz
      obtain ⟨s, ⟨i, hi, rfl⟩, hz'⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr ⟨i, hi, hOpen i ▸ hz'⟩
  · intro z _
    change e.symm (e (rn1ToScalar z)) = z 0
    rw [e.symm_apply_apply]
    rfl

end LeanOMIN
