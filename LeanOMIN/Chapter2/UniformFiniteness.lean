import LeanOMIN.Ominimal.Coordinates
import Mathlib.Data.Finset.Sort

open Set

namespace LeanOMIN

/-- Coste 2.9 in ambient dimension one. There is only one parameter in `Rn 0`,
so the size of its finite fiber bounds all fibers. -/
theorem uniformFiniteness_base {A : Set (Rn 1)}
    (hfin : ∀ x : Rn 0, Finite {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A}) :
    ∃ k : ℕ, ∀ x : Rn 0, Nat.card {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A} ≤ k := by
  let base : Rn 0 := Fin.elim0
  let fiber := {y : ℝ // Fin.append base (scalarToRn1 y) ∈ A}
  letI : Finite fiber := hfin base
  letI := Fintype.ofFinite fiber
  refine ⟨Fintype.card fiber, ?_⟩
  intro x
  have hx : x = base := funext fun i => Fin.elim0 i
  rw [hx]
  change Nat.card fiber ≤ Fintype.card fiber
  exact Nat.card_eq_fintype_card.le

/-- Select the base coordinates and one of the proposed elements of the fiber. -/
private def fiberWitnessCoords {m k : ℕ} (i : Fin k) : Fin (m + 1) ↪ Fin (m + 1 + k) where
  toFun := Fin.snoc (fun j => Fin.castAdd k (Fin.castAdd 1 j)) (Fin.natAdd (m + 1) i)
  inj' := by
    apply Fin.snoc_injective_of_injective
    · exact (Fin.castAddEmb k).injective.comp (Fin.castAddEmb 1).injective
    · rintro ⟨j, hj⟩
      have h := congrArg Fin.val hj
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h
      omega

/-- The first block stores a base point and a value `t`. The last block stores a strictly
increasing tuple of fiber elements below `t`. -/
private def fiberLowerWitnesses {m : ℕ} (A : Set (Rn (m + 1))) (k : ℕ) :
    Set (Rn (m + 1 + k)) :=
  {z | (∀ i : Fin k, z ∘ fiberWitnessCoords i ∈ A) ∧
    (∀ i : Fin k, z (Fin.natAdd (m + 1) i) < z (Fin.castAdd k (Fin.last m))) ∧
    StrictMono (fun i : Fin k => z (Fin.natAdd (m + 1) i))}

private theorem definable_fiberLowerWitnesses {S : OMinStructure} {m : ℕ}
    {A : Set (Rn (m + 1))} (hA : S.Definable A) (k : ℕ) :
    S.Definable (fiberLowerWitnesses A k) := by
  have hmem : S.Definable {z : Rn (m + 1 + k) | ∀ i : Fin k, z ∘ fiberWitnessCoords i ∈ A} :=
    S.definable_setOf_forall (fun i => S.definable_preimage_coordinateEmbedding
      (fiberWitnessCoords i) hA)
  have hbelow := S.definable_setOf_forall (fun i : Fin k =>
    S.definable_lt_coordinates (Fin.natAdd (m + 1) i) (Fin.castAdd k (Fin.last m)))
  have hsort : S.Definable
      {z : Rn (m + 1 + k) | StrictMono (fun i : Fin k => z (Fin.natAdd (m + 1) i))} := by
    change S.Definable {z : Rn (m + 1 + k) | ∀ i j : Fin k, i < j → _}
    apply S.definable_setOf_forall
    intro i
    apply S.definable_setOf_forall
    intro j
    by_cases hij : i < j
    · simpa only [hij, true_implies] using
        S.definable_lt_coordinates (Fin.natAdd (m + 1) i) (Fin.natAdd (m + 1) j)
    · simpa only [hij, false_implies] using S.definable_univ (n := m + 1 + k)
  exact S.definable_inter hmem (S.definable_inter hbelow hsort)

/-- Points `(x,t)` for which at least `k` elements of the fiber over `x` lie below `t`. -/
def fiberHasAtLeastBelow {m : ℕ} (A : Set (Rn (m + 1))) (k : ℕ) : Set (Rn (m + 1)) :=
  prefixProjection (m + 1) k (fiberLowerWitnesses A k)

theorem definable_fiberHasAtLeastBelow {S : OMinStructure} {m : ℕ}
    {A : Set (Rn (m + 1))} (hA : S.Definable A) (k : ℕ) :
    S.Definable (fiberHasAtLeastBelow A k) :=
  S.definable_projection (definable_fiberLowerWitnesses hA k)

theorem fin_append_mem_fiberHasAtLeastBelow {m k : ℕ} {A : Set (Rn (m + 1))}
    {x : Rn m} {t : ℝ} :
    Fin.append x (scalarToRn1 t) ∈ fiberHasAtLeastBelow A k ↔
      ∃ ys : Rn k, StrictMono ys ∧
        ∀ i, Fin.append x (scalarToRn1 (ys i)) ∈ A ∧ ys i < t := by
  have hcoords (ys : Rn k) (i : Fin k) :
      Fin.append (Fin.append x (scalarToRn1 t)) ys ∘ fiberWitnessCoords i =
        Fin.append x (scalarToRn1 (ys i)) := by
    funext j
    refine Fin.lastCases ?_ (fun r => ?_) j
    · change Fin.append (Fin.append x (scalarToRn1 t)) ys
          (fiberWitnessCoords i (Fin.last m)) =
        Fin.append x (scalarToRn1 (ys i)) (Fin.natAdd m 0)
      simp only [fiberWitnessCoords, Function.Embedding.coeFn_mk,
        Fin.snoc_last, Fin.append_right, scalarToRn1]
    · change Fin.append (Fin.append x (scalarToRn1 t)) ys
          (fiberWitnessCoords i r.castSucc) =
        Fin.append x (scalarToRn1 (ys i)) (Fin.castAdd 1 r)
      simp only [fiberWitnessCoords, Function.Embedding.coeFn_mk, Fin.snoc_castSucc, Fin.append_left]
  have hlast : Fin.append x (scalarToRn1 t) (Fin.last m) = t := by
    change Fin.append x (scalarToRn1 t) (Fin.natAdd m (0 : Fin 1)) = t
    simp [scalarToRn1]
  simp only [fiberHasAtLeastBelow, mem_prefixProjection, fiberLowerWitnesses, mem_setOf_eq,
    hcoords, Fin.append_left, Fin.append_right, hlast]
  constructor
  · rintro ⟨ys, hmem, hlt, hmono⟩
    exact ⟨ys, hmono, fun i => ⟨hmem i, hlt i⟩⟩
  · rintro ⟨ys, hmono, h⟩
    exact ⟨ys, (fun i => (h i).1), (fun i => (h i).2), hmono⟩

theorem fin_append_mem_fiberHasAtLeastBelow_iff_card {m k : ℕ} {A : Set (Rn (m + 1))}
    {x : Rn m} {t : ℝ} (hfin : Finite {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A}) :
    Fin.append x (scalarToRn1 t) ∈ fiberHasAtLeastBelow A k ↔
      k ≤ Nat.card {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A ∧ y < t} := by
  let B : Set ℝ := {y | Fin.append x (scalarToRn1 y) ∈ A ∧ y < t}
  let F : Set ℝ := {y | Fin.append x (scalarToRn1 y) ∈ A}
  letI : Finite F := hfin
  letI : Finite B := Finite.of_injective
    (fun y : B => (⟨y.val, y.property.1⟩ : F))
    (fun _ _ h => Subtype.ext (congrArg (fun z : F => z.val) h))
  rw [fin_append_mem_fiberHasAtLeastBelow]
  change (∃ ys : Rn k, StrictMono ys ∧ ∀ i, ys i ∈ B) ↔ k ≤ Nat.card B
  constructor
  · rintro ⟨ys, hmono, hmem⟩
    have hcard := Finite.card_le_of_embedding
      (⟨fun i => ⟨ys i, hmem i⟩, fun _ _ h => hmono.injective (congrArg (fun z : B => z.val) h)⟩ :
        Fin k ↪ B)
    simpa only [Nat.card_fin] using hcard
  · intro hk
    letI := Fintype.ofFinite B
    let e : Fin (Fintype.card B) ≃o B := Fintype.orderIsoFinOfCardEq B rfl
    have hle : k ≤ Fintype.card B := by simpa only [Nat.card_eq_fintype_card] using hk
    refine ⟨fun i => (e (Fin.castLE hle i)).val, ?_, fun i => (e (Fin.castLE hle i)).property⟩
    intro i j hij
    exact e.strictMono (show Fin.castLE hle i < Fin.castLE hle j from hij)

/-- The graph relation for the element with zero-based rank `k` in a real fiber. -/
def orderedFiberGraph {m : ℕ} (A : Set (Rn (m + 1))) (k : ℕ) : Set (Rn (m + 1)) :=
  A ∩ (fiberHasAtLeastBelow A k \ fiberHasAtLeastBelow A (k + 1))

theorem definable_orderedFiberGraph {S : OMinStructure} {m : ℕ}
    {A : Set (Rn (m + 1))} (hA : S.Definable A) (k : ℕ) :
    S.Definable (orderedFiberGraph A k) :=
  S.definable_inter hA (S.definable_inter (definable_fiberHasAtLeastBelow hA k)
    (S.definable_compl (definable_fiberHasAtLeastBelow hA (k + 1))))

theorem fin_append_mem_orderedFiberGraph_iff_card {m k : ℕ} {A : Set (Rn (m + 1))}
    {x : Rn m} {t : ℝ} (hfin : Finite {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A}) :
    Fin.append x (scalarToRn1 t) ∈ orderedFiberGraph A k ↔
      Fin.append x (scalarToRn1 t) ∈ A ∧
        Nat.card {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A ∧ y < t} = k := by
  simp only [orderedFiberGraph, mem_inter_iff, mem_diff,
    fin_append_mem_fiberHasAtLeastBelow_iff_card hfin]
  exact and_congr_right (fun _ => by omega)

/-- In a finite fiber, the rank relation defines at most one element. -/
theorem orderedFiberGraph_unique {m k : ℕ} {A : Set (Rn (m + 1))}
    {x : Rn m} {t u : ℝ} (hfin : Finite {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A})
    (ht : Fin.append x (scalarToRn1 t) ∈ orderedFiberGraph A k)
    (hu : Fin.append x (scalarToRn1 u) ∈ orderedFiberGraph A k) : t = u := by
  let F : Set ℝ := {y | Fin.append x (scalarToRn1 y) ∈ A}
  have hF : F.Finite := hfin
  have less {r s : ℝ}
      (hr : Fin.append x (scalarToRn1 r) ∈ orderedFiberGraph A k)
      (hs : Fin.append x (scalarToRn1 s) ∈ orderedFiberGraph A k) : ¬ r < s := by
    rw [fin_append_mem_orderedFiberGraph_iff_card hfin] at hr hs
    intro hrs
    have hsub : {y | y ∈ F ∧ y < r} ⊂ {y | y ∈ F ∧ y < s} :=
      Set.ssubset_iff_exists.mpr
        ⟨fun _ hy => ⟨hy.1, hy.2.trans hrs⟩, r, ⟨hr.1, hrs⟩, fun h => lt_irrefl r h.2⟩
    have hfinite : {y | y ∈ F ∧ y < s}.Finite := hF.subset (fun _ h => h.1)
    have hcard := hfinite.card_lt_card hsub
    change Nat.card {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A ∧ y < r} <
      Nat.card {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A ∧ y < s} at hcard
    rw [hr.2, hs.2] at hcard
    exact (lt_irrefl k) hcard
  exact le_antisymm (le_of_not_gt (less hu ht)) (le_of_not_gt (less ht hu))

/-- A finite fiber has its zero-based rank-`k` element whenever its size exceeds `k`. -/
theorem exists_orderedFiberGraph_of_lt_card {m k : ℕ} {A : Set (Rn (m + 1))}
    {x : Rn m} (hfin : Finite {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A})
    (hk : k < Nat.card {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A}) :
    ∃ t : ℝ, Fin.append x (scalarToRn1 t) ∈ orderedFiberGraph A k := by
  let F := {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A}
  letI : Finite F := hfin
  letI := Fintype.ofFinite F
  let e : Fin (Fintype.card F) ≃o F := Fintype.orderIsoFinOfCardEq F rfl
  let i : Fin (Fintype.card F) := ⟨k, by simpa only [Nat.card_eq_fintype_card] using hk⟩
  let t : ℝ := (e i).val
  let B := {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A ∧ y < t}
  let index (y : B) : Fin (Fintype.card F) := e.symm ⟨y.val, y.property.1⟩
  have hindex (y : B) : index y < i := by
    have hlt : (⟨y.val, y.property.1⟩ : F) < e i := y.property.2
    simpa only [index, e.symm_apply_apply] using e.symm.strictMono hlt
  let iso : B ≃ Fin k := {
    toFun y := ⟨(index y).val, hindex y⟩
    invFun j := by
      let a : Fin (Fintype.card F) := ⟨j.val, j.isLt.trans i.isLt⟩
      exact ⟨(e a).val, (e a).property, e.strictMono (show a < i from j.isLt)⟩
    left_inv y := by
      apply Subtype.ext
      change (e (index y)).val = y.val
      simp [index]
    right_inv j := by
      apply Fin.ext
      change (e.symm (e (⟨j.val, j.isLt.trans i.isLt⟩ : Fin (Fintype.card F)))).val = j.val
      rw [e.symm_apply_apply] }
  refine ⟨t, (fin_append_mem_orderedFiberGraph_iff_card hfin).mpr ⟨(e i).property, ?_⟩⟩
  exact (Nat.card_congr iso).trans (Nat.card_fin k)

/-- The parameter set on which the zero-based rank-`k` fiber function is defined. -/
def orderedFiberDomain {m : ℕ} (A : Set (Rn (m + 1))) (k : ℕ) : Set (Rn m) :=
  prefixProjection m 1 (orderedFiberGraph A k)

theorem definable_orderedFiberDomain {S : OMinStructure} {m : ℕ} {A : Set (Rn (m + 1))}
    (hA : S.Definable A) (k : ℕ) : S.Definable (orderedFiberDomain A k) :=
  S.definable_projection (definable_orderedFiberGraph hA k)

theorem mem_orderedFiberDomain_iff_card {m k : ℕ} {A : Set (Rn (m + 1))} {x : Rn m}
    (hfin : Finite {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A}) :
    x ∈ orderedFiberDomain A k ↔ k < Nat.card {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A} := by
  let F : Set ℝ := {y | Fin.append x (scalarToRn1 y) ∈ A}
  have hF : F.Finite := hfin
  change (∃ y : Rn 1, Fin.append x y ∈ orderedFiberGraph A k) ↔ _
  constructor
  · rintro ⟨y, hy⟩
    rw [← scalarToRn1_rn1ToScalar y, fin_append_mem_orderedFiberGraph_iff_card hfin] at hy
    have hsub : {u | u ∈ F ∧ u < rn1ToScalar y} ⊂ F :=
      Set.ssubset_iff_exists.mpr
        ⟨fun _ h => h.1, rn1ToScalar y, hy.1, fun h => lt_irrefl _ h.2⟩
    have hcard := hF.card_lt_card hsub
    change Nat.card {u : ℝ // Fin.append x (scalarToRn1 u) ∈ A ∧ u < rn1ToScalar y} <
      Nat.card F at hcard
    rwa [hy.2] at hcard
  · intro hk
    obtain ⟨t, ht⟩ := exists_orderedFiberGraph_of_lt_card hfin hk
    exact ⟨scalarToRn1 t, ht⟩

/-- The element with rank `k` over `x`, with default value zero outside its domain. -/
noncomputable def orderedFiberFunction {m : ℕ} (A : Set (Rn (m + 1))) (k : ℕ)
    (x : Rn m) : ℝ := by
  classical
  exact if hx : x ∈ orderedFiberDomain A k then
    rn1ToScalar (Classical.choose (mem_prefixProjection.mp hx)) else 0

theorem orderedFiberFunction_mem_graph {m k : ℕ} {A : Set (Rn (m + 1))}
    {x : Rn m} (hx : x ∈ orderedFiberDomain A k) :
    Fin.append x (scalarToRn1 (orderedFiberFunction A k x)) ∈ orderedFiberGraph A k := by
  simpa only [orderedFiberFunction, dif_pos hx, scalarToRn1_rn1ToScalar] using
    Classical.choose_spec (mem_prefixProjection.mp hx)

theorem definable_orderedFiberFunction {S : OMinStructure} {m : ℕ} {A : Set (Rn (m + 1))}
    (hA : S.Definable A) (hfin : ∀ x : Rn m, Finite {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A})
    (k : ℕ) : S.DefinableScalarMap (orderedFiberDomain A k) (orderedFiberFunction A k) := by
  change S.Definable (encodeSet (Rn m × ℝ)
    (rawGraph (orderedFiberDomain A k) (orderedFiberFunction A k)))
  convert definable_orderedFiberGraph hA k using 1
  ext z
  let p := splitAtEquiv m 1 z
  have hz : Fin.append p.1 p.2 = z := by
    rw [← splitAtEquiv_symm_apply]
    exact (splitAtEquiv m 1).symm_apply_apply z
  rw [← hz]
  change ((splitAtEquiv m 1 (Fin.append p.1 p.2)).1 ∈ orderedFiberDomain A k ∧
      rn1ToScalar (splitAtEquiv m 1 (Fin.append p.1 p.2)).2 =
        orderedFiberFunction A k (splitAtEquiv m 1 (Fin.append p.1 p.2)).1) ↔ _
  rw [splitAtEquiv_fin_append]
  constructor
  · rintro ⟨hx, heq⟩
    rw [← scalarToRn1_rn1ToScalar p.2, heq]
    exact orderedFiberFunction_mem_graph hx
  · intro hg
    have hx : p.1 ∈ orderedFiberDomain A k := ⟨p.2, hg⟩
    rw [← scalarToRn1_rn1ToScalar p.2] at hg
    exact ⟨hx, orderedFiberGraph_unique (hfin _) hg (orderedFiberFunction_mem_graph hx)⟩

/-- In a definable family of finite fibers, every prescribed fiber size has a definable locus. -/
theorem definable_fiberCard_eq {S : OMinStructure} {m : ℕ} {A : Set (Rn (m + 1))}
    (hA : S.Definable A) (hfin : ∀ x : Rn m, Finite {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A})
    (k : ℕ) : S.Definable {x : Rn m | Nat.card {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A} = k} := by
  cases k with
  | zero =>
    convert S.definable_compl (definable_orderedFiberDomain hA 0) using 1
    ext x
    simp only [mem_setOf_eq, mem_compl_iff, mem_orderedFiberDomain_iff_card (hfin x)]
    omega
  | succ k =>
    convert S.definable_inter (definable_orderedFiberDomain hA k)
      (S.definable_compl (definable_orderedFiberDomain hA (k + 1))) using 1
    ext x
    simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff, mem_orderedFiberDomain_iff_card (hfin x)]
    omega

end LeanOMIN
