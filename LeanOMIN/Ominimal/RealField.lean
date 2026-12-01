import LeanOMIN.Ominimal.MapOperations

open Set

namespace LeanOMIN

/-- The two field operations of the real field are definable.

These are instances of the algebraic-set closure in Coste's Definition 1.4. -/
class DefinableRealField (S : OMinStructure) : Prop where
  definable_add : S.DefinableMap (Set.univ : Set (ℝ × ℝ)) (fun p => p.1 + p.2)
  definable_mul : S.DefinableMap (Set.univ : Set (ℝ × ℝ)) (fun p => p.1 * p.2)

instance (S : OMinStructure) : DefinableRealField S := ⟨S.definable_add, S.definable_mul⟩

namespace OMinStructure

variable {S : OMinStructure}

theorem definableMap_add [DefinableRealField S] {α : Type} [RnEncoding α]
    {A : Set α} {f g : α → ℝ} (hf : S.DefinableMap A f) (hg : S.DefinableMap A g) :
    S.DefinableMap A (fun x => f x + g x) := by
  have hpair : DefinableMapOf S.Definable A (fun x => (f x, g x)) :=
    S.definableMap_prodMk hf hg
  have hop : DefinableMapOf S.Definable (Set.univ : Set (ℝ × ℝ)) (fun p => p.1 + p.2) :=
    DefinableRealField.definable_add (S := S)
  exact S.definable_comp hpair hop (mapsTo_univ _ _)

theorem definableMap_mul [DefinableRealField S] {α : Type} [RnEncoding α]
    {A : Set α} {f g : α → ℝ} (hf : S.DefinableMap A f) (hg : S.DefinableMap A g) :
    S.DefinableMap A (fun x => f x * g x) := by
  have hpair : DefinableMapOf S.Definable A (fun x => (f x, g x)) :=
    S.definableMap_prodMk hf hg
  have hop : DefinableMapOf S.Definable (Set.univ : Set (ℝ × ℝ)) (fun p => p.1 * p.2) :=
    DefinableRealField.definable_mul (S := S)
  exact S.definable_comp hpair hop (mapsTo_univ _ _)

theorem definableMap_neg {α : Type} [RnEncoding α] {A : Set α} {f : α → ℝ}
    (hf : S.DefinableMap A f) : S.DefinableMap A (fun x => -f x) := by
  change DefinableMapOf S.Definable A f at hf
  simpa only [Function.comp_def, neg_one_mul, add_zero] using
    S.definable_comp hf (S.definableRealAffine (-1) 0) (mapsTo_univ _ _)

theorem definableMap_sub [DefinableRealField S] {α : Type} [RnEncoding α]
    {A : Set α} {f g : α → ℝ} (hf : S.DefinableMap A f) (hg : S.DefinableMap A g) :
    S.DefinableMap A (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using definableMap_add hf (definableMap_neg hg)

private theorem definable_eq_const (S : OMinStructure) {n : ℕ} (i : Fin n) (r : ℝ) :
    S.Definable {x : Rn n | x i = r} := by
  let e : Fin 1 ↪ Fin n := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  have h := S.definable_preimage_coordinateEmbedding e (S.definable_singleton (scalarToRn1 r))
  convert h using 1
  ext z
  change z i = r ↔ z ∘ e = scalarToRn1 r
  simp [funext_iff, e, scalarToRn1]

/-- Division is definable on the pairs with a nonzero denominator. -/
private theorem definable_div_graph [DefinableRealField S] :
    S.DefinableMap {p : ℝ × ℝ | p.2 ≠ 0} (fun p => p.1 / p.2) := by
  let e : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hmul : S.Definable {x : Rn 3 | x 2 = x 0 * x 1} := by
    have h := DefinableRealField.definable_mul (S := S)
    change S.Definable {x : Rn 3 | (x 0, x 1) ∈ (Set.univ : Set (ℝ × ℝ)) ∧ x 2 = x 0 * x 1} at h
    simpa only [Set.mem_univ, true_and] using h
  have heq : reindexSet e {x : Rn 3 | x 2 = x 0 * x 1} =
      {x : Rn 3 | x 0 = x 2 * x 1} := by
    ext x
    rw [mem_reindexSet]
    change x (e 2) = x (e 0) * x (e 1) ↔ x 0 = x 2 * x 1
    have h1 : e 1 = 1 := by decide
    simp [e, h1]
  have hprod := S.definable_reindex e hmul
  rw [heq] at hprod
  have hnz := S.definable_compl (definable_eq_const S (1 : Fin 3) 0)
  change S.Definable {x : Rn 3 | x 1 ≠ 0 ∧ x 2 = x 0 / x 1}
  convert S.definable_inter hnz hprod using 1
  ext x
  change (x 1 ≠ 0 ∧ x 2 = x 0 / x 1) ↔ (x 1 ≠ 0 ∧ x 0 = x 2 * x 1)
  exact and_congr_right (fun h => (eq_div_iff h).trans eq_comm)

theorem definableMap_div [DefinableRealField S] {α : Type} [RnEncoding α]
    {A : Set α} {f g : α → ℝ} (hf : S.DefinableMap A f) (hg : S.DefinableMap A g)
    (hg0 : ∀ x ∈ A, g x ≠ 0) : S.DefinableMap A (fun x => f x / g x) := by
  have hpair : DefinableMapOf S.Definable A (fun x => (f x, g x)) :=
    S.definableMap_prodMk hf hg
  have hmap : MapsTo (fun x => (f x, g x)) A {p : ℝ × ℝ | p.2 ≠ 0} := hg0
  have hop : DefinableMapOf S.Definable {p : ℝ × ℝ | p.2 ≠ 0} (fun p => p.1 / p.2) :=
    definable_div_graph
  exact S.definable_comp hpair hop hmap

theorem definableAbs (S : OMinStructure) :
    S.DefinableMap (Set.univ : Set ℝ) abs := by
  have hneg := S.definableIio 0
  have hnonneg : DefinableSetOf S.Definable (Set.Ici (0 : ℝ)) := by
    rw [← Set.compl_Iio, DefinableSetOf, encodeSet, Set.preimage_compl]
    exact S.definable_compl hneg
  have fneg : S.DefinableMap (Set.Iio (0 : ℝ)) (fun t => -t) := by
    simpa only [neg_one_mul, add_zero] using
      S.definable_restrict (Set.subset_univ _) hneg (S.definableRealAffine (-1) 0)
  have fpos : S.DefinableMap (Set.Ici (0 : ℝ)) (fun t => t) := by
    simpa only [one_mul, add_zero] using
      S.definable_restrict (Set.subset_univ _) hnonneg (S.definableRealAffine 1 0)
  have hcover : Set.Iio (0 : ℝ) ∪ Set.Ici 0 = Set.univ := by rw [← Set.compl_Iio, Set.union_compl_self]
  have hdis : Disjoint (Set.Iio (0 : ℝ)) (Set.Ici 0) := by rw [← Set.compl_Iio]; exact disjoint_compl_right
  have he : piecewiseOn (Set.Iio (0 : ℝ)) (fun t => -t) (fun t => t) = abs := by
    funext t
    by_cases ht : t < 0
    · rw [piecewiseOn_of_mem (show t ∈ Set.Iio (0 : ℝ) from ht), abs_of_neg ht]
    · rw [piecewiseOn_of_not_mem (show t ∉ Set.Iio (0 : ℝ) from ht),
        abs_of_nonneg (le_of_not_gt ht)]
  rw [← hcover, ← he]
  exact S.definable_piecewise hdis hneg hnonneg fneg fpos

end OMinStructure

end LeanOMIN
