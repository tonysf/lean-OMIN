import LeanOMIN.Chapter3.DefinableChoice
import LeanOMIN.Chapter3.DefinablePaths
import LeanOMIN.Chapter5.DefinableGerms
import LeanOMIN.Ominimal.ProductMaps
import Mathlib.Order.Filter.Finite

/-!
# Fibers over definable types

A tuple of definable germs belongs to the generic fiber when any tuple of
representatives belongs to the corresponding real fibers eventually. The
projection law uses definable choice on the large set of parameters that
admit a witness.
-/

open Set Filter

namespace LeanOMIN

namespace DefinableGerm

variable {S : OMinStructure} {m n k : ℕ} {l : Filter (Rn m)}

/-- Take the germ of each coordinate of a total definable map. -/
def vectorOfFun (f : Rn m → Rn n) (hf : S.DefinableMap univ f) :
    Fin n → DefinableGerm S l :=
  fun i => ofFun (fun t => f t i) (S.definableMap_coordinate hf i)

theorem exists_vectorRep (x : Fin n → DefinableGerm S l) :
    ∃ (f : Rn m → Rn n) (hf : S.DefinableMap univ f), vectorOfFun f hf = x := by
  choose f hf hx using fun i => exists_rep (x i)
  let g (t : Rn m) : Rn n := fun i => f i t
  have hg : S.DefinableMap univ g := OMinStructure.definableMap_of_coordinateRn
    (S := S) (A := univ) S.definable_univ hf
  exact ⟨g, hg, funext hx⟩

theorem vectorOfFun_eq_iff {f g : Rn m → Rn n}
    {hf : S.DefinableMap univ f} {hg : S.DefinableMap univ g} :
    vectorOfFun (l := l) f hf = vectorOfFun g hg ↔ f =ᶠ[l] g := by
  rw [funext_iff]
  simp only [vectorOfFun, ofFun_eq_iff, Filter.EventuallyEq]
  exact eventually_all.symm.trans (eventually_congr (Eventually.of_forall fun _ => funext_iff.symm))

/-- Coste's fiber over a type, using total definable representatives. -/
def genericFiber (S : OMinStructure) (l : Filter (Rn m))
    (X : Set (Rn m × Rn n)) : Set (Fin n → DefinableGerm S l) :=
  {p | ∃ (f : Rn m → Rn n) (hf : S.DefinableMap univ f),
    vectorOfFun f hf = p ∧ ∀ᶠ t in l, (t, f t) ∈ X}

theorem vectorOfFun_mem_genericFiber_iff {X : Set (Rn m × Rn n)} {f : Rn m → Rn n}
    (hf : S.DefinableMap univ f) :
    vectorOfFun (l := l) f hf ∈ genericFiber S l X ↔ ∀ᶠ t in l, (t, f t) ∈ X := by
  refine ⟨?_, fun h => ⟨f, hf, rfl, h⟩⟩
  rintro ⟨g, hg, he, h⟩
  filter_upwards [h, vectorOfFun_eq_iff.mp he] with t ht htEq
  simpa only [← htEq] using ht

theorem definable_parameters_mem {X : Set (Rn m × Rn n)}
    (hX : DefinableSetOf S.Definable X) {f : Rn m → Rn n} (hf : S.DefinableMap univ f) :
    S.Definable {t : Rn m | (t, f t) ∈ X} := by
  have hI : S.DefinableMap univ (id : Rn m → Rn m) :=
    S.definableMap_coordinateEmbedding (Function.Embedding.refl (Fin m)) S.definable_univ
  simpa only [mem_univ, id_eq, true_and] using
    S.definable_preimageOn (S.definableMap_prodMk hI hf) hX

theorem genericFiber_inter (X Y : Set (Rn m × Rn n)) :
    genericFiber S l (X ∩ Y) = genericFiber S l X ∩ genericFiber S l Y := by
  ext p
  obtain ⟨f, hf, rfl⟩ := exists_vectorRep p
  simp only [mem_inter_iff, vectorOfFun_mem_genericFiber_iff]
  exact eventually_and

theorem genericFiber_univ : genericFiber S l (univ : Set (Rn m × Rn n)) = univ := by
  ext p
  obtain ⟨f, hf, rfl⟩ := exists_vectorRep p
  simp [vectorOfFun_mem_genericFiber_iff]

theorem genericFiber_mono {X Y : Set (Rn m × Rn n)} (h : X ⊆ Y) :
    genericFiber S l X ⊆ genericFiber S l Y := by
  rintro p ⟨f, hf, rfl, hF⟩
  exact (vectorOfFun_mem_genericFiber_iff hf).mpr (hF.mono (fun _ ht => h ht))

theorem genericFiber_compl [DecidesDefinable S l] {X : Set (Rn m × Rn n)}
    (hX : DefinableSetOf S.Definable X) :
    genericFiber S l Xᶜ = (genericFiber S l X)ᶜ := by
  ext p
  obtain ⟨f, hf, rfl⟩ := exists_vectorRep p
  simp only [mem_compl_iff, vectorOfFun_mem_genericFiber_iff]
  exact DecidesDefinable.compl_mem_iff (definable_parameters_mem hX hf)

theorem genericFiber_union [DecidesDefinable S l] {X Y : Set (Rn m × Rn n)}
    (hX : DefinableSetOf S.Definable X) (hY : DefinableSetOf S.Definable Y) :
    genericFiber S l (X ∪ Y) = genericFiber S l X ∪ genericFiber S l Y := by
  have hC : DefinableSetOf S.Definable (Xᶜ ∩ Yᶜ) := by
    change S.Definable (encodeSet _ _)
    rw [encodeSet, preimage_inter, preimage_compl, preimage_compl]
    exact S.definable_inter (S.definable_compl hX) (S.definable_compl hY)
  rw [union_eq_compl_compl_inter_compl X Y, genericFiber_compl hC, genericFiber_inter,
    genericFiber_compl hX, genericFiber_compl hY, compl_inter, compl_compl, compl_compl]

theorem vectorOfFun_append {f : Rn m → Rn n} {g : Rn m → Rn k}
    (hf : S.DefinableMap univ f) (hg : S.DefinableMap univ g) :
    vectorOfFun (l := l) (fun t => Fin.append (f t) (g t)) (definableMap_append hf hg) =
      Fin.append (vectorOfFun f hf) (vectorOfFun g hg) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    apply ofFun_eq_iff.mpr
    exact Eventually.of_forall fun t => Fin.append_left (f t) (g t) j
  · rw [Fin.append_right]
    apply ofFun_eq_iff.mpr
    exact Eventually.of_forall fun t => Fin.append_right (f t) (g t) j

theorem definableMap_append_encoded {P : Type} [RnEncoding P]
    {f : P → Rn n} {g : P → Rn k} (hf : S.DefinableMap univ f) (hg : S.DefinableMap univ g) :
    S.DefinableMap univ (fun t => Fin.append (f t) (g t)) := by
  have hU : DefinableSetOf S.Definable (univ : Set P) := by
    change S.Definable (encodeSet P univ)
    simpa [encodeSet] using S.definable_univ (n := RnEncoding.dim P)
  apply OMinStructure.definableMap_of_coordinateRn hU
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using S.definableMap_coordinate hf j
  · simpa only [Fin.append_right] using S.definableMap_coordinate hg j

/-- Parameter-preserving projection of the second factor onto a prefix. -/
def genericFiberPrefix (X : Set (Rn m × Rn (n + k))) : Set (Rn m × Rn n) :=
  {p | ∃ w : Rn k, (p.1, Fin.append p.2 w) ∈ X}

theorem definable_genericFiberPrefix {X : Set (Rn m × Rn (n + k))}
    (hX : DefinableSetOf S.Definable X) :
    DefinableSetOf S.Definable (genericFiberPrefix X) := by
  let P := Rn m × Rn n
  let W := Rn k
  have hP := S.definableMap_prod_fst P W
  have hW := S.definableMap_prod_snd P W
  have ht := S.definable_comp hP (S.definableMap_prod_fst (Rn m) (Rn n)) (mapsTo_univ _ _)
  have ha := S.definable_comp hP (S.definableMap_prod_snd (Rn m) (Rn n)) (mapsTo_univ _ _)
  have hMap := S.definableMap_prodMk ht (definableMap_append_encoded ha hW)
  have hRel : DefinableSetOf S.Definable {q : P × W | (q.1.1, Fin.append q.1.2 q.2) ∈ X} := by
    simpa only [mem_univ, true_and] using S.definable_preimageOn hMap hX
  exact S.definable_existsLast hRel

/-- Generic fibers commute with coordinate projection. -/
theorem mem_genericFiberPrefix_iff {X : Set (Rn m × Rn (n + k))}
    (hX : DefinableSetOf S.Definable X) (p : Fin n → DefinableGerm S l) :
    p ∈ genericFiber S l (genericFiberPrefix X) ↔
      ∃ q : Fin k → DefinableGerm S l, Fin.append p q ∈ genericFiber S l X := by
  obtain ⟨f, hf, rfl⟩ := exists_vectorRep p
  constructor
  · intro hp
    let A : Set (Rn m) := {t | ∃ w : Rn k, (t, Fin.append (f t) w) ∈ X}
    have hA : S.Definable A := definable_parameters_mem (definable_genericFiberPrefix hX) hf
    have hLarge : A ∈ l := (vectorOfFun_mem_genericFiber_iff hf).mp hp
    have ht := S.definableMap_prod_fst (Rn m) (Rn k)
    have hw := S.definableMap_prod_snd (Rn m) (Rn k)
    have hF := S.definable_comp ht hf (mapsTo_univ _ _)
    have hRel : DefinableSetOf S.Definable
        {p : Rn m × Rn k | (p.1, Fin.append (f p.1) p.2) ∈ X} := by
      simpa only [mem_univ, true_and] using S.definable_preimageOn
        (S.definableMap_prodMk ht (definableMap_append_encoded hF hw)) hX
    obtain ⟨g, hg, hG⟩ := S.definableChoiceOn (A := A) hA hRel (fun _ ht => ht)
    let G := piecewiseOn A g (fun _ => 0)
    have hDef : S.DefinableMap univ G := OMinStructure.definableMap_zeroExtend hA hg
    refine ⟨vectorOfFun G hDef, ?_⟩
    rw [← vectorOfFun_append hf hDef, vectorOfFun_mem_genericFiber_iff]
    filter_upwards [hLarge] with t ht
    change (t, Fin.append (f t) (G t)) ∈ X
    rw [show G t = g t from piecewiseOn_of_mem ht]
    exact hG t ht
  · rintro ⟨q, hq⟩
    obtain ⟨g, hg, rfl⟩ := exists_vectorRep q
    rw [← vectorOfFun_append hf hg, vectorOfFun_mem_genericFiber_iff] at hq
    exact (vectorOfFun_mem_genericFiber_iff hf).mpr (hq.mono (fun t ht => ⟨g t, ht⟩))

/-- Take the product of two families over the same parameter. -/
def familyProduct (X : Set (Rn m × Rn n)) (Y : Set (Rn m × Rn k)) :
    Set (Rn m × Rn (n + k)) :=
  {p | (p.1, (splitAtEquiv n k p.2).1) ∈ X ∧ (p.1, (splitAtEquiv n k p.2).2) ∈ Y}

theorem definable_familyProduct {X : Set (Rn m × Rn n)} {Y : Set (Rn m × Rn k)}
    (hX : DefinableSetOf S.Definable X) (hY : DefinableSetOf S.Definable Y) :
    DefinableSetOf S.Definable (familyProduct X Y) := by
  let P := Rn m × Rn (n + k)
  have ht := S.definableMap_prod_fst (Rn m) (Rn (n + k))
  have hw := S.definableMap_prod_snd (Rn m) (Rn (n + k))
  have hFirst : S.DefinableMap univ (fun z : Rn (n + k) => (splitAtEquiv n k z).1) :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb k) S.definable_univ
  have hSecond : S.DefinableMap univ (fun z : Rn (n + k) => (splitAtEquiv n k z).2) :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb n) S.definable_univ
  have ha : S.DefinableMap (univ : Set P) (fun p => (splitAtEquiv n k p.2).1) :=
    S.definable_comp (f := Prod.snd) (g := fun z => (splitAtEquiv n k z).1) hw hFirst (mapsTo_univ _ _)
  have hb : S.DefinableMap (univ : Set P) (fun p => (splitAtEquiv n k p.2).2) :=
    S.definable_comp (f := Prod.snd) (g := fun z => (splitAtEquiv n k z).2) hw hSecond (mapsTo_univ _ _)
  have hA : DefinableSetOf S.Definable {p : P | (p.1, (splitAtEquiv n k p.2).1) ∈ X} := by
    simpa only [mem_univ, true_and] using S.definable_preimageOn (S.definableMap_prodMk ht ha) hX
  have hB : DefinableSetOf S.Definable {p : P | (p.1, (splitAtEquiv n k p.2).2) ∈ Y} := by
    simpa only [mem_univ, true_and] using S.definable_preimageOn (S.definableMap_prodMk ht hb) hY
  exact S.definable_inter hA hB

theorem append_mem_genericFiber_familyProduct_iff {X : Set (Rn m × Rn n)}
    {Y : Set (Rn m × Rn k)} (p : Fin n → DefinableGerm S l) (q : Fin k → DefinableGerm S l) :
    Fin.append p q ∈ genericFiber S l (familyProduct X Y) ↔
      p ∈ genericFiber S l X ∧ q ∈ genericFiber S l Y := by
  obtain ⟨f, hf, rfl⟩ := exists_vectorRep p
  obtain ⟨g, hg, rfl⟩ := exists_vectorRep q
  rw [← vectorOfFun_append hf hg]
  simp only [vectorOfFun_mem_genericFiber_iff, familyProduct, mem_setOf_eq,
    splitAtEquiv_fin_append, eventually_and]

end DefinableGerm

end LeanOMIN
