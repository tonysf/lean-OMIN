import LeanOMIN.Ominimal.Core
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Set

namespace LeanOMIN.OMinStructure

variable (S : OMinStructure)

/-- Pull back a definable relation along any choice of distinct coordinates.
The unused coordinates form an unrestricted factor of the cylinder. -/
theorem definable_preimage_coordinateEmbedding {m n : ℕ} (i : Fin m ↪ Fin n)
    {A : Set (Rn m)} (hA : S.Definable A) :
    S.Definable ((fun x : Rn n => x ∘ i) ⁻¹' A) := by
  classical
  let remaining : Set (Fin n) := (Set.range i)ᶜ
  let k := Fintype.card remaining
  let e : Fin (m + k) ≃ Fin n := finSumFinEquiv.symm.trans <|
    (Equiv.sumCongr (Equiv.ofInjective i i.injective) (Fintype.equivFin remaining).symm).trans
      (Equiv.Set.sumCompl (Set.range i))
  have he (j : Fin m) : e (Fin.castAdd k j) = i j := by
    simp only [e, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumCongr_apply, Sum.map_inl]
    rfl
  have hc : reindexSet e (rawProdSet m k A Set.univ) =
      (fun x : Rn n => x ∘ i) ⁻¹' A := by
    ext x
    rw [mem_reindexSet, mem_rawProdSet]
    simp only [Set.mem_univ, and_true, Set.mem_preimage]
    have hcoords : (splitAtEquiv m k ((reindexRn e).symm x)).1 = x ∘ i := by
      funext j
      change x (e (Fin.castAdd k j)) = x (i j)
      rw [he]
    rw [hcoords]
  rw [← hc]
  exact S.definable_reindex e (S.definable_prod hA S.definable_univ)

/-- Strict comparison of two coordinates is a definable relation. -/
theorem definable_lt_coordinates {n : ℕ} (i j : Fin n) :
    S.Definable {x : Rn n | x i < x j} := by
  by_cases hij : i = j
  · subst j
    simpa using S.definable_empty (n := n)
  let pick : Fin 2 → Fin n := fun a => if a = 0 then i else j
  have hinj : Function.Injective pick := by
    intro a b hab
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp_all [pick]
    omega
  let e : Fin 2 ↪ Fin n := ⟨pick, hinj⟩
  exact S.definable_preimage_coordinateEmbedding e
    (A := {z : Rn 2 | z 0 < z 1}) S.definable_lt

/-- Equality of two coordinates is a definable relation. -/
theorem definable_eq_coordinates {n : ℕ} (i j : Fin n) :
    S.Definable {x : Rn n | x i = x j} := by
  have he : {x : Rn n | x i = x j} =
      ({x | x i < x j} ∪ {x | x j < x i})ᶜ := by
    ext x
    change x i = x j ↔ ¬ (x i < x j ∨ x j < x i)
    simp
  rw [he]
  exact S.definable_compl (S.definable_union
    (S.definable_lt_coordinates i j) (S.definable_lt_coordinates j i))

/-- A finite family of definable coordinate conditions can be imposed simultaneously. -/
theorem definable_setOf_forall {n : ℕ} {ι : Type*} [Finite ι] {p : ι → Rn n → Prop}
    (hp : ∀ i, S.Definable {x | p i x}) : S.Definable {x | ∀ i, p i x} := by
  classical
  letI := Fintype.ofFinite ι
  have hs (s : Finset ι) : S.Definable {x | ∀ i ∈ s, p i x} := by
    induction s using Finset.induction_on with
    | empty => simpa using S.definable_univ (n := n)
    | insert i s hi ih =>
      have he : {x : Rn n | ∀ j ∈ insert i s, p j x} =
          {x | p i x} ∩ {x | ∀ j ∈ s, p j x} := by
        ext x
        simp
      rw [he]
      exact S.definable_inter (hp i) ih
  simpa using hs Finset.univ

end LeanOMIN.OMinStructure
