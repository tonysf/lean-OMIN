import LeanOMIN.Chapter5.FiberTransfer
import LeanOMIN.Chapter5.RealClosedReal
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Real.Sqrt
import Mathlib.FieldTheory.IsRealClosed.Basic

/-!
# Real closedness of the field of definable germs

A polynomial can be lifted to a polynomial of the same degree with
definable functions as coefficients. Its degree agrees with the degree
of each specialized polynomial on a large set of parameters. Definable
choice selects the roots of these specialized real polynomials.
-/

open Set Filter Polynomial

namespace LeanOMIN.DefinableGerm

variable {S : OMinStructure} {m : ℕ} {l : Filter (Rn m)}

/-- Take the germ of a total definable function. -/
def germRingHom (S : OMinStructure) (l : Filter (Rn m)) :
    S.definableScalarFunctions m →+* DefinableGerm S l where
  toFun f := ofFun f.val f.property
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def evalAt (S : OMinStructure) (t : Rn m) : S.definableScalarFunctions m →+* ℝ where
  toFun f := f.val t
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem exists_polynomial_lift (P : Polynomial (DefinableGerm S l)) :
    ∃ Q : Polynomial (S.definableScalarFunctions m),
      Q.map (germRingHom S l) = P ∧ Q.natDegree = P.natDegree := by
  classical
  choose f hf he using fun j => exists_rep (P.coeff j)
  let a (j : ℕ) : S.definableScalarFunctions m := ⟨f j, hf j⟩
  let Q := ∑ j ∈ P.support, monomial j (a j)
  have hMap : Q.map (germRingHom S l) = P := by
    change (∑ j ∈ P.support, monomial j (a j)).map _ = _
    rw [Polynomial.map_sum]
    simp only [map_monomial]
    convert P.sum_monomial_eq using 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show germRingHom S l (a j) = P.coeff j from he j]
  have hLe : Q.natDegree ≤ P.natDegree := by
    apply natDegree_sum_le_of_forall_le P.support (fun j => monomial j (a j))
    intro j hj
    exact (natDegree_monomial_le _).trans (le_natDegree_of_ne_zero (mem_support_iff.mp hj))
  exact ⟨Q, hMap, le_antisymm hLe (hMap ▸ natDegree_map_le)⟩

private theorem definable_scalarProduct_univ (S : OMinStructure) (m : ℕ) :
    DefinableSetOf S.Definable (univ : Set (Rn m × ℝ)) := by
  change S.Definable (encodeSet _ _)
  rw [encodeSet, preimage_univ]
  exact S.definable_univ

private theorem definableMap_evalPolynomial (Q : Polynomial (S.definableScalarFunctions m)) :
    S.DefinableMap univ (fun p : Rn m × ℝ => Q.eval₂ (evalAt S p.1) p.2) := by
  have hFst := S.definableMap_prod_fst (Rn m) ℝ
  have hSnd := S.definableMap_prod_snd (Rn m) ℝ
  have hPow (j : ℕ) : S.DefinableMap univ (fun p : Rn m × ℝ => p.2 ^ j) := by
    induction j with
    | zero =>
        simpa only [pow_zero] using S.definable_const univ (1 : ℝ) (definable_scalarProduct_univ S m)
    | succ j ih =>
        simpa only [pow_succ] using OMinStructure.definableMap_mul ih hSnd
  induction Q using Polynomial.induction_on' with
  | add Q R hQ hR =>
      simpa only [eval₂_add] using OMinStructure.definableMap_add hQ hR
  | monomial j a =>
      have ha : S.DefinableMap univ (fun p : Rn m × ℝ => a.val p.1) :=
        S.definable_comp hFst a.property (mapsTo_univ _ _)
      simp only [eval₂_monomial]
      exact OMinStructure.definableMap_mul ha (hPow j)

private theorem definableMap_evalPolynomial_rep (Q : Polynomial (S.definableScalarFunctions m))
    {f : Rn m → ℝ} (hf : S.DefinableMap univ f) :
    S.DefinableMap univ (fun t => Q.eval₂ (evalAt S t) (f t)) := by
  have hId : S.DefinableMap univ (id : Rn m → Rn m) :=
    S.definableMap_coordinateEmbedding (Function.Embedding.refl (Fin m)) S.definable_univ
  exact S.definable_comp (S.definableMap_prodMk hId hf) (definableMap_evalPolynomial Q) (mapsTo_univ _ _)

private theorem ofFun_evalPolynomial (Q : Polynomial (S.definableScalarFunctions m))
    {f : Rn m → ℝ} (hf : S.DefinableMap univ f) :
    ofFun (fun t => Q.eval₂ (evalAt S t) (f t)) (definableMap_evalPolynomial_rep Q hf) =
      Q.eval₂ (germRingHom S l) (ofFun f hf) := by
  induction Q using Polynomial.induction_on' with
  | add Q R hQ hR =>
      rw [eval₂_add, ← hQ, ← hR]
      apply Subtype.ext
      exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => eval₂_add _ _)
  | monomial j a =>
      rw [eval₂_monomial]
      apply Subtype.ext
      exact Germ.coe_eq.mpr (Eventually.of_forall fun t => eval₂_monomial (evalAt S t) (f t))

theorem isSquare_of_nonneg {z : DefinableGerm S l} (hz : 0 ≤ z) : IsSquare z := by
  obtain ⟨f, hf, rfl⟩ := exists_rep z
  have hZero : (0 : DefinableGerm S l) =
      ofFun (fun _ : Rn m => (0 : ℝ)) (S.definable_const univ 0 S.definable_univ) := rfl
  rw [hZero, ofFun_le_iff] at hz
  let X : Set (Rn m × ℝ) := {p | f p.1 = p.2 * p.2}
  have hF : S.DefinableMap univ (fun p : Rn m × ℝ => f p.1) :=
    S.definable_comp (S.definableMap_prod_fst _ _) hf (mapsTo_univ _ _)
  have hS := S.definableMap_prod_snd (Rn m) ℝ
  have hX : DefinableSetOf S.Definable X := by
    simpa only [X, mem_univ, true_and] using
      S.definable_eq_of_definableMaps hF (OMinStructure.definableMap_mul hS hS)
  have hNear : ∀ᶠ t in l, ∃ u, (t, u) ∈ X := hz.mono fun t ht =>
    ⟨Real.sqrt (f t), (Real.mul_self_sqrt ht).symm⟩
  obtain ⟨g, hg, hG⟩ := S.exists_definable_witness_eventually hX hNear
  exact ⟨ofFun g hg, Subtype.ext (Germ.coe_eq.mpr hG)⟩

variable [DecidesDefinable S l]

theorem exists_isRoot_of_odd_natDegree [IsRealClosed ℝ] {P : Polynomial (DefinableGerm S l)}
    (hOdd : Odd P.natDegree) : ∃ x, P.IsRoot x := by
  obtain ⟨Q, hMap, hDegree⟩ := exists_polynomial_lift P
  have hP : P ≠ 0 := by
    intro he
    simp [he] at hOdd
  have hNonzero : germRingHom S l Q.leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff, ← coeff_map, hMap, hDegree, ← Polynomial.leadingCoeff]
    exact leadingCoeff_ne_zero.mpr hP
  have hNear : ∀ᶠ t in l, evalAt S t Q.leadingCoeff ≠ 0 :=
    (ofFun_ne_zero_iff (hf := Q.leadingCoeff.property)).mp hNonzero
  let X : Set (Rn m × ℝ) := {p | Q.eval₂ (evalAt S p.1) p.2 = 0}
  have hX : DefinableSetOf S.Definable X := by
    simpa only [X, mem_univ, true_and] using
      S.definable_eq_of_definableMaps (definableMap_evalPolynomial Q)
        (S.definable_const univ (0 : ℝ) (definable_scalarProduct_univ S m))
  have hExists : ∀ᶠ t in l, ∃ u, (t, u) ∈ X := by
    filter_upwards [hNear] with t ht
    have he : (Q.map (evalAt S t)).natDegree = P.natDegree :=
      (natDegree_map_of_leadingCoeff_ne_zero (evalAt S t) ht).trans hDegree
    obtain ⟨u, hu⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree
      (f := Q.map (evalAt S t)) (he.symm ▸ hOdd)
    exact ⟨u, by simpa only [X, mem_setOf_eq, IsRoot, eval_map] using hu⟩
  obtain ⟨f, hf, hF⟩ := S.exists_definable_witness_eventually hX hExists
  refine ⟨ofFun f hf, ?_⟩
  rw [← hMap, IsRoot, eval_map, ← ofFun_evalPolynomial Q hf]
  exact Subtype.ext (Germ.coe_eq.mpr hF)

instance : IsRealClosed (DefinableGerm S l) := by
  letI : IsRealClosed ℝ := real_isRealClosed
  exact IsRealClosed.of_linearOrderedField isSquare_of_nonneg exists_isRoot_of_odd_natDegree

end LeanOMIN.DefinableGerm
