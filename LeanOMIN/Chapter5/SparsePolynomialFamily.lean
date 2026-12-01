import LeanOMIN.Chapter5.SparsePolynomialPowers
import LeanOMIN.Ominimal.LinearAlgebra
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Logic.Equiv.Fin.Basic

open Set Function MvPolynomial BigOperators

namespace LeanOMIN

/-- Coefficients and two arrays encoding the exponents and signs. -/
abbrev sparsePolynomialParameterDimension (n k : ℕ) : ℕ := k + (k * n + k * n)

private def sparseCoefficientIndex {n k : ℕ} (i : Fin k) : Fin (sparsePolynomialParameterDimension n k) :=
  Fin.castAdd (k * n + k * n) i

private def sparseExponentIndex {n k : ℕ} (i : Fin k) (j : Fin n) : Fin (sparsePolynomialParameterDimension n k) :=
  Fin.natAdd k (Fin.castAdd (k * n) (finProdFinEquiv (i, j)))

private def sparseSignIndex {n k : ℕ} (i : Fin k) (j : Fin n) : Fin (sparsePolynomialParameterDimension n k) :=
  Fin.natAdd k (Fin.natAdd (k * n) (finProdFinEquiv (i, j)))

/-- The sparse real polynomial family with variable coefficients, exponents,
and signs, defined on an entire Euclidean parameter space. -/
noncomputable def sparsePolynomialEval (n k : ℕ) (u : Rn (sparsePolynomialParameterDimension n k))
    (x : Rn n) : ℝ :=
  ∑ i : Fin k, u (sparseCoefficientIndex i) *
    ∏ j : Fin n, signedSparsePower (x j) (u (sparseExponentIndex i j)) (u (sparseSignIndex i j))

private theorem definableMap_finset_prod {S : OMinStructure} {X I : Type} [RnEncoding X]
    {A : Set X} (hA : DefinableSetOf S.Definable A) (s : Finset I) {f : I → X → ℝ}
    (hf : ∀ i ∈ s, S.DefinableMap A (f i)) : S.DefinableMap A (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using S.definable_const A (1 : ℝ) hA
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact OMinStructure.definableMap_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem OMinStructure.definable_sparsePolynomialEval (S : OMinStructure)
    (hExp : S.DefinableMap (univ : Set ℝ) Real.exp) (n k : ℕ) :
    S.DefinableMap (univ : Set (Rn (sparsePolynomialParameterDimension n k) × Rn n))
      (fun p => sparsePolynomialEval n k p.1 p.2) := by
  classical
  let m := sparsePolynomialParameterDimension n k
  let D := (univ : Set (Rn m × Rn n))
  have hD : DefinableSetOf S.Definable D := S.definable_univ
  have hu := S.definableMap_prod_fst (Rn m) (Rn n)
  have hx := S.definableMap_prod_snd (Rn m) (Rn n)
  unfold sparsePolynomialEval
  apply OMinStructure.definableMap_finset_sum hD Finset.univ
  intro i _
  apply OMinStructure.definableMap_mul (S.definableMap_coordinate hu _)
  apply definableMap_finset_prod hD Finset.univ
  intro j _
  exact S.definableMap_signedSparsePower hExp hD (S.definableMap_coordinate hx j)
    (S.definableMap_coordinate hu _) (S.definableMap_coordinate hu _)

theorem continuous_sparsePolynomialEval (n k : ℕ) :
    Continuous (fun p : Rn (sparsePolynomialParameterDimension n k) × Rn n => sparsePolynomialEval n k p.1 p.2) := by
  unfold sparsePolynomialEval
  apply continuous_finset_sum Finset.univ
  intro i _
  apply ((continuous_apply _).comp continuous_fst).mul
  apply continuous_finset_prod Finset.univ
  intro j _
  exact continuous_signedSparsePower ((continuous_apply j).comp continuous_snd)
    ((continuous_apply _).comp continuous_fst) ((continuous_apply _).comp continuous_fst)

/-- Every polynomial with at most `k` nonzero coefficients occurs in the
family, with no bound on its degree. -/
theorem exists_sparsePolynomialCoefficients {n k : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (hP : P.support.card ≤ k) :
    ∃ a : Rn (sparsePolynomialParameterDimension n k), ∀ x : Rn n,
      sparsePolynomialEval n k a x = MvPolynomial.eval x P := by
  classical
  let e : P.support ↪ Fin k := P.support.equivFin.toEmbedding.trans (Fin.castLEEmb hP)
  let there (i : Fin k) : Prop := ∃ v : P.support, e v = i
  let v (i : Fin k) : Fin n →₀ ℕ := if h : there i then h.choose.val else 0
  let c (i : Fin k) := if there i then P.coeff (v i) else 0
  let l (j : Fin (k * n)) := ((v (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2 : ℝ)
  let s (j : Fin (k * n)) := (-1 : ℝ) ^ (v (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2
  refine ⟨Fin.append c (Fin.append l s), fun x => ?_⟩
  have hv (t : P.support) : v (e t) = t.val := by
    have ht : there (e t) := ⟨t, rfl⟩
    simp only [v, dif_pos ht]
    exact congrArg Subtype.val (e.injective ht.choose_spec)
  have hc (t : P.support) : c (e t) = P.coeff t.val := by
    have ht : there (e t) := ⟨t, rfl⟩
    simp only [c, if_pos ht, hv]
  have hZero : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      i ∉ (Finset.univ : Finset P.support).map e → c i * (∏ j : Fin n, x j ^ v i j) = 0 := by
    intro i _ hi
    have hNo : ¬ there i := fun ⟨t, ht⟩ => hi (Finset.mem_map.mpr ⟨t, Finset.mem_univ _, ht⟩)
    simp only [c, if_neg hNo, zero_mul]
  unfold sparsePolynomialEval
  simp only [sparseCoefficientIndex, sparseExponentIndex, sparseSignIndex, Fin.append_left,
    Fin.append_right, l, s, Equiv.symm_apply_apply, signedSparsePower_natCast]
  rw [← Finset.sum_subset (Finset.subset_univ _) hZero, Finset.sum_map, MvPolynomial.eval_eq']
  simp only [hc, hv]
  exact Finset.sum_attach P.support (fun u => P.coeff u * ∏ j : Fin n, x j ^ u j)

end LeanOMIN
