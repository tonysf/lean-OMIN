import LeanOMIN.Chapter1.SemialgebraicSets
import LeanOMIN.Chapter5.FiniteFiberTypes
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

open Set Function MvPolynomial BigOperators

namespace LeanOMIN

/-- Monomials having degree at most `d` in each variable. -/
abbrev BoundedMonomialIndex (n d : ℕ) := Fin n → Fin (d + 1)

/-- The number of coefficients in the degree-bounded parameter family. -/
abbrev polynomialCoefficientDimension (n d : ℕ) : ℕ := Fintype.card (BoundedMonomialIndex n d)

private noncomputable def boundedMonomialEmbedding (n d : ℕ) :
    BoundedMonomialIndex n d ↪ (Fin n →₀ ℕ) where
  toFun e := Finsupp.equivFunOnFinite.symm (fun i => (e i).val)
  inj' := by
    intro e f hef
    funext j
    exact Fin.ext (congrArg (fun g : Fin n →₀ ℕ => g j) hef)

@[simp] private theorem boundedMonomialEmbedding_apply {n d : ℕ} (e : BoundedMonomialIndex n d) (i : Fin n) :
    boundedMonomialEmbedding n d e i = (e i).val := rfl

/-- The polynomial value with a variable vector of bounded-degree coefficients. -/
noncomputable def boundedPolynomialEval (n d : ℕ) (u : Rn (polynomialCoefficientDimension n d))
    (x : Rn n) : ℝ :=
  ∑ e : BoundedMonomialIndex n d, u ((Fintype.equivFin _) e) * ∏ i : Fin n, x i ^ (e i).val

theorem OMinStructure.definable_boundedPolynomialEval (S : OMinStructure) (n d : ℕ) :
    S.DefinableMap (univ : Set (Rn (polynomialCoefficientDimension n d) × Rn n))
      (fun p => boundedPolynomialEval n d p.1 p.2) := by
  classical
  let m := polynomialCoefficientDimension n d
  let D := (univ : Set (Rn m × Rn n))
  have hD : DefinableSetOf S.Definable D := S.definable_univ
  have hu := S.definableMap_prod_fst (Rn m) (Rn n)
  have hx := S.definableMap_prod_snd (Rn m) (Rn n)
  unfold boundedPolynomialEval
  apply OMinStructure.definableMap_finset_sum hD Finset.univ
  intro e _
  have hM := S.definableMap_mvPolynomialEval hD hx (monomial (boundedMonomialEmbedding n d e) (1 : ℝ))
  have he (x : Rn n) : MvPolynomial.eval x (monomial (boundedMonomialEmbedding n d e) (1 : ℝ)) =
      ∏ i : Fin n, x i ^ (e i).val := by
    rw [MvPolynomial.eval_eq']
    simp [MvPolynomial.support_monomial]
  exact OMinStructure.definableMap_mul (S.definableMap_coordinate hu _) (by simpa only [he] using hM)

/-- Every polynomial of bounded total degree is represented by the finite
real coefficient parameter family. -/
theorem exists_boundedPolynomialCoefficients {n d : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (hP : P.totalDegree ≤ d) :
    ∃ a : Rn (polynomialCoefficientDimension n d), ∀ x : Rn n,
      boundedPolynomialEval n d a x = MvPolynomial.eval x P := by
  classical
  let e := boundedMonomialEmbedding n d
  let i := Fintype.equivFin (BoundedMonomialIndex n d)
  let a (j : Fin (polynomialCoefficientDimension n d)) := P.coeff (e (i.symm j))
  have hSupport : P.support ⊆ Finset.univ.map e := by
    intro v hv
    let j (k : Fin n) : Fin (d + 1) := ⟨v k, Nat.lt_succ_of_le
      (((MvPolynomial.le_degreeOf_of_mem_support k hv).trans (P.degreeOf_le_totalDegree k)).trans hP)⟩
    refine Finset.mem_map.mpr ⟨j, Finset.mem_univ _, ?_⟩
    ext k
    rfl
  refine ⟨a, fun x => ?_⟩
  have hZero (v : Fin n →₀ ℕ) (_ : v ∈ Finset.univ.map e) (hv : v ∉ P.support) :
      P.coeff v * (∏ k : Fin n, x k ^ v k) = 0 := by
    rw [MvPolynomial.notMem_support_iff.mp hv, zero_mul]
  rw [MvPolynomial.eval_eq', Finset.sum_subset hSupport hZero, Finset.sum_map]
  unfold boundedPolynomialEval
  apply Finset.sum_congr rfl
  intro j hj
  change P.coeff (e (i.symm (i j))) * (∏ k : Fin n, x k ^ (j k).val) =
    P.coeff (e j) * (∏ k : Fin n, x k ^ e j k)
  simp only [Equiv.symm_apply_apply, e, boundedMonomialEmbedding_apply]

/-- The simultaneous zero set of a finite list of polynomial equations. -/
def polynomialSystemZeroSet {n : ℕ} (ps : List (MvPolynomial (Fin n) ℝ)) : Set (Rn n) :=
  {x | ∀ P ∈ ps, MvPolynomial.eval x P = 0}

private noncomputable def sumSquaresPoly {n : ℕ}
    (ps : List (MvPolynomial (Fin n) ℝ)) : MvPolynomial (Fin n) ℝ :=
  (ps.map fun P => P * P).sum

private theorem totalDegree_sumSquaresPoly {n d : ℕ} (ps : List (MvPolynomial (Fin n) ℝ))
    (hPs : ∀ P ∈ ps, P.totalDegree ≤ d) : (sumSquaresPoly ps).totalDegree ≤ 2 * d := by
  induction ps with
  | nil => simp [sumSquaresPoly]
  | cons P ps ih =>
    have hp : P.totalDegree ≤ d := hPs _ List.mem_cons_self
    have hq := ih (fun Q hQ => hPs Q (List.mem_cons_of_mem _ hQ))
    change ((P * P) + sumSquaresPoly ps).totalDegree ≤ 2 * d
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_mul _ _).trans (by omega)) hq)

private theorem eval_sumSquaresPoly_nonneg {n : ℕ} (ps : List (MvPolynomial (Fin n) ℝ)) (x : Rn n) :
    0 ≤ MvPolynomial.eval x (sumSquaresPoly ps) := by
  induction ps with
  | nil => simp [sumSquaresPoly]
  | cons P ps ih =>
    change 0 ≤ MvPolynomial.eval x (P * P + sumSquaresPoly ps)
    rw [MvPolynomial.eval_add, MvPolynomial.eval_mul]
    exact add_nonneg (mul_self_nonneg _) ih

private theorem eval_sumSquaresPoly_eq_zero_iff {n : ℕ} (ps : List (MvPolynomial (Fin n) ℝ)) (x : Rn n) :
    MvPolynomial.eval x (sumSquaresPoly ps) = 0 ↔ x ∈ polynomialSystemZeroSet ps := by
  induction ps with
  | nil => simp [sumSquaresPoly, polynomialSystemZeroSet]
  | cons P ps ih =>
    change MvPolynomial.eval x (P * P + sumSquaresPoly ps) = 0 ↔ x ∈ polynomialSystemZeroSet (P :: ps)
    rw [MvPolynomial.eval_add, MvPolynomial.eval_mul,
      add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (eval_sumSquaresPoly_nonneg ps x), ih]
    simp [polynomialSystemZeroSet, forall_eq_or_imp]

/-- The zero sets of the bounded-degree coefficient family. -/
def boundedPolynomialZeroFamily (n d : ℕ) : Set (Rn (polynomialCoefficientDimension n d) × Rn n) :=
  {p | boundedPolynomialEval n d p.1 p.2 = 0}

theorem OMinStructure.definable_boundedPolynomialZeroFamily (S : OMinStructure) (n d : ℕ) :
    DefinableSetOf S.Definable (boundedPolynomialZeroFamily n d) := by
  let D := (univ : Set (Rn (polynomialCoefficientDimension n d) × Rn n))
  have hD : DefinableSetOf S.Definable D := S.definable_univ
  simpa only [boundedPolynomialZeroFamily, D, mem_univ, true_and] using
    S.definable_eq_of_definableMaps (S.definable_boundedPolynomialEval n d) (S.definable_const D (0 : ℝ) hD)

/-- A finite system of polynomial equations of degree at most `d` is a single
fiber of the coefficient family of degree bound `2*d`. -/
theorem exists_boundedPolynomialZeroFamily_fiber {n d : ℕ} (ps : List (MvPolynomial (Fin n) ℝ))
    (hPs : ∀ P ∈ ps, P.totalDegree ≤ d) :
    ∃ a, familyFiber (boundedPolynomialZeroFamily n (2 * d)) a = polynomialSystemZeroSet ps := by
  obtain ⟨a, ha⟩ := exists_boundedPolynomialCoefficients (sumSquaresPoly ps) (totalDegree_sumSquaresPoly ps hPs)
  refine ⟨a, ?_⟩
  ext x
  change boundedPolynomialEval n (2 * d) a x = 0 ↔ x ∈ polynomialSystemZeroSet ps
  rw [ha x, eval_sumSquaresPoly_eq_zero_iff]

end LeanOMIN
