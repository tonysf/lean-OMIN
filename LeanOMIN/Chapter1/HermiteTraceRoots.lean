import LeanOMIN.Chapter1.HermiteMatrixCoefficients
import LeanOMIN.Chapter1.HermiteRootPartition
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Trace.Basic

/-!
# Trace from polynomial roots

The trace of multiplication by a polynomial in the quotient by a split
polynomial is the sum of its values at the roots, with multiplicity.
A power of a linear factor contributes its rank times the value at its
root. The Chinese remainder theorem adds the traces of coprime factors.
-/

open Algebra Polynomial
open scoped BigOperators Matrix Polynomial

namespace LeanOMIN

/-- At a power of a linear factor, only the scalar value contributes to the
trace. The difference from that scalar is nilpotent. -/
theorem trace_mk_X_sub_C_pow {K : Type*} [Field K] (a : K) (m : ℕ) (q : K[X]) :
    Algebra.trace K (AdjoinRoot ((X - C a) ^ m))
      (AdjoinRoot.mk ((X - C a) ^ m) q) = (m : K) * q.eval a := by
  let f : K[X] := (X - C a) ^ m
  have hf : f.Monic := (monic_X_sub_C a).pow m
  let s := AdjoinRoot.mk f q - algebraMap K (AdjoinRoot f) (q.eval a)
  have hmk : AdjoinRoot.mk f (C (q.eval a)) = algebraMap K (AdjoinRoot f) (q.eval a) := rfl
  have hNil : IsNilpotent s := by
    obtain ⟨g, hg⟩ : X - C a ∣ q - C (q.eval a) := dvd_iff_isRoot.mpr (by simp [IsRoot])
    refine ⟨m, ?_⟩
    have hX : (AdjoinRoot.mk f (X - C a)) ^ m = 0 := by
      rw [← map_pow]
      exact AdjoinRoot.mk_self
    dsimp only [s]
    rw [← hmk, ← map_sub, hg, map_mul, mul_pow, hX, zero_mul]
  have hTr := (Algebra.isNilpotent_trace_of_isNilpotent (R := K) hNil).eq_zero
  dsimp only [s] at hTr
  rw [map_sub, sub_eq_zero] at hTr
  change Algebra.trace K (AdjoinRoot f) (AdjoinRoot.mk f q) = _
  rw [hTr, Algebra.trace_algebraMap_of_basis (AdjoinRoot.powerBasisAux' hf)]
  simp [f, Polynomial.natDegree_pow, nsmul_eq_mul]

/-- Multiplication traces add over coprime polynomial factors. -/
theorem trace_mk_mul_of_isCoprime {K : Type*} [Field K] {p r : K[X]}
    (hp : p ≠ 0) (hr : r ≠ 0) (h : IsCoprime p r) (q : K[X]) :
    Algebra.trace K (AdjoinRoot (p * r)) (AdjoinRoot.mk (p * r) q) =
      Algebra.trace K (AdjoinRoot p) (AdjoinRoot.mk p q) +
        Algebra.trace K (AdjoinRoot r) (AdjoinRoot.mk r q) := by
  let I : Ideal K[X] := Ideal.span {p}
  let J : Ideal K[X] := Ideal.span {r}
  have hIJ : IsCoprime I J := (Ideal.isCoprime_span_singleton_iff p r).mpr h
  have hProd : Ideal.span {p * r} = I * J := (Ideal.span_singleton_mul_span_singleton p r).symm
  let crt := Ideal.quotientMulEquivQuotientProd I J hIJ
  let equiv : AdjoinRoot (p * r) ≃+* AdjoinRoot p × AdjoinRoot r :=
    (Ideal.quotEquivOfEq hProd).trans crt
  have hMk (f : K[X]) : equiv (AdjoinRoot.mk (p * r) f) =
      (AdjoinRoot.mk p f, AdjoinRoot.mk r f) := by
    change crt ((Ideal.quotEquivOfEq hProd) (Ideal.Quotient.mk _ f)) = _
    rw [Ideal.quotEquivOfEq_mk]
    apply Prod.ext
    · simp [crt]
      rfl
    · simp [crt]
      rfl
  let e : AdjoinRoot (p * r) ≃ₐ[K] AdjoinRoot p × AdjoinRoot r :=
    { __ := equiv
      commutes' := fun k => hMk (C k) }
  letI : Module.Finite K (AdjoinRoot p) := Module.Finite.of_basis (AdjoinRoot.powerBasis hp).basis
  letI : Module.Finite K (AdjoinRoot r) := Module.Finite.of_basis (AdjoinRoot.powerBasis hr).basis
  rw [← Algebra.trace_eq_of_algEquiv e]
  change Algebra.trace K (AdjoinRoot p × AdjoinRoot r) (equiv (AdjoinRoot.mk (p * r) q)) = _
  rw [hMk, Algebra.trace_prod_apply]

private theorem isCoprime_X_sub_C_of_eval_ne_zero {K : Type*} [Field K]
    {a : K} {r : K[X]} (hr : r.eval a ≠ 0) : IsCoprime (X - C a) r := by
  obtain ⟨s, hs⟩ : X - C a ∣ r - C (r.eval a) := dvd_iff_isRoot.mpr (by simp [IsRoot])
  have hDifference : r - (X - C a) * s = C (r.eval a) := by
    rw [← hs, sub_sub_cancel]
  refine ⟨-(C (r.eval a)⁻¹ * s), C (r.eval a)⁻¹, ?_⟩
  calc
    _ = C (r.eval a)⁻¹ * (r - (X - C a) * s) := by ring
    _ = 1 := by rw [hDifference, ← C_mul, inv_mul_cancel₀ hr, C_1]

/-- In the quotient by a nonzero split polynomial, the trace of multiplication
by the class of another polynomial sums its values at the roots, counted
with their multiplicities. -/
theorem trace_mk_eq_sum_eval_roots_of_splits {K : Type*} [Field K]
    (p q : K[X]) (hp : p ≠ 0) (hs : p.Splits) :
    Algebra.trace K (AdjoinRoot p) (AdjoinRoot.mk p q) =
      (p.roots.map (fun x => q.eval x)).sum := by
  classical
  suffices h : ∀ n : ℕ, ∀ P : K[X], P ≠ 0 → P.Splits → P.natDegree = n →
      Algebra.trace K (AdjoinRoot P) (AdjoinRoot.mk P q) =
        (P.roots.map (fun x => q.eval x)).sum from
    h p.natDegree p hp hs rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P hP hS hDegree
    by_cases h0 : P.natDegree = 0
    · have hRoots : P.roots = 0 := calc
        P.roots = (C (P.coeff 0)).roots := congrArg roots (eq_C_of_natDegree_eq_zero h0)
        _ = 0 := roots_C _
      letI : IsEmpty (Fin (AdjoinRoot.powerBasis hP).dim) := by
        rw [AdjoinRoot.powerBasis_dim, h0]
        infer_instance
      rw [hRoots, Multiset.map_zero, Multiset.sum_zero,
        Algebra.trace_eq_matrix_trace (AdjoinRoot.powerBasis hP).basis]
      unfold Matrix.trace
      exact Finset.sum_eq_zero fun i _ => isEmptyElim i
    · obtain ⟨a, ha⟩ := hS.exists_eval_eq_zero (degree_ne_of_natDegree_ne h0)
      let m := P.rootMultiplicity a
      let f := (X - C a) ^ m
      let r := P /ₘ f
      have hMul : f * r = P := pow_mul_divByMonic_rootMultiplicity_eq P a
      have hPos : 0 < m := (rootMultiplicity_pos hP).mpr ha
      have hf : f.Monic := (monic_X_sub_C a).pow m
      have hr : r ≠ 0 := by
        intro he
        exact hP (hMul.symm.trans (by rw [he, mul_zero]))
      have hrSplit : r.Splits := hS.of_dvd hP ⟨f, by rw [mul_comm, hMul]⟩
      have hrEval : r.eval a ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero a hP
      have hc : IsCoprime f r := (isCoprime_X_sub_C_of_eval_ne_zero hrEval).pow_left
      have hSum : m + r.natDegree = n := by
        rw [← hDegree, ← hMul, natDegree_mul hf.ne_zero hr]
        simp [f, Polynomial.natDegree_pow]
      have hTrace := ih r.natDegree (by omega) r hr hrSplit rfl
      rw [← hMul, trace_mk_mul_of_isCoprime hf.ne_zero hr hc q, hTrace,
        roots_mul (mul_ne_zero hf.ne_zero hr), Multiset.map_add, Multiset.sum_add]
      rw [trace_mk_X_sub_C_pow]
      simp only [f, roots_pow, roots_X_sub_C]
      apply congrArg (fun z => z + (r.roots.map (fun x => q.eval x)).sum)
      induction m with
      | zero => simp
      | succ m hm =>
        rw [succ_nsmul, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
          Multiset.sum_singleton, ← hm, Nat.cast_succ, add_mul, one_mul]

/-- Multiplication traces of real polynomials can be computed in the
complex splitting field and then restricted to their real part. -/
theorem trace_mk_eq_realPart_sum_complexRoots (p q : ℝ[X]) (hp : p ≠ 0) :
    Algebra.trace ℝ (AdjoinRoot p) (AdjoinRoot.mk p q) =
      ((complexRoots p).map (fun z => (q.map Complex.ofRealHom).eval z)).sum.re := by
  have h := map_trace_adjoinRoot_mk Complex.ofRealHom p q hp
  rw [trace_mk_eq_sum_eval_roots_of_splits _ _
    ((Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hp) (IsAlgClosed.splits _)] at h
  exact congrArg Complex.re h

/-- The polynomial with coefficients given by a finite vector. -/
noncomputable def coefficientPolynomial {K : Type*} [CommRing K] {d : ℕ} (v : Fin d → K) : K[X] :=
  ∑ i, C (v i) * X ^ i.val

/-- The quadratic form of the weighted trace matrix is the multiplication
trace of the weight times the square of the evaluated polynomial class. -/
theorem hermiteTraceMatrix_toQuadraticMap'_apply {K : Type*} [Field K] (p q : K[X])
    (v : Fin p.natDegree → K) :
    (hermiteTraceMatrix p q).toQuadraticMap' v =
      Algebra.trace K (AdjoinRoot p) (AdjoinRoot.mk p (q * coefficientPolynomial v ^ 2)) := by
  rw [Matrix.toQuadraticMap', LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']
  unfold coefficientPolynomial
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum, map_sum, dotProduct, Matrix.mulVec]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h : q * (C (v j) * X ^ j.val * (C (v i) * X ^ i.val)) =
      C (v i) * (C (v j) * (q * X ^ (i.val + j.val))) := by
    rw [pow_add]
    ring
  rw [h]
  simp only [map_mul, AdjoinRoot.mk_C]
  rw [← map_mul (AdjoinRoot.mk p) q (X ^ (i.val + j.val))]
  rw [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, ← Algebra.smul_def]
  simp only [map_smul, smul_eq_mul, hermiteTraceMatrix, Matrix.of_apply, mul_comm (v j)]

end LeanOMIN
