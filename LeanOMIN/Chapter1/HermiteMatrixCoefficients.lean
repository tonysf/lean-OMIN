import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Defs
import Mathlib.Tactic.Ring

/-!
# Polynomial coefficients of a scaled Hermite matrix

On a fixed degree stratum, the ordinary companion matrix involves division by
the leading coefficient. Use its scaled companion and an even power of the
leading coefficient to clear the denominators of the weighted trace matrix.
-/

open scoped BigOperators Polynomial Matrix

namespace LeanOMIN

section Coefficients

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The companion matrix multiplied by the degree-stratum leading
coefficient. The formula is polynomial in the coefficients. -/
noncomputable def scaledCompanionMatrix (p : A[X]) (d : ℕ) : Matrix (Fin d) (Fin d) A :=
  Matrix.of fun i j =>
    if j.val + 1 = d then -p.coeff i.val
    else if i.val = j.val + 1 then p.coeff d else 0

@[simp] theorem map_scaledCompanionMatrix (f : A →+* B) (p : A[X]) (d : ℕ) :
    (scaledCompanionMatrix p d).map f = scaledCompanionMatrix (p.map f) d := by
  ext i j
  simp only [scaledCompanionMatrix, Matrix.map_apply, Matrix.of_apply, Polynomial.coeff_map]
  split_ifs <;> simp

/-- An even denominator-clearing exponent for a weight of degree at most
`k` and a sampling polynomial of degree `d`. -/
def hermiteScalingExponent (d k : ℕ) : ℕ := 2 * (d + k)

/-- The scaled Hermite matrix uses only addition and multiplication of
polynomial coefficients. Its parameters are the sampling degree and
an upper bound on the weight degree. -/
noncomputable def scaledHermiteMatrix (p q : A[X]) (d k : ℕ) : Matrix (Fin d) (Fin d) A :=
  Matrix.of fun i j => ∑ e ∈ Finset.range (k + 1),
    q.coeff e * p.coeff d ^ (hermiteScalingExponent d k - (e + (i.val + j.val))) *
      Matrix.trace (scaledCompanionMatrix p d ^ (e + (i.val + j.val)))

@[simp] theorem map_scaledHermiteMatrix (f : A →+* B) (p q : A[X]) (d k : ℕ) :
    (scaledHermiteMatrix p q d k).map f = scaledHermiteMatrix (p.map f) (q.map f) d k := by
  ext i j
  simp only [scaledHermiteMatrix, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, map_pow,
    Polynomial.coeff_map]
  apply Finset.sum_congr rfl
  intro e _
  rw [AddMonoidHom.map_trace f, Matrix.map_pow, map_scaledCompanionMatrix]

theorem isSymm_scaledHermiteMatrix (p q : A[X]) (d k : ℕ) :
    (scaledHermiteMatrix p q d k).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, scaledHermiteMatrix, Matrix.of_apply]
  rw [Nat.add_comm j.val i.val]

end Coefficients

section TraceMatrix

variable {K : Type*} [Field K]

/-- The weighted trace pairing in the power basis of the polynomial quotient. -/
noncomputable def hermiteTraceMatrix (p q : K[X]) : Matrix (Fin p.natDegree) (Fin p.natDegree) K :=
  Matrix.of fun i j => Algebra.trace K (AdjoinRoot p)
    (AdjoinRoot.mk p (q * Polynomial.X ^ (i.val + j.val)))

theorem isSymm_hermiteTraceMatrix (p q : K[X]) : (hermiteTraceMatrix p q).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hermiteTraceMatrix, Matrix.of_apply]
  rw [Nat.add_comm j.val i.val]

private theorem scaledCompanionMatrix_eq_leftMul (p : K[X]) (hp : p ≠ 0) :
    scaledCompanionMatrix p p.natDegree =
      p.leadingCoeff • Algebra.leftMulMatrix (AdjoinRoot.powerBasis hp).basis (AdjoinRoot.root p) := by
  change _ = p.leadingCoeff • Algebra.leftMulMatrix (AdjoinRoot.powerBasis hp).basis
    (AdjoinRoot.powerBasis hp).gen
  rw [PowerBasis.leftMulMatrix, PowerBasis.minpolyGen_eq, AdjoinRoot.minpoly_powerBasis_gen]
  ext i j
  change (if j.val + 1 = p.natDegree then -p.coeff i.val
    else if i.val = j.val + 1 then p.coeff p.natDegree else 0) =
    p.leadingCoeff * (if j.val + 1 = p.natDegree then -(p * Polynomial.C p.leadingCoeff⁻¹).coeff i.val
      else if i.val = j.val + 1 then 1 else 0)
  simp only [Polynomial.coeff_mul_C, Polynomial.coeff_natDegree]
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  split_ifs
  · field_simp
  · rw [mul_one]
  · rw [mul_zero]

private theorem hermiteTraceMatrix_eq_sum (p q : K[X]) (hp : p ≠ 0) {k : ℕ}
    (hk : q.natDegree ≤ k) (i j : Fin p.natDegree) :
    hermiteTraceMatrix p q i j =
      ∑ e ∈ Finset.range (k + 1), q.coeff e *
        Matrix.trace (Algebra.leftMulMatrix (AdjoinRoot.powerBasis hp).basis (AdjoinRoot.root p) ^
          (e + (i.val + j.val))) := by
  change Algebra.trace K (AdjoinRoot p) (AdjoinRoot.mk p (q * Polynomial.X ^ (i.val + j.val))) = _
  rw [Algebra.trace_eq_matrix_trace (AdjoinRoot.powerBasis hp).basis]
  have hQ : q = ∑ e ∈ Finset.range (k + 1), Polynomial.C (q.coeff e) * Polynomial.X ^ e :=
    q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hk)
  conv_lhs => rw [hQ]
  rw [Finset.sum_mul]
  simp only [map_sum, map_mul, map_pow, AdjoinRoot.mk_X, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro e _
  have hC : Algebra.leftMulMatrix (AdjoinRoot.powerBasis hp).basis (AdjoinRoot.mk p (Polynomial.C (q.coeff e))) =
      algebraMap K _ (q.coeff e) := by
    rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]
    exact AlgHom.commutes _ _
  rw [hC, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, ← pow_add,
    Matrix.trace_smul, smul_eq_mul]

/-- On the stratum of the indicated degree, the polynomial formula is the
weighted trace matrix times the even power used to clear denominators. -/
theorem scaledHermiteMatrix_eq_smul_trace (p q : K[X]) (hp : p ≠ 0) {k : ℕ}
    (hk : q.natDegree ≤ k) :
    scaledHermiteMatrix p q p.natDegree k =
      p.leadingCoeff ^ hermiteScalingExponent p.natDegree k • hermiteTraceMatrix p q := by
  ext i j
  change (∑ e ∈ Finset.range (k + 1), q.coeff e * p.coeff p.natDegree ^
    (hermiteScalingExponent p.natDegree k - (e + (i.val + j.val))) *
    Matrix.trace (scaledCompanionMatrix p p.natDegree ^ (e + (i.val + j.val)))) = _
  rw [Matrix.smul_apply, smul_eq_mul, hermiteTraceMatrix_eq_sum p q hp hk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have he' : e ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp he)
  have hExponent : e + (i.val + j.val) ≤ hermiteScalingExponent p.natDegree k := by
    have hi := i.isLt
    have hj := j.isLt
    unfold hermiteScalingExponent
    omega
  let L : Matrix (Fin p.natDegree) (Fin p.natDegree) K :=
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis hp).basis (AdjoinRoot.root p)
  have hL : scaledCompanionMatrix p p.natDegree = p.leadingCoeff • L :=
    scaledCompanionMatrix_eq_leftMul p hp
  rw [hL, smul_pow p.leadingCoeff L, Matrix.trace_smul, smul_eq_mul]
  change q.coeff e * p.leadingCoeff ^
    (hermiteScalingExponent p.natDegree k - (e + (i.val + j.val))) *
      (p.leadingCoeff ^ (e + (i.val + j.val)) * _) = _
  rw [mul_assoc, ← mul_assoc (p.leadingCoeff ^ _) (p.leadingCoeff ^ _) _, ← pow_add,
    Nat.sub_add_cancel hExponent, ← mul_assoc, mul_comm (q.coeff e), mul_assoc]
  rfl

/-- A nonzero constant polynomial has a zero-dimensional quotient. -/
theorem trace_adjoinRoot_mk_eq_zero_of_natDegree_eq_zero {p q : K[X]}
    (hp : p ≠ 0) (hd : p.natDegree = 0) :
    Algebra.trace K (AdjoinRoot p) (AdjoinRoot.mk p q) = 0 := by
  letI : IsEmpty (Fin (AdjoinRoot.powerBasis hp).dim) := by
    rw [AdjoinRoot.powerBasis_dim, hd]
    infer_instance
  rw [Algebra.trace_eq_matrix_trace (AdjoinRoot.powerBasis hp).basis]
  unfold Matrix.trace
  exact Finset.sum_eq_zero fun i _ => isEmptyElim i

/-- Multiplication traces in the polynomial quotient commute with extension
of the coefficient field. The constant case has an empty power basis. -/
theorem map_trace_adjoinRoot_mk {L : Type*} [Field L] (f : K →+* L)
    (p q : K[X]) (hp : p ≠ 0) :
    f (Algebra.trace K (AdjoinRoot p) (AdjoinRoot.mk p q)) =
      Algebra.trace L (AdjoinRoot (p.map f)) (AdjoinRoot.mk (p.map f) (q.map f)) := by
  let P := p.map f
  let Q := q.map f
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff f.injective).mpr hp
  have hd : P.natDegree = p.natDegree := Polynomial.natDegree_map_eq_of_injective f.injective p
  by_cases h : 0 < p.natDegree
  · let i : Fin p.natDegree := ⟨0, h⟩
    let j : Fin P.natDegree := ⟨0, hd.symm ▸ h⟩
    let k := q.natDegree
    let moment (d : ℕ) := ∑ e ∈ Finset.range (k + 1),
      Q.coeff e * P.coeff d ^ (hermiteScalingExponent d k - e) *
        Matrix.trace (scaledCompanionMatrix P d ^ e)
    have hmap := congrFun (congrFun (map_scaledHermiteMatrix f p q p.natDegree k) i) i
    change f (scaledHermiteMatrix p q p.natDegree k i i) = moment p.natDegree at hmap
    have hentry : scaledHermiteMatrix P Q P.natDegree k j j = moment P.natDegree := rfl
    have he := hmap.trans ((congrArg moment hd.symm).trans hentry.symm)
    rw [scaledHermiteMatrix_eq_smul_trace p q hp le_rfl,
      scaledHermiteMatrix_eq_smul_trace P Q hP Polynomial.natDegree_map_le,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_pow] at he
    have hleading : f p.leadingCoeff = P.leadingCoeff :=
      (Polynomial.leadingCoeff_map_of_injective f.injective p).symm
    rw [hleading, congrArg (fun d => hermiteScalingExponent d k) hd.symm] at he
    have hc := mul_left_cancel₀
      (pow_ne_zero (hermiteScalingExponent P.natDegree k) (Polynomial.leadingCoeff_ne_zero.mpr hP)) he
    simpa [hermiteTraceMatrix, i, j] using hc
  · rw [trace_adjoinRoot_mk_eq_zero_of_natDegree_eq_zero hp (Nat.eq_zero_of_not_pos h), map_zero,
      trace_adjoinRoot_mk_eq_zero_of_natDegree_eq_zero hP (hd.trans (Nat.eq_zero_of_not_pos h))]

end TraceMatrix

end LeanOMIN
