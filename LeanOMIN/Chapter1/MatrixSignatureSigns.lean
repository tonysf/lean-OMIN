import LeanOMIN.Chapter1.SemialgebraicPolynomialSpecialization
import LeanOMIN.Chapter1.SplitPolynomialSigns
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Semialgebraic level sets of a symmetric matrix signature

The signs of the characteristic coefficients determine both nonzero inertia
counts of a real symmetric matrix. Since those coefficients are polynomial
in the entries, a signature condition is a finite union of polynomial sign
conditions.
-/

open Set
open scoped BigOperators Polynomial

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Number of positive characteristic roots minus the number of negative
characteristic roots, each counted with multiplicity. On real symmetric
matrices this is the usual signature. -/
noncomputable def symmetricSignature (A : Matrix ι ι ℝ) : ℤ :=
  (A.charpoly.roots.countP (0 < ·) : ℤ) - A.charpoly.roots.countP (· < 0)

/-- A split characteristic polynomial computes the signature by its two Descartes variation counts. -/
theorem symmetricSignature_eq_signVariations_of_splits {A : Matrix ι ι ℝ} (hA : A.charpoly.Splits) :
    A.symmetricSignature =
      (A.charpoly.signVariations : ℤ) - (A.charpoly.comp (-Polynomial.X)).signVariations := by
  rw [symmetricSignature, A.charpoly.signVariations_eq_countP_pos_of_splits hA,
    A.charpoly.signVariations_comp_neg_X_eq_countP_neg_of_splits hA]

/-- At fixed size the characteristic coefficient signs through the matrix
dimension determine the signature. -/
theorem symmetricSignature_eq_of_sign_charpoly_coeff_eq_of_splits {A B : Matrix ι ι ℝ}
    (hA : A.charpoly.Splits) (hB : B.charpoly.Splits)
    (hs : ∀ i ≤ Fintype.card ι,
      SignType.sign (A.charpoly.coeff i) = SignType.sign (B.charpoly.coeff i)) :
    A.symmetricSignature = B.symmetricSignature := by
  have hsign (i : ℕ) :
      SignType.sign (A.charpoly.coeff i) = SignType.sign (B.charpoly.coeff i) := by
    by_cases hi : i ≤ Fintype.card ι
    · exact hs _ hi
    · have hlt := lt_of_not_ge hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := A.charpoly) (by simpa using hlt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (p := B.charpoly) (by simpa using hlt)]
  have hdeg : A.charpoly.degree = B.charpoly.degree := by
    simp [Polynomial.degree_eq_natDegree A.charpoly_monic.ne_zero,
      Polynomial.degree_eq_natDegree B.charpoly_monic.ne_zero]
  have hsign' (i : ℕ) :
      SignType.sign ((A.charpoly.comp (-Polynomial.X)).coeff i) =
        SignType.sign ((B.charpoly.comp (-Polynomial.X)).coeff i) := by
    simp only [Polynomial.coeff_comp_neg_X, sign_mul, hsign]
  rw [symmetricSignature_eq_signVariations_of_splits hA, symmetricSignature_eq_signVariations_of_splits hB,
    Polynomial.signVariations_eq_of_sign_coeff_eq hdeg hsign,
    Polynomial.signVariations_eq_of_sign_coeff_eq (by simp [hdeg]) hsign']

/-- Multiplying a matrix by a nonzero scalar scales its characteristic roots. -/
theorem charpoly_smul_eq_scaleRoots (A : Matrix ι ι ℝ) {s : ℝ} (hs : s ≠ 0) :
    (s • A).charpoly = A.charpoly.scaleRoots s := by
  apply Polynomial.funext
  intro x
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, s * t = x := ⟨x / s, by field_simp⟩
  have hm : Matrix.scalar ι (s * t) - s • A = s • (Matrix.scalar ι t - A) := by
    rw [smul_sub]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar_apply, Matrix.smul_apply, h, smul_eq_mul]
  rw [Matrix.eval_charpoly, Polynomial.scaleRoots_eval_mul, Matrix.eval_charpoly,
    hm, Matrix.det_smul, Matrix.charpoly_natDegree_eq_dim]

/-- Positive scaling preserves the characteristic-root signature. -/
theorem symmetricSignature_smul_of_pos (A : Matrix ι ι ℝ) {s : ℝ} (hs : 0 < s) :
    (s • A).symmetricSignature = A.symmetricSignature := by
  rw [symmetricSignature, symmetricSignature, charpoly_smul_eq_scaleRoots A hs.ne',
    A.charpoly.roots_scaleRoots (isUnit_iff_ne_zero.mpr hs.ne')]
  have hneg (x : ℝ) : s * x < 0 ↔ x < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hs : s * x < s * 0 ↔ x < 0)
  simp only [Multiset.countP_eq_card_filter, Multiset.filter_map, Multiset.card_map,
    Function.comp_def, mul_pos_iff_of_pos_left hs, hneg]

end Matrix

namespace LeanOMIN.IsSemialgebraic

/-- Any predicate determined by a finite list of polynomial signs defines
a semialgebraic set. -/
theorem of_sign_invariance {n : ℕ} {ι : Type*} [Finite ι] (ps : ι → MvPolynomial (Fin n) ℝ)
    {A : Set (Rn n)}
    (h : ∀ x y, (∀ i, SignType.sign (MvPolynomial.eval x (ps i)) =
      SignType.sign (MvPolynomial.eval y (ps i))) → (x ∈ A ↔ y ∈ A)) :
    IsSemialgebraic A := by
  classical
  let signs (x : Rn n) := fun i => SignType.sign (MvPolynomial.eval x (ps i))
  let allowed : Set (ι → SignType) := signs '' A
  have he : A = ⋃ s : allowed, {x | signs x = s.val} := by
    ext x
    simp only [mem_iUnion, mem_setOf_eq]
    constructor
    · intro hx
      exact ⟨⟨signs x, mem_image_of_mem signs hx⟩, rfl⟩
    · rintro ⟨s, hx⟩
      obtain ⟨y, hy, heq⟩ := s.property
      exact (h x y (fun i => congrFun (hx.trans heq.symm) i)).mpr hy
  rw [he]
  refine iUnion_finite fun s => ?_
  have eqFiber : {x : Rn n | signs x = s.val} =
      ⋂ i, {x | SignType.sign (MvPolynomial.eval x (ps i)) = s.val i} := by
    ext x
    simp only [mem_setOf_eq, mem_iInter]
    exact ⟨fun hx i => congrFun hx i, funext⟩
  rw [eqFiber]
  exact iInter_finite fun i => sign_eq (ps i) (s.val i)

/-- Fixing the signature of a polynomial-entry matrix whose characteristic polynomial splits
at every parameter defines a semialgebraic set of parameter values. -/
theorem matrix_symmetricSignature_eq_of_splits {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial (Fin n) ℝ))
    (hM : ∀ x : Rn n, (M.map (MvPolynomial.eval x)).charpoly.Splits) (z : ℤ) :
    IsSemialgebraic {x : Rn n | (M.map (MvPolynomial.eval x)).symmetricSignature = z} := by
  apply of_sign_invariance (fun i : Fin (Fintype.card ι + 1) => M.charpoly.coeff i)
  intro x y hxy
  change (M.map (MvPolynomial.eval x)).symmetricSignature = z ↔
    (M.map (MvPolynomial.eval y)).symmetricSignature = z
  rw [Matrix.symmetricSignature_eq_of_sign_charpoly_coeff_eq_of_splits (hM x) (hM y)]
  intro k hk
  rw [Matrix.charpoly_map, Matrix.charpoly_map, Polynomial.coeff_map, Polynomial.coeff_map]
  exact hxy ⟨k, Nat.lt_succ_of_le hk⟩

end LeanOMIN.IsSemialgebraic
