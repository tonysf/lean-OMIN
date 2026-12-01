import LeanOMIN.Chapter1.MatrixSignatureSigns
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Comparing quadratic-form and spectral signatures

The matrix signature agrees with Sylvester inertia for the associated
quadratic form.
-/

open Matrix Set Function
open scoped BigOperators Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem toQuadraticMap'_apply_real (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    A.toQuadraticMap' x = x ⬝ᵥ A *ᵥ x := by
  exact Matrix.toLinearMap₂'_apply' _ _ _

private theorem toQuadraticMap'_diagonal_real (w : ι → ℝ) :
    (Matrix.diagonal w).toQuadraticMap' = QuadraticMap.weightedSumSquares ℝ w := by
  ext x
  rw [toQuadraticMap'_apply_real, QuadraticMap.weightedSumSquares_apply]
  simp only [Matrix.mulVec_diagonal, dotProduct, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- An orthonormal eigenbasis identifies the quadratic form of a symmetric
matrix with the diagonal form weighted by its eigenvalues. -/
theorem toQuadraticMap'_equivalent_eigenvalues {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A.toQuadraticMap'.Equivalent (QuadraticMap.weightedSumSquares ℝ hA.eigenvalues) := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  have hunit : U * Uᵀ = 1 := by
    simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hunit' : Uᵀ * U = 1 := by
    simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  let e : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) := LinearEquiv.ofLinear Uᵀ.mulVecLin U.mulVecLin
    (by
      apply LinearMap.ext
      intro v
      change Uᵀ *ᵥ (U *ᵥ v) = v
      rw [mulVec_mulVec, hunit', one_mulVec])
    (by
      apply LinearMap.ext
      intro v
      change U *ᵥ (Uᵀ *ᵥ v) = v
      rw [mulVec_mulVec, hunit, one_mulVec])
  refine ⟨⟨e, fun x => ?_⟩⟩
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hA.spectral_theorem
  change (QuadraticMap.weightedSumSquares ℝ hA.eigenvalues) (Uᵀ *ᵥ x) = A.toQuadraticMap' x
  rw [← toQuadraticMap'_diagonal_real, toQuadraticMap'_apply_real, toQuadraticMap'_apply_real]
  conv_lhs =>
    lhs
    rw [← vecMul_transpose, transpose_transpose]
  rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  exact congrArg (fun M => x ⬝ᵥ M *ᵥ x) hspec.symm

/-- Matrix signature computed from Sylvester inertia counts. -/
theorem symmetricSignature_eq_quadraticForm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A.symmetricSignature = (sigPos A.toQuadraticMap' : ℤ) - sigNeg A.toQuadraticMap' := by
  have he := toQuadraticMap'_equivalent_eigenvalues hA
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares he,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares he]
  have hcount (p : ℝ → Prop) [DecidablePred p] :
      A.charpoly.roots.countP p = ({i | p (hA.eigenvalues i)} : Set ι).ncard := by
    classical
    rw [hA.roots_charpoly_eq_eigenvalues, Multiset.countP_map, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    change (Finset.univ.filter (fun i => p (hA.eigenvalues i))).card = _
    congr 1
    ext i
    simp
  rw [symmetricSignature, hcount, hcount]

end Matrix

namespace LeanOMIN.IsSemialgebraic

/-- Fixing the signature of a symmetric matrix with polynomial entries
defines a semialgebraic set of parameter values. -/
theorem matrix_symmetricSignature_eq {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial (Fin n) ℝ))
    (hM : ∀ x : Rn n, (M.map (MvPolynomial.eval x)).IsHermitian) (z : ℤ) :
    IsSemialgebraic {x : Rn n | (M.map (MvPolynomial.eval x)).symmetricSignature = z} :=
  matrix_symmetricSignature_eq_of_splits M (fun x => (hM x).splits_charpoly) z

end LeanOMIN.IsSemialgebraic
