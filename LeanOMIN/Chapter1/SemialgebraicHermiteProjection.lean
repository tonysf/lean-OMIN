import LeanOMIN.Chapter1.HermiteMatrixCoefficients
import LeanOMIN.Chapter1.MatrixSignatureSigns
import LeanOMIN.Chapter1.SemialgebraicProjectionReduction
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Reduction of projection to the Hermite signature formula

On each natural-degree stratum, signed root queries are level sets of
the signature of a polynomial-entry matrix, provided the weighted trace
form computes the signed root query. A positive scaling removes all
denominators without changing the signature.
-/

open Set
open scoped Polynomial

namespace LeanOMIN

/-- A pointwise Hermite signature formula gives parameterwise
semialgebraicity of every signed query fiber. -/
theorem semialgebraicTarskiQueryFibers_of_hermiteSignature
    (hHermite : ∀ (p q : ℝ[X]), p ≠ 0 →
      (hermiteTraceMatrix p q).symmetricSignature = tarskiQuery p q)
    (m : ℕ) : SemialgebraicTarskiQueryFibers m := by
  intro D hD p q hp a
  classical
  let M (d : ℕ) := scaledHermiteMatrix p q d q.natDegree
  have hM (d : ℕ) (x : Rn m) : (M d |>.map (MvPolynomial.eval x)).charpoly.Splits := by
    rw [show M d = scaledHermiteMatrix p q d q.natDegree from rfl, map_scaledHermiteMatrix]
    let A := scaledHermiteMatrix (p.map (MvPolynomial.eval x)) (q.map (MvPolynomial.eval x)) d q.natDegree
    have hA : A.IsHermitian := Matrix.IsHermitian.ext fun i j => by
      have h := isSymm_scaledHermiteMatrix (p.map (MvPolynomial.eval x))
        (q.map (MvPolynomial.eval x)) d q.natDegree
      simpa only [star_trivial] using h.apply i j
    exact hA.splits_charpoly
  let S (d : ℕ) := {x : Rn m | (p.map (MvPolynomial.eval x)).natDegree = d}
  let H (d : ℕ) := {x : Rn m | ((M d).map (MvPolynomial.eval x)).symmetricSignature = a}
  have hEvaluate (x : Rn m) (hx : x ∈ D) :
      ((M (p.map (MvPolynomial.eval x)).natDegree).map (MvPolynomial.eval x)).symmetricSignature =
        tarskiQuery (p.map (MvPolynomial.eval x)) (q.map (MvPolynomial.eval x)) := by
    let P := p.map (MvPolynomial.eval x)
    let Q := q.map (MvPolynomial.eval x)
    change ((scaledHermiteMatrix p q P.natDegree q.natDegree).map _).symmetricSignature = tarskiQuery P Q
    rw [map_scaledHermiteMatrix, scaledHermiteMatrix_eq_smul_trace P Q (hp x hx) Polynomial.natDegree_map_le,
      Matrix.symmetricSignature_smul_of_pos, hHermite P Q (hp x hx)]
    rw [hermiteScalingExponent, pow_mul]
    exact pow_pos (sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hp x hx))) _
  have hSet : {x ∈ D | tarskiQuery (p.map (MvPolynomial.eval x)) (q.map (MvPolynomial.eval x)) = a} =
      ⋃ i : Fin (p.natDegree + 1), D ∩ S i ∩ H i := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, S, H]
    constructor
    · rintro ⟨hx, hq⟩
      let i : Fin (p.natDegree + 1) := ⟨(p.map (MvPolynomial.eval x)).natDegree,
        Nat.lt_succ_of_le Polynomial.natDegree_map_le⟩
      exact ⟨i, ⟨hx, rfl⟩, (hEvaluate x hx).trans hq⟩
    · rintro ⟨i, ⟨hx, hi⟩, ha⟩
      exact ⟨hx, (hEvaluate x hx).symm.trans (hi.symm ▸ ha)⟩
  rw [hSet]
  exact IsSemialgebraic.iUnion_finite fun i =>
    (hD.inter (IsSemialgebraic.specialization_natDegree_eq p i)).inter
      (IsSemialgebraic.matrix_symmetricSignature_eq_of_splits (M i) (hM i) a)

/-- The pointwise Hermite signature formula implies semialgebraic
projection along every final coordinate block. -/
theorem IsSemialgebraic.prefixProjection_of_hermiteSignature
    (hHermite : ∀ (p q : ℝ[X]), p ≠ 0 →
      (hermiteTraceMatrix p q).symmetricSignature = tarskiQuery p q)
    {m n : ℕ} {A : Set (Rn (m + n))} (hA : IsSemialgebraic A) :
    IsSemialgebraic (prefixProjection m n A) :=
  hA.prefixProjection_of_tarskiQueryFibers (semialgebraicTarskiQueryFibers_of_hermiteSignature hHermite)

end LeanOMIN
