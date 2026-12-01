import LeanOMIN.Chapter1.HermiteRootInterpolation
import LeanOMIN.Chapter1.HermiteTraceRoots
import LeanOMIN.Chapter1.QuadraticSignatureCompatibility
import LeanOMIN.Chapter1.QuadraticSignatureProduct
import LeanOMIN.Chapter1.SemialgebraicHermiteProjection
import Mathlib.Data.Complex.BigOperators

/-!
# Hermite's signature formula and semialgebraic projection

The weighted trace form is a pullback along evaluation at the distinct
real roots and one root from each nonreal conjugate pair. Interpolation
makes the evaluation map surjective. A real root contributes the sign
of the weight at that root, while a nonreal pair contributes zero.
-/

open Polynomial QuadraticMap
open scoped BigOperators ComplexConjugate Polynomial

namespace LeanOMIN

private noncomputable def rootValueMap (p : ℝ[X]) :
    (Fin p.natDegree → ℝ) →ₗ[ℝ] (↥p.roots.toFinset → ℝ) × (↥(upperRoots p) → ℂ) where
  toFun v := (fun r => ∑ i, v i * r.val ^ i.val, fun z => ∑ i, (v i : ℂ) * z.val ^ i.val)
  map_add' v w := by
    apply Prod.ext <;> funext r <;>
      simp [add_mul, Finset.sum_add_distrib]
  map_smul' a v := by
    apply Prod.ext <;> funext r
    · simp [smul_eq_mul, Finset.mul_sum, mul_assoc]
    · change (∑ i, (↑(a * v i) : ℂ) * r.val ^ i.val) =
        (a : ℂ) * ∑ i, (v i : ℂ) * r.val ^ i.val
      simp [Finset.mul_sum, mul_assoc]

private theorem rootValueMap_surjective (p : ℝ[X]) : Function.Surjective (rootValueMap p) := by
  rintro ⟨u, v⟩
  obtain ⟨c, hc, hc'⟩ := exists_coefficientVector_rootValues p u v
  refine ⟨c, Prod.ext (funext fun r => ?_) (funext hc')⟩
  apply Complex.ofReal_injective
  change ((∑ i, c i * r.val ^ i.val : ℝ) : ℂ) = (u r : ℂ)
  push_cast
  exact hc r

private noncomputable def rootCoordinateForm (p q : ℝ[X]) :
    QuadraticForm ℝ ((↥p.roots.toFinset → ℝ) × (↥(upperRoots p) → ℂ)) :=
  (weightedSumSquares ℝ fun r : ↥p.roots.toFinset => (p.roots.count r.val : ℝ) * q.eval r.val).prod
    (QuadraticMap.pi fun z : ↥(upperRoots p) => complexRealSquareForm
      (2 * (((complexRoots p).filter (fun z => 0 < z.im)).count z.val : ℂ) *
        (q.map Complex.ofRealHom).eval z.val))

private theorem eval_coefficientPolynomial {d : ℕ} (x : Fin d → ℝ) (r : ℝ) :
    (coefficientPolynomial x).eval r = ∑ i, x i * r ^ i.val := by
  simp [coefficientPolynomial, Polynomial.eval_finset_sum]

private theorem eval_map_coefficientPolynomial {d : ℕ} (x : Fin d → ℝ) (z : ℂ) :
    ((coefficientPolynomial x).map Complex.ofRealHom).eval z = ∑ i, (x i : ℂ) * z ^ i.val := by
  simp [coefficientPolynomial, Polynomial.map_sum, Polynomial.eval_finset_sum]

private theorem hermiteTraceMatrix_toQuadraticMap'_eq_comp (p q : ℝ[X]) (hp : p ≠ 0) :
    (hermiteTraceMatrix p q).toQuadraticMap' = (rootCoordinateForm p q).comp (rootValueMap p) := by
  classical
  ext x
  rw [hermiteTraceMatrix_toQuadraticMap'_apply, trace_mk_eq_realPart_sum_complexRoots p _ hp]
  let g := q * coefficientPolynomial x ^ 2
  have hg (z : ℂ) (_hz : z ∈ complexRoots p) :
      (g.map Complex.ofRealHom).eval (conj z) = conj ((g.map Complex.ofRealHom).eval z) := by
    conv_lhs => rw [← map_conj_ofReal_polynomial g]
    exact Polynomial.eval_map_apply _ _
  change ((complexRoots p).map (fun z => (g.map Complex.ofRealHom).eval z)).sum.re = _
  rw [realPart_sum_map_complexRoots p _ hg, Finset.sum_multiset_map_count,
    Finset.sum_multiset_map_count, Complex.re_sum, Finset.mul_sum]
  rw [QuadraticMap.comp_apply, rootCoordinateForm, QuadraticMap.prod_apply,
    QuadraticMap.weightedSumSquares_apply, QuadraticMap.pi_apply]
  change (∑ r ∈ p.roots.toFinset, p.roots.count r • ((g.map Complex.ofRealHom).eval (r : ℂ)).re) + _ = _
  congr 1
  · rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro r _
    have hre : ((g.map Complex.ofRealHom).eval (r.val : ℂ)).re = g.eval r.val := by
      exact congrArg Complex.re (Polynomial.eval_map_apply (p := g) Complex.ofRealHom r.val)
    rw [hre]
    simp only [g, Polynomial.eval_mul, Polynomial.eval_pow, eval_coefficientPolynomial,
      rootValueMap, LinearMap.coe_mk, AddHom.coe_mk, nsmul_eq_mul, smul_eq_mul]
    generalize (∑ i, x i * r.val ^ i.val) = value
    ring
  · change (∑ z ∈ upperRoots p, 2 * ((((complexRoots p).filter (fun z => 0 < z.im)).count z) •
      (g.map Complex.ofRealHom).eval z).re) = _
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro z _
    simp only [g, Polynomial.map_mul, Polynomial.eval_mul,
      eval_map_coefficientPolynomial, rootValueMap, LinearMap.coe_mk,
      AddHom.coe_mk, complexRealSquareForm_apply, nsmul_eq_mul, pow_two]
    rw [← Complex.re_ofReal_mul, ← Complex.ofReal_natCast]
    congr 1
    norm_num
    generalize (∑ i, (x i : ℂ) * z.val ^ i.val) = value
    ring

private theorem sigPos_sub_sigNeg_rootCoordinateForm (p q : ℝ[X]) :
    (sigPos (rootCoordinateForm p q) : ℤ) - sigNeg (rootCoordinateForm p q) = tarskiQuery p q := by
  classical
  rw [rootCoordinateForm, sigPos_prod, sigNeg_prod, sigPos_pi_complexRealSquareForm_eq_sigNeg]
  push_cast
  rw [add_sub_add_right_eq_sub, sigPos_sub_sigNeg_weightedSumSquares]
  unfold tarskiQuery
  calc
    _ = ∑ r : ↥p.roots.toFinset, (SignType.sign (q.eval r.val) : ℤ) := by
      apply Finset.sum_congr rfl
      intro r _
      have hr : 0 < (p.roots.count r.val : ℝ) := by
        exact_mod_cast Multiset.count_pos.mpr (Multiset.mem_toFinset.mp r.property)
      rw [sign_mul, sign_pos hr, one_mul]
    _ = _ := Finset.sum_coe_sort p.roots.toFinset (fun r : ℝ => (SignType.sign (q.eval r) : ℤ))

/-- The signature of the weighted Hermite matrix counts distinct real
roots with the sign of the weight at each root. -/
theorem hermiteTraceMatrix_symmetricSignature (p q : ℝ[X]) (hp : p ≠ 0) :
    (hermiteTraceMatrix p q).symmetricSignature = tarskiQuery p q := by
  have hH : (hermiteTraceMatrix p q).IsHermitian := Matrix.IsHermitian.ext fun i j => by
    simpa only [star_trivial] using (isSymm_hermiteTraceMatrix p q).apply i j
  rw [Matrix.symmetricSignature_eq_quadraticForm hH, hermiteTraceMatrix_toQuadraticMap'_eq_comp p q hp,
    sigPos_comp_eq_of_surjective _ _ (rootValueMap_surjective p),
    sigNeg_comp_eq_of_surjective _ _ (rootValueMap_surjective p)]
  exact sigPos_sub_sigNeg_rootCoordinateForm p q

/-- The Tarski–Seidenberg projection theorem over the reals. -/
theorem IsSemialgebraic.prefixProjection {m n : ℕ} {A : Set (Rn (m + n))}
    (hA : IsSemialgebraic A) : IsSemialgebraic (prefixProjection m n A) :=
  hA.prefixProjection_of_hermiteSignature hermiteTraceMatrix_symmetricSignature

end LeanOMIN
