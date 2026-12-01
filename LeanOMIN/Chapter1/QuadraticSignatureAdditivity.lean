import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Signatures of finite sums of real and complex quadratic blocks

A real quadratic form built by a finite coordinatewise sum has additive
inertia. On a complex coordinate the real part of (c z^2) contributes
zero to the difference between positive and negative inertia, because
multiplication by (i) exchanges the form with its negative.
-/

open scoped BigOperators
open QuadraticMap

namespace QuadraticForm

private theorem ncard_sigma_pred {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (p : ∀ i, κ i → Prop) :
    ({ij : Sigma κ | p ij.1 ij.2} : Set (Sigma κ)).ncard =
      ∑ i, ({j | p i j} : Set (κ i)).ncard := by
  classical
  have he : ({ij : Sigma κ | p ij.1 ij.2} : Set (Sigma κ)).toFinite.toFinset =
      Finset.univ.sigma (fun i => ({j | p i j} : Set (κ i)).toFinite.toFinset) := by
    apply Finset.ext
    rintro ⟨i, j⟩
    simp
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), he, Finset.card_sigma]
  exact Finset.sum_congr rfl fun i _ => (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm

private theorem pi_equivalent_weightedSumSquares {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℝ (M i)] [∀ i, FiniteDimensional ℝ (M i)]
    (Q : ∀ i, QuadraticForm ℝ (M i)) :
    ∃ w : ∀ i, Fin (Module.finrank ℝ (M i)) → ℝ,
      (∀ i, Equivalent (Q i) (weightedSumSquares ℝ (w i))) ∧
      Equivalent (pi Q) (weightedSumSquares ℝ
        (fun ij : Σ i, Fin (Module.finrank ℝ (M i)) => w ij.1 ij.2)) := by
  classical
  choose w hw using fun i => (Q i).equivalent_weightedSumSquares
  let e (i : ι) := (hw i).some
  let curry := LinearEquiv.piCurry ℝ (fun i (_ : Fin (Module.finrank ℝ (M i))) => ℝ)
  refine ⟨w, hw, ⟨(IsometryEquiv.pi e).trans ⟨curry.symm, ?_⟩⟩⟩
  intro x
  simp only [weightedSumSquares_apply, pi_apply, Fintype.sum_sigma]
  rfl

/-- Positive inertia is additive over a finite coordinatewise sum. -/
theorem sigPos_pi {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℝ (M i)] [∀ i, FiniteDimensional ℝ (M i)]
    (Q : ∀ i, QuadraticForm ℝ (M i)) :
    sigPos (pi Q) = ∑ i, sigPos (Q i) := by
  obtain ⟨w, hw, he⟩ := pi_equivalent_weightedSumSquares Q
  rw [sigPos_of_equiv_weightedSumSquares he, ncard_sigma_pred (fun i j => 0 < w i j)]
  simp_rw [sigPos_of_equiv_weightedSumSquares (hw _)]

/-- Negative inertia is additive over a finite coordinatewise sum. -/
theorem sigNeg_pi {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℝ (M i)] [∀ i, FiniteDimensional ℝ (M i)]
    (Q : ∀ i, QuadraticForm ℝ (M i)) :
    sigNeg (pi Q) = ∑ i, sigNeg (Q i) := by
  obtain ⟨w, hw, he⟩ := pi_equivalent_weightedSumSquares Q
  rw [sigNeg_of_equiv_weightedSumSquares he, ncard_sigma_pred (fun i j => w i j < 0)]
  simp_rw [sigNeg_of_equiv_weightedSumSquares (hw _)]

end QuadraticForm

namespace LeanOMIN

/-- The real quadratic form (z mapsto operatorname{Re}(c z^2)). -/
noncomputable def complexRealSquareForm (c : ℂ) : QuadraticForm ℝ ℂ :=
  LinearMap.BilinMap.toQuadraticMap
    ((LinearMap.mul ℝ ℂ).compr₂ (Complex.reCLM.toLinearMap.comp (LinearMap.mulLeft ℝ c)))

@[simp]
theorem complexRealSquareForm_apply (c z : ℂ) :
    complexRealSquareForm c z = (c * (z * z)).re := rfl

/-- The real part of a complex square contributes equally to positive and
negative inertia, regardless of the coefficient. -/
theorem complexRealSquareForm_sigPos_eq_sigNeg (c : ℂ) :
    sigPos (complexRealSquareForm c) = sigNeg (complexRealSquareForm c) := by
  let U := Units.mk0 Complex.I Complex.I_ne_zero
  have he : Equivalent (complexRealSquareForm c) (-complexRealSquareForm c) := by
    refine ⟨⟨Units.mulLeftLinearEquiv ℝ ℂ U, fun z => ?_⟩⟩
    change -(c * ((Complex.I * z) * (Complex.I * z))).re = (c * (z * z)).re
    have hh : c * ((Complex.I * z) * (Complex.I * z)) = -(c * (z * z)) := by
      calc
        _ = (Complex.I * Complex.I) * (c * (z * z)) := by ring
        _ = _ := by simp
    rw [hh, Complex.neg_re, neg_neg]
  exact he.sigPos_eq.trans sigPos_neg

end LeanOMIN
