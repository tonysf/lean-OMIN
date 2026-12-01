import LeanOMIN.Chapter1.QuadraticFormSignaturePullback
import LeanOMIN.Chapter1.QuadraticSignatureAdditivity
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Signatures of orthogonal products

Positive and negative inertia add over an orthogonal product. A real diagonal
block contributes the signs of its weights. Blocks obtained by taking the real
part of a complex square have equal positive and negative inertia.
-/

open QuadraticMap
open scoped BigOperators

namespace LeanOMIN

section Product

variable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁] [FiniteDimensional ℝ M₁]
  [AddCommGroup M₂] [Module ℝ M₂] [FiniteDimensional ℝ M₂]

/-- Positive inertia is additive over an orthogonal product. -/
theorem sigPos_prod (Q₁ : QuadraticForm ℝ M₁) (Q₂ : QuadraticForm ℝ M₂) :
    sigPos (Q₁.prod Q₂) = sigPos Q₁ + sigPos Q₂ := by
  let π₁ := LinearMap.fst ℝ M₁ M₂
  let π₂ := LinearMap.snd ℝ M₁ M₂
  let P : Bool → QuadraticForm ℝ (M₁ × M₂) := fun b => cond b (Q₁.comp π₁) (Q₂.comp π₂)
  let g : (Bool → M₁ × M₂) →ₗ[ℝ] M₁ × M₂ :=
    (π₁.comp (LinearMap.proj true)).prod (π₂.comp (LinearMap.proj false))
  have hg : Function.Surjective g := fun y => ⟨fun _ => y, rfl⟩
  have hP : (Q₁.prod Q₂).comp g = QuadraticMap.pi P := by
    ext f
    simp [g, P, π₁, π₂]
  rw [← sigPos_comp_eq_of_surjective (Q₁.prod Q₂) g hg, hP, QuadraticForm.sigPos_pi,
    Fintype.sum_bool]
  exact congrArg₂ (· + ·) (sigPos_comp_eq_of_surjective Q₁ π₁ fun x => ⟨(x, 0), rfl⟩)
    (sigPos_comp_eq_of_surjective Q₂ π₂ fun y => ⟨(0, y), rfl⟩)

/-- Negative inertia is additive over an orthogonal product. -/
theorem sigNeg_prod (Q₁ : QuadraticForm ℝ M₁) (Q₂ : QuadraticForm ℝ M₂) :
    sigNeg (Q₁.prod Q₂) = sigNeg Q₁ + sigNeg Q₂ := by
  have h : -(Q₁.prod Q₂) = (-Q₁).prod (-Q₂) := by
    ext x
    simp [add_comm]
  rw [← sigPos_neg, h, sigPos_prod, sigPos_neg, sigPos_neg]

end Product

/-- A diagonal form has signature equal to the sum of the signs of its weights. -/
theorem sigPos_sub_sigNeg_weightedSumSquares {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    (sigPos (weightedSumSquares ℝ w) : ℤ) - sigNeg (weightedSumSquares ℝ w) =
      ∑ i, (SignType.sign (w i) : ℤ) := by
  classical
  have he : (weightedSumSquares ℝ w).Equivalent (weightedSumSquares ℝ w) := .refl _
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares he,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares he,
    Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.toFinset_setOf,
    Set.toFinset_setOf, Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (w i) 0 with h | h | h
  · simp [h, h.not_gt, sign_neg h]
  · simp [h]
  · simp [h, h.not_gt, sign_pos h]

/-- Blocks `w ↦ Re (c w²)` contribute zero signature. -/
theorem sigPos_pi_complexRealSquareForm_eq_sigNeg {ι : Type*} [Fintype ι] (c : ι → ℂ) :
    sigPos (QuadraticMap.pi fun i => complexRealSquareForm (c i)) =
      sigNeg (QuadraticMap.pi fun i => complexRealSquareForm (c i)) := by
  rw [QuadraticForm.sigPos_pi, QuadraticForm.sigNeg_pi]
  exact Finset.sum_congr rfl fun i _ => complexRealSquareForm_sigPos_eq_sigNeg (c i)

end LeanOMIN
