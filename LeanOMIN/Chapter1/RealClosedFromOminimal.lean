import LeanOMIN.Chapter1.OddPolynomialSigns
import LeanOMIN.Chapter1.PolynomialIntermediateValue
import Mathlib.FieldTheory.IsRealClosed.Basic

/-!
# Real closedness from one-dimensional o-minimality

An ordered-field expansion has the sign-cut decompositions below because
polynomial inequalities and intervals are definable. Those decompositions
alone imply that the field is real closed.
-/

open Set Polynomial

namespace LeanOMIN

/-- Coste, Exercise 1.9. The one-dimensional o-minimal axiom for bounded
polynomial sign sets already forces an ordered field to be real closed. -/
theorem isRealClosed_of_polynomialSignCuts {F : Type*}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F] [TopologicalSpace F] [OrderTopology F]
    (hCut : ∀ (P : Polynomial F) (a b : F),
      IsFiniteUnionOfIntervalsAndPoints {x ∈ Icc a b | P.eval x < 0}) :
    IsRealClosed F := by
  have ivt (P : Polynomial F) {a b : F} (hab : a ≤ b) (ha : P.eval a < 0) (hb : 0 < P.eval b) :
      ∃ z, P.IsRoot z := by
    obtain ⟨z, _, hz⟩ := exists_eq_zero_of_continuous_of_finite_sublevel
      P.continuous hab ha hb (hCut P a b)
    exact ⟨z, hz⟩
  apply IsRealClosed.of_linearOrderedField
  · intro x hx
    rcases eq_or_lt_of_le hx with hZero | hPos
    · exact ⟨0, by simp [← hZero]⟩
    let P : Polynomial F := X ^ 2 - C x
    have hNeg : P.eval 0 < 0 := by
      simpa [P] using neg_neg_of_pos hPos
    have hPos' : 0 < P.eval (x + 1) := by
      simp only [P, eval_sub, eval_pow, eval_X, eval_C]
      nlinarith [sq_nonneg x]
    obtain ⟨z, hz⟩ := ivt P (by linarith) hNeg hPos'
    change P.eval z = 0 at hz
    refine ⟨z, ?_⟩
    have he : z * z - x = 0 := by simpa [P, pow_two] using hz
    exact (sub_eq_zero.mp he).symm
  · intro P hOdd
    obtain ⟨a, b, ha, hb⟩ := P.exists_eval_neg_pos_of_odd_natDegree hOdd
    rcases le_total a b with hab | hba
    · exact ivt P hab ha hb
    · have hbn : (-P).eval b < 0 := by simpa only [eval_neg] using neg_neg_of_pos hb
      have hap : 0 < (-P).eval a := by simpa only [eval_neg] using neg_pos_of_neg ha
      obtain ⟨z, hz⟩ := ivt (-P) hba hbn hap
      change (-P).eval z = 0 at hz
      exact ⟨z, by simpa only [eval_neg, neg_eq_zero] using hz⟩

end LeanOMIN
