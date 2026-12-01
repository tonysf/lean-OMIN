import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real closedness of the real numbers

The odd-degree root property follows from the limiting signs of a polynomial
and the intermediate value theorem.
-/

open Filter Set Polynomial

namespace LeanOMIN

private theorem polynomial_exists_isRoot_of_odd_natDegree_of_leadingCoeff_nonneg
    (p : Polynomial ℝ) (hp : Odd p.natDegree) (hLead : 0 ≤ p.leadingCoeff) :
    ∃ x : ℝ, p.IsRoot x := by
  have hNat : 0 < p.natDegree := hp.pos
  have hDegree : 0 < p.degree := natDegree_pos_iff_degree_pos.mp hNat
  let q := p.comp (-(X : Polynomial ℝ))
  have hqNat : q.natDegree = p.natDegree := by simp [q, natDegree_comp]
  have hqDegree : 0 < q.degree := natDegree_pos_iff_degree_pos.mp (hqNat ▸ hNat)
  have hqLead : q.leadingCoeff = -p.leadingCoeff := by
    simp [q, leadingCoeff_comp, hp.neg_one_pow]
  obtain ⟨t, ht, hpt⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and
      ((p.tendsto_atTop_of_leadingCoeff_nonneg hDegree hLead).eventually
        (eventually_ge_atTop (0 : ℝ)))).exists
  obtain ⟨s, hs, hqs⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and
      ((q.tendsto_atBot_of_leadingCoeff_nonpos hqDegree (hqLead ▸ neg_nonpos.mpr hLead)).eventually
        (eventually_le_atBot (0 : ℝ)))).exists
  have hps : p.eval (-s) ≤ 0 := by simpa [q, eval_comp] using hqs
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc
    ((neg_nonpos.mpr hs).trans ht) p.continuousOn ⟨hps, hpt⟩
  exact ⟨x, hx⟩

/-- Every real polynomial of odd degree has a real root. -/
theorem real_polynomial_exists_isRoot_of_odd_natDegree (p : Polynomial ℝ)
    (hp : Odd p.natDegree) : ∃ x : ℝ, p.IsRoot x := by
  rcases le_total 0 p.leadingCoeff with h | h
  · exact polynomial_exists_isRoot_of_odd_natDegree_of_leadingCoeff_nonneg p hp h
  · obtain ⟨x, hx⟩ := polynomial_exists_isRoot_of_odd_natDegree_of_leadingCoeff_nonneg
      (-p) (by simpa using hp) (by simpa using neg_nonneg.mpr h)
    exact ⟨x, by simpa [IsRoot, eval_neg] using hx⟩

/-- The order on the real numbers makes them a real closed field. -/
theorem real_isRealClosed : IsRealClosed ℝ :=
  IsRealClosed.of_linearOrderedField
    (fun hx => ⟨Real.sqrt _, (Real.mul_self_sqrt hx).symm⟩)
    (fun hp => real_polynomial_exists_isRoot_of_odd_natDegree _ hp)

end LeanOMIN
