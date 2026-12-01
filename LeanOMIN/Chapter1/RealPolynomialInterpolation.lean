import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Real polynomial interpolation at complex nodes

When the nodes are closed under conjugation and their values respect
conjugation, the Lagrange interpolant has real coefficients.
-/

open Polynomial
open scoped BigOperators ComplexConjugate

namespace LeanOMIN

/-- Interpolate prescribed conjugation-compatible complex values by a real
polynomial of degree below the number of nodes. -/
theorem exists_real_polynomial_interpolation (s : Finset ℂ) (w : ℂ → ℂ)
    (hClosed : ∀ z ∈ s, conj z ∈ s)
    (hValues : ∀ z ∈ s, w (conj z) = conj (w z)) :
    ∃ q : Polynomial ℝ, q.degree < (s.card : WithBot ℕ) ∧
      ∀ z ∈ s, (q.map Complex.ofRealHom).eval z = w z := by
  let f : Polynomial ℂ := Lagrange.interpolate s id w
  have hId : Set.InjOn (id : ℂ → ℂ) (s : Set ℂ) := Function.injective_id.injOn
  have hDegree : f.degree < (s.card : WithBot ℕ) := Lagrange.degree_interpolate_lt _ hId
  have hEval (z : ℂ) (hz : z ∈ s) : f.eval z = w z :=
    Lagrange.eval_interpolate_at_node w hId hz
  have hFixed : f.map conj = f := by
    refine Polynomial.eq_of_degrees_lt_of_eval_finset_eq s ?_ hDegree ?_
    · simpa only [Polynomial.degree_map] using hDegree
    · intro z hz
      calc
        (f.map conj).eval z = conj (f.eval (conj z)) := by
          simpa using Polynomial.eval_map_apply (p := f) conj (conj z)
        _ = conj (w (conj z)) := by rw [hEval _ (hClosed z hz)]
        _ = w z := by rw [hValues z hz]; simp
        _ = f.eval z := (hEval z hz).symm
  have hLift : f ∈ Polynomial.lifts Complex.ofRealHom := by
    apply (Polynomial.lifts_iff_coeff_lifts f).mpr
    intro n
    have hc : conj (f.coeff n) = f.coeff n := by
      simpa only [Polynomial.coeff_map] using
        congrArg (fun p : Polynomial ℂ => p.coeff n) hFixed
    exact ⟨(f.coeff n).re, Complex.conj_eq_iff_re.mp hc⟩
  obtain ⟨q, hq, hqDegree⟩ := Polynomial.exists_degree_eq_of_mem_lifts hLift
  exact ⟨q, hqDegree ▸ hDegree, fun z hz => hq.symm ▸ hEval z hz⟩

/-- Real coefficient vectors of a fixed length suffice for interpolation
when the number of nodes is at most that length. -/
theorem exists_real_coefficient_interpolation (s : Finset ℂ) (w : ℂ → ℂ) {n : ℕ}
    (hCard : s.card ≤ n)
    (hClosed : ∀ z ∈ s, conj z ∈ s)
    (hValues : ∀ z ∈ s, w (conj z) = conj (w z)) :
    ∃ c : Fin n → ℝ, ∀ z ∈ s, (∑ i : Fin n, (c i : ℂ) * z ^ (i : ℕ)) = w z := by
  by_cases hs : s.Nonempty
  · obtain ⟨q, hqDegree, hq⟩ := exists_real_polynomial_interpolation s w hClosed hValues
    let p := q.map Complex.ofRealHom
    have hn : 0 < n := (Finset.card_pos.mpr hs).trans_le hCard
    have hDegree : p.natDegree < n := by
      by_cases hp : p = 0
      · simpa only [hp, Polynomial.natDegree_zero] using hn
      · apply (Polynomial.natDegree_lt_iff_degree_lt hp).mpr
        simpa only [p, Polynomial.degree_map] using hqDegree.trans_le (WithBot.coe_le_coe.mpr hCard)
    refine ⟨fun i => q.coeff i, fun z hz => ?_⟩
    have he : p.eval z = ∑ i : Fin n, (q.coeff i : ℂ) * z ^ (i : ℕ) := by
      rw [Polynomial.eval_eq_sum_range' hDegree]
      simp only [p, Polynomial.coeff_map, Complex.ofRealHom_eq_coe]
      exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => (q.coeff i : ℂ) * z ^ i) n).symm
    exact he.symm.trans (hq z hz)
  · exact ⟨0, fun z hz => (hs ⟨z, hz⟩).elim⟩

end LeanOMIN
