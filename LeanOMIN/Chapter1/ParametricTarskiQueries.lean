import LeanOMIN.Chapter1.SemialgebraicSignFormulas
import LeanOMIN.Chapter1.TarskiQueries
import Mathlib.Data.Int.Interval

/-!
# Parametric signed queries

The signed queries used to test a sign pattern have a common finite range
bounded by the sampling polynomial's degree. Semialgebraicity of their
fibers therefore suffices for semialgebraicity of root sign realizability.
-/

open Set
open scoped BigOperators Polynomial

namespace LeanOMIN

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {m : ℕ}

omit [IsStrictOrderedRing R] in
private theorem isSemialgebraic_finite_table {ι β : Type*} [Finite ι] [Finite β]
    {D : Set (Fin m → R)} (hD : IsSemialgebraic D)
    (f : (Fin m → R) → ι → β) (accept : (ι → β) → Prop)
    (hFiber : ∀ i value, IsSemialgebraic {x ∈ D | f x i = value}) :
    IsSemialgebraic {x ∈ D | accept (f x)} := by
  classical
  by_cases hempty : IsEmpty ι
  · have hEq : f = fun _ => fun i => hempty.elim i := by
      funext x i
      exact hempty.elim i
    by_cases h : accept (fun i => hempty.elim i)
    · simpa only [hEq, h, and_true, setOf_mem_eq] using hD
    · simpa only [hEq, h, and_false, setOf_false, compl_univ] using
        (IsSemialgebraic.univ (R := R) (n := m)).compl
  · let Q := {v : ι → β // accept v}
    obtain ⟨i₀⟩ := not_isEmpty_iff.mp hempty
    have hSet : {x ∈ D | accept (f x)} = ⋃ v : Q, ⋂ i, {x ∈ D | f x i = v.val i} := by
      ext x
      simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
      constructor
      · rintro ⟨hx, h⟩
        exact ⟨⟨f x, h⟩, fun _ => ⟨hx, rfl⟩⟩
      · rintro ⟨v, h⟩
        exact ⟨(h i₀).1, (funext fun i => (h i).2).symm ▸ v.property⟩
    rw [hSet]
    exact IsSemialgebraic.iUnion_finite fun v => IsSemialgebraic.iInter_finite fun i => hFiber i (v.val i)

/-- On a domain where the sampling polynomial is nonzero, semialgebraic
fibers of its signed queries give semialgebraic root sign conditions. -/
theorem IsSemialgebraic.exists_root_signPattern_of_tarskiQuery_fibers
    {D : Set (Fin m → R)} (hD : IsSemialgebraic D) {k : ℕ}
    (p : Polynomial (MvPolynomial (Fin m) R))
    (q : Fin k → Polynomial (MvPolynomial (Fin m) R)) (t : Fin k → SignType)
    (hp : ∀ x ∈ D, p.map (MvPolynomial.eval x) ≠ 0)
    (hQuery : ∀ (w : Polynomial (MvPolynomial (Fin m) R)) (a : ℤ),
      IsSemialgebraic {x ∈ D | tarskiQuery (p.map (MvPolynomial.eval x))
        (w.map (MvPolynomial.eval x)) = a}) :
    IsSemialgebraic {x ∈ D | ∃ y : R, (p.map (MvPolynomial.eval x)).IsRoot y ∧
      ∀ i, SignType.sign (((q i).map (MvPolynomial.eval x)).eval y) = t i} := by
  classical
  let indicator := signPatternIndicator t
  let J := ↥indicator.support
  let interval := Finset.Icc (-(p.natDegree : ℤ)) (p.natDegree : ℤ)
  let weight (d : J) := ∏ i, q i ^ d.val i
  let value (x : Fin m → R) (d : J) :=
    tarskiQuery (p.map (MvPolynomial.eval x)) ((weight d).map (MvPolynomial.eval x))
  have hBound (x : Fin m → R) (d : J) : value x d ∈ interval := by
    have hDegree : ((p.map (MvPolynomial.eval x)).natDegree : ℤ) ≤ p.natDegree := by
      exact_mod_cast Polynomial.natDegree_map_le
    obtain ⟨hlo, hhi⟩ := tarskiQuery_bounds (p.map (MvPolynomial.eval x))
      ((weight d).map (MvPolynomial.eval x))
    exact Finset.mem_Icc.mpr ⟨(neg_le_neg hDegree).trans hlo, hhi.trans hDegree⟩
  let row (x : Fin m → R) (d : J) : ↥interval := ⟨value x d, hBound x d⟩
  let accept (v : J → ↥interval) : Prop :=
    0 < ∑ d ∈ indicator.support.attach, indicator.coeff d.val * (v d).val
  have hFiber (d : J) (a : ↥interval) : IsSemialgebraic {x ∈ D | row x d = a} := by
    have h : {x ∈ D | row x d = a} = {x ∈ D | value x d = a.val} := by
      ext x
      simp only [mem_setOf_eq, ← Subtype.val_inj]
      rfl
    rw [h]
    exact hQuery (weight d) a.val
  have hEq : {x ∈ D | ∃ y : R, (p.map (MvPolynomial.eval x)).IsRoot y ∧
      ∀ i, SignType.sign (((q i).map (MvPolynomial.eval x)).eval y) = t i} =
      {x ∈ D | accept (row x)} := by
    ext x
    simp only [mem_setOf_eq]
    refine and_congr_right fun hx => ?_
    rw [exists_root_signPattern_iff_queries_pos (hp x hx)]
    change 0 < (∑ d ∈ indicator.support, indicator.coeff d *
      tarskiQuery (p.map (MvPolynomial.eval x)) (∏ i, (q i).map (MvPolynomial.eval x) ^ d i)) ↔
      0 < ∑ d ∈ indicator.support.attach, indicator.coeff d.val * value x d
    simp only [value, weight, Polynomial.map_prod, Polynomial.map_pow]
    let f (d : Fin k →₀ ℕ) := indicator.coeff d *
      tarskiQuery (p.map (MvPolynomial.eval x)) (∏ i, (q i).map (MvPolynomial.eval x) ^ d i)
    exact congrArg (fun z : ℤ => 0 < z) (Finset.sum_attach indicator.support f).symm |>.to_iff
  rw [hEq]
  exact isSemialgebraic_finite_table hD row accept hFiber

end LeanOMIN
