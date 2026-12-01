import LeanOMIN.Chapter1.SemialgebraicSignFormulas

/-!
# Semialgebraic coordinate relations

Polynomial substitution supplies the coordinate relations used by the
semialgebraic model. Metric balls use the product metric on `Rn n`.
-/

open Set

namespace LeanOMIN.IsSemialgebraic

/-- Any selection of coordinates, including repeated coordinates, pulls back semialgebraic sets. -/
theorem preimage_comp {R : Type*} [CommRing R] [LT R] {m n : ℕ} {A : Set (Fin n → R)}
    (hA : IsSemialgebraic A) (σ : Fin n → Fin m) :
    IsSemialgebraic ((fun y : Fin m → R => y ∘ σ) ⁻¹' A) := by
  simpa only [MvPolynomial.eval_X, Function.comp_def] using
    hA.preimage_polynomialMap (fun i => MvPolynomial.X (σ i))

theorem rawProd {m n : ℕ} {A : Set (Rn m)} {B : Set (Rn n)}
    (hA : IsSemialgebraic A) (hB : IsSemialgebraic B) : IsSemialgebraic (rawProdSet m n A B) :=
  hA.prod hB

theorem reindex {m n : ℕ} {A : Set (Rn m)} (hA : IsSemialgebraic A) (e : Fin m ≃ Fin n) :
    IsSemialgebraic (reindexSet e A) :=
  hA.preimage_comp e

private theorem polynomial_eq {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    IsSemialgebraic {x | MvPolynomial.eval x p = MvPolynomial.eval x q} := by
  simpa only [MvPolynomial.eval_sub, sub_eq_zero] using IsSemialgebraic.zero (p - q)

private theorem polynomial_lt {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    IsSemialgebraic {x | MvPolynomial.eval x p < MvPolynomial.eval x q} := by
  simpa only [MvPolynomial.eval_sub, sub_pos] using IsSemialgebraic.positive (q - p)

theorem singleton {n : ℕ} (x : Rn n) : IsSemialgebraic ({x} : Set (Rn n)) := by
  have h : IsSemialgebraic (⋂ i : Fin n, {y : Rn n | y i = x i}) := by
    apply iInter_finite
    intro i
    simpa only [MvPolynomial.eval_X, MvPolynomial.eval_C] using
      polynomial_eq (MvPolynomial.X i) (MvPolynomial.C (x i))
  simpa only [← setOf_forall, ← funext_iff, setOf_eq_eq_singleton] using h

theorem coordinate_lt {n : ℕ} (i : Fin n) (c : ℝ) : IsSemialgebraic {x : Rn n | x i < c} := by
  simpa only [MvPolynomial.eval_X, MvPolynomial.eval_C] using
    polynomial_lt (MvPolynomial.X i) (MvPolynomial.C c)

theorem encoded_lt : IsSemialgebraic (encodeSet (ℝ × ℝ) {p : ℝ × ℝ | p.1 < p.2}) := by
  change IsSemialgebraic {x : Rn 2 | x 0 < x 1}
  simpa only [MvPolynomial.eval_X] using polynomial_lt (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X 1)

theorem realAffine_graph (a c : ℝ) :
    IsSemialgebraic (encodeSet (ℝ × ℝ) (rawGraph (Set.univ : Set ℝ) fun t => a * t + c)) := by
  change IsSemialgebraic {x : Rn 2 | x 0 ∈ (Set.univ : Set ℝ) ∧ x 1 = a * x 0 + c}
  convert polynomial_eq (MvPolynomial.X (1 : Fin 2))
    (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C c) using 1
  ext x
  simp only [mem_setOf_eq, mem_univ, true_and]
  rw [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_C,
    MvPolynomial.eval_X, MvPolynomial.eval_X]

theorem add_graph :
    IsSemialgebraic (encodeSet ((ℝ × ℝ) × ℝ) (rawGraph (Set.univ : Set (ℝ × ℝ)) fun p => p.1 + p.2)) := by
  change IsSemialgebraic {x : Rn 3 | (x 0, x 1) ∈ (Set.univ : Set (ℝ × ℝ)) ∧ x 2 = x 0 + x 1}
  convert polynomial_eq (MvPolynomial.X (2 : Fin 3)) (MvPolynomial.X 0 + MvPolynomial.X 1) using 1
  ext x
  simp only [mem_setOf_eq, mem_univ, true_and]
  rw [MvPolynomial.eval_add, MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_X]

theorem mul_graph :
    IsSemialgebraic (encodeSet ((ℝ × ℝ) × ℝ) (rawGraph (Set.univ : Set (ℝ × ℝ)) fun p => p.1 * p.2)) := by
  change IsSemialgebraic {x : Rn 3 | (x 0, x 1) ∈ (Set.univ : Set (ℝ × ℝ)) ∧ x 2 = x 0 * x 1}
  convert polynomial_eq (MvPolynomial.X (2 : Fin 3)) (MvPolynomial.X 0 * MvPolynomial.X 1) using 1
  ext x
  simp only [mem_setOf_eq, mem_univ, true_and]
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_X]

private theorem dist_lt_eval {m n : ℕ} (b : Rn n) (σ : Fin n → Fin m)
    (r : MvPolynomial (Fin m) ℝ) :
    IsSemialgebraic {x : Rn m | dist (x ∘ σ) b < MvPolynomial.eval x r} := by
  have hcoord (i : Fin n) : IsSemialgebraic {x : Rn m | |x (σ i) - b i| < MvPolynomial.eval x r} := by
    let p : MvPolynomial (Fin m) ℝ := MvPolynomial.X (σ i) - MvPolynomial.C (b i)
    have h := (polynomial_lt (-r) p).inter (polynomial_lt p r)
    simpa only [p, abs_lt, MvPolynomial.eval_neg, MvPolynomial.eval_sub, MvPolynomial.eval_X,
      MvPolynomial.eval_C, ← setOf_and] using h
  have h : IsSemialgebraic ({x | 0 < MvPolynomial.eval x r} ∩
      ⋂ i : Fin n, {x : Rn m | |x (σ i) - b i| < MvPolynomial.eval x r}) :=
    (IsSemialgebraic.positive r).inter (iInter_finite hcoord)
  convert h using 1
  ext x
  simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
  constructor
  · intro hx
    have hr := dist_nonneg.trans_lt hx
    exact ⟨hr, fun i => by simpa only [Real.dist_eq] using (dist_pi_lt_iff hr).mp hx i⟩
  · rintro ⟨hr, hdist⟩
    exact (dist_pi_lt_iff hr).mpr fun i => by simpa only [Real.dist_eq] using hdist i

theorem ball {n : ℕ} (b : Rn n) (r : ℝ) : IsSemialgebraic {x : Rn n | dist x b < r} := by
  simpa only [Function.comp_id, MvPolynomial.eval_C] using dist_lt_eval b id (MvPolynomial.C r)

theorem metricTube {n : ℕ} (b : Rn n) :
    IsSemialgebraic (encodeSet (ℝ × Rn n) {p : ℝ × Rn n | dist p.2 b < p.1}) := by
  change IsSemialgebraic {x : Rn (1 + n) | dist (x ∘ Fin.natAdd 1) b < x (Fin.castAdd n 0)}
  simpa only [MvPolynomial.eval_X] using dist_lt_eval b (Fin.natAdd 1) (MvPolynomial.X (Fin.castAdd n 0))

private theorem scalar_Iio (a : ℝ) : IsSemialgebraic (encodeSet ℝ (Iio a)) :=
  coordinate_lt (0 : Fin 1) a

theorem scalar_Ioi (a : ℝ) : IsSemialgebraic (encodeSet ℝ (Ioi a)) := by
  change IsSemialgebraic {x : Rn 1 | a < x 0}
  simpa only [MvPolynomial.eval_X, MvPolynomial.eval_C] using
    polynomial_lt (MvPolynomial.C a) (MvPolynomial.X (0 : Fin 1))

theorem scalar_Ioo (a b : ℝ) : IsSemialgebraic (encodeSet ℝ (Ioo a b)) :=
  (scalar_Ioi a).inter (scalar_Iio b)

theorem scalar_Icc (a b : ℝ) : IsSemialgebraic (encodeSet ℝ (Icc a b)) := by
  convert (scalar_Iio a).compl.inter (scalar_Ioi b).compl using 1
  ext x
  change (a ≤ x 0 ∧ x 0 ≤ b) ↔ ¬x 0 < a ∧ ¬b < x 0
  simp only [not_lt]

theorem scalar_Ico (a b : ℝ) : IsSemialgebraic (encodeSet ℝ (Ico a b)) := by
  convert (scalar_Iio a).compl.inter (scalar_Iio b) using 1
  ext x
  change (a ≤ x 0 ∧ x 0 < b) ↔ ¬x 0 < a ∧ x 0 < b
  simp only [not_lt]

end LeanOMIN.IsSemialgebraic
