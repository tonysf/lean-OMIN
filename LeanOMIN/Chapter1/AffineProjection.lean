import LeanOMIN.Chapter1.QuadraticProjection
import LeanOMIN.Chapter5.RealClosedReal
import Mathlib.Data.Finset.Max

/-!
# Projection of affine sign conditions

When the coordinate being eliminated occurs affinely, the existential
condition is a finite list of polynomial sign conditions on the remaining
coordinates. The coefficients may be polynomials, and a nonzero affine equality fixes
the value of the eliminated coordinate.
-/

open Set

namespace LeanOMIN

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem exists_strict_between_finite {ι κ : Type*} [Finite ι] [Finite κ]
    (l : ι → R) (u : κ → R) (h : ∀ i j, l i < u j) :
    ∃ y, (∀ i, l i < y) ∧ ∀ j, y < u j := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  letI : Fintype κ := Fintype.ofFinite κ
  rcases isEmpty_or_nonempty ι with hι | hι
  · rcases isEmpty_or_nonempty κ with hκ | hκ
    · exact ⟨0, hι.elim, hκ.elim⟩
    · obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ u ⟨hκ.some, Finset.mem_univ _⟩
      exact ⟨u j - 1, hι.elim, fun k => (sub_lt_self _ one_pos).trans_le (hj k (Finset.mem_univ _))⟩
  · obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ l ⟨hι.some, Finset.mem_univ _⟩
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · exact ⟨l i + 1, fun k => (hi k (Finset.mem_univ _)).trans_lt (lt_add_one _), hκ.elim⟩
    · obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ u ⟨hκ.some, Finset.mem_univ _⟩
      obtain ⟨y, hiy, hyj⟩ := exists_between (h i j)
      exact ⟨y, fun k => (hi k (Finset.mem_univ _)).trans_lt hiy,
        fun k => hyj.trans_le (hj k (Finset.mem_univ _))⟩

private theorem affine_bounds_compatible {a b c d : R} (ha : 0 < a) (hc : c < 0) :
    -b / a < -d / c ↔ b * c < d * a := by
  rw [div_lt_iff₀ ha, div_mul_eq_mul_div, lt_div_iff_of_neg hc]
  simp only [neg_mul, neg_lt_neg_iff]

/-- Eliminate one variable from a finite system of strict affine
inequalities. The zero-coefficient constraints and every lower-versus-upper
comparison involve only the coefficients. -/
theorem exists_strict_affine_iff {ι : Type*} [Finite ι] (a b : ι → R) :
    (∃ y : R, ∀ i, 0 < a i * y + b i) ↔
      (∀ i, a i = 0 → 0 < b i) ∧
        ∀ i j, 0 < a i → a j < 0 → b i * a j < b j * a i := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun i hi => by simpa [hi] using hy i, fun i j hi hj => ?_⟩
    have hl : -b i / a i < y := (div_lt_iff₀ hi).mpr (by linarith [hy i])
    have hu : y < -b j / a j := (lt_div_iff_of_neg hj).mpr (by linarith [hy j])
    exact (affine_bounds_compatible hi hj).mp (hl.trans hu)
  · rintro ⟨hZero, hComp⟩
    let l (i : {i // 0 < a i}) := -b i / a i
    let u (j : {j // a j < 0}) := -b j / a j
    have hPair (i : {i // 0 < a i}) (j : {j // a j < 0}) : l i < u j :=
      (affine_bounds_compatible i.property j.property).mpr (hComp i j i.property j.property)
    obtain ⟨y, hL, hU⟩ := exists_strict_between_finite l u hPair
    refine ⟨y, fun i => ?_⟩
    rcases lt_trichotomy (a i) 0 with hi | hi | hi
    · have h := (lt_div_iff_of_neg hi).mp (hU ⟨i, hi⟩)
      change -b i < y * a i at h
      linarith
    · simpa only [hi, zero_mul, zero_add] using hZero i hi
    · have h := (div_lt_iff₀ hi).mp (hL ⟨i, hi⟩)
      change -b i < y * a i at h
      linarith

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem affine_at_root {a b c d : R} (ha : a ≠ 0) :
    c * (-b / a) + d = (a * d - c * b) / a := by
  field_simp
  ring

private theorem div_pos_iff_mul_pos {a p : R} (ha : a ≠ 0) : 0 < p / a ↔ 0 < p * a := by
  have he : a * a * (p / a) = p * a := by
    field_simp
  rw [← he, mul_pos_iff_of_pos_left (mul_self_pos.mpr ha)]

/-- Eliminate an affine variable subject to equalities as well as strict
inequalities. A nonzero equality coefficient determines the value uniquely. -/
theorem exists_affine_eq_and_pos_iff {ι κ : Type*}
    (a b : ι → R) (c d : κ → R) :
    (∃ y : R, (∀ i, a i * y + b i = 0) ∧ (∀ j, 0 < c j * y + d j)) ↔
      ((∀ i, a i = 0 ∧ b i = 0) ∧ ∃ y : R, ∀ j, 0 < c j * y + d j) ∨
      ∃ i, a i ≠ 0 ∧ (∀ k, a i * b k - a k * b i = 0) ∧
        ∀ j, 0 < (a i * d j - c j * b i) * a i := by
  constructor
  · rintro ⟨y, hEq, hPos⟩
    by_cases h : ∃ i, a i ≠ 0
    · obtain ⟨i, hi⟩ := h
      have hy : y = -b i / a i := (eq_div_iff hi).mpr (by linarith [hEq i])
      refine Or.inr ⟨i, hi, ?_, ?_⟩
      · intro k
        have hk := hEq k
        rw [hy, affine_at_root hi, div_eq_zero_iff] at hk
        exact hk.resolve_right hi
      · intro j
        have hj := hPos j
        rw [hy, affine_at_root hi, div_pos_iff_mul_pos hi] at hj
        exact hj
    · refine Or.inl ⟨fun i => ?_, y, hPos⟩
      have hi : a i = 0 := by
        by_contra hn
        exact h ⟨i, hn⟩
      exact ⟨hi, by simpa only [hi, zero_mul, zero_add] using hEq i⟩
  · rintro (⟨hZero, y, hPos⟩ | ⟨i, hi, hEq, hPos⟩)
    · exact ⟨y, fun i => by simp [(hZero i).1, (hZero i).2], hPos⟩
    · refine ⟨-b i / a i, fun k => ?_, fun j => ?_⟩
      · rw [affine_at_root hi, hEq k, zero_div]
      · rw [affine_at_root hi, div_pos_iff_mul_pos hi]
        exact hPos j

namespace IsSemialgebraic

omit [IsStrictOrderedRing R] in
private theorem biInter_finset {m : ℕ} {ι : Type*} (s : Finset ι) (A : ι → Set (Fin m → R))
    (hA : ∀ i ∈ s, IsSemialgebraic (A i)) : IsSemialgebraic (⋂ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.notMem_empty, iInter_of_empty, iInter_univ] using
      (IsSemialgebraic.univ (R := R) (n := m))
  | insert i s hi ih =>
    rw [Finset.set_biInter_insert]
    exact (hA i (Finset.mem_insert_self i s)).inter
      (ih fun j hj => hA j (Finset.mem_insert_of_mem hj))

omit [IsStrictOrderedRing R] in
private theorem forall_finite {m : ℕ} {ι : Type*} [Finite ι] (P : ι → (Fin m → R) → Prop)
    (hP : ∀ i, IsSemialgebraic {x | P i x}) : IsSemialgebraic {x | ∀ i, P i x} := by
  letI : Fintype ι := Fintype.ofFinite ι
  have he : {x | ∀ i, P i x} = ⋂ i ∈ (Finset.univ : Finset ι), {x | P i x} := by
    ext x
    simp
  rw [he]
  exact biInter_finset _ _ fun i _ => hP i

/-- The parameter set over which a finite system of strict affine
inequalities has a solution is semialgebraic. -/
theorem exists_affine_pos {m : ℕ} {ι : Type*} [Finite ι] (a b : ι → MvPolynomial (Fin m) R) :
    IsSemialgebraic {x : (Fin m → R) | ∃ y : R,
      ∀ i, 0 < MvPolynomial.eval x (a i) * y + MvPolynomial.eval x (b i)} := by
  let A (i : ι) (x : (Fin m → R)) : Prop := MvPolynomial.eval x (a i) = 0 → 0 < MvPolynomial.eval x (b i)
  let B (i j : ι) (x : (Fin m → R)) : Prop := 0 < MvPolynomial.eval x (a i) →
    MvPolynomial.eval x (a j) < 0 →
      MvPolynomial.eval x (b i) * MvPolynomial.eval x (a j) <
        MvPolynomial.eval x (b j) * MvPolynomial.eval x (a i)
  have hA (i : ι) : IsSemialgebraic {x | A i x} := by
    convert (IsSemialgebraic.zero (a i)).compl.union (IsSemialgebraic.positive (b i)) using 1
    ext x
    simp only [A, mem_setOf_eq, mem_union, mem_compl_iff]
    exact imp_iff_not_or
  have hB (i j : ι) : IsSemialgebraic {x | B i j x} := by
    have hNeg : IsSemialgebraic {x : (Fin m → R) | MvPolynomial.eval x (a j) < 0} := by
      simpa only [MvPolynomial.eval_neg, neg_pos] using IsSemialgebraic.positive (-a j)
    have hCompare : IsSemialgebraic {x : (Fin m → R) |
        MvPolynomial.eval x (b i) * MvPolynomial.eval x (a j) <
          MvPolynomial.eval x (b j) * MvPolynomial.eval x (a i)} := by
      simpa only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, sub_pos] using
        IsSemialgebraic.positive (b j * a i - b i * a j)
    convert ((IsSemialgebraic.positive (a i)).inter hNeg).compl.union hCompare using 1
    ext x
    simp only [B, mem_setOf_eq, mem_union, mem_compl_iff, mem_inter_iff]
    exact (and_imp.symm.trans imp_iff_not_or)
  have he : {x : (Fin m → R) | ∃ y : R,
      ∀ i, 0 < MvPolynomial.eval x (a i) * y + MvPolynomial.eval x (b i)} =
      {x | ∀ i, A i x} ∩ {x | ∀ i j, B i j x} := by
    ext x
    exact exists_strict_affine_iff (fun i => MvPolynomial.eval x (a i)) (fun i => MvPolynomial.eval x (b i))
  rw [he]
  exact (forall_finite A hA).inter
    (forall_finite (fun i x => ∀ j, B i j x) fun i => forall_finite (B i) (hB i))

omit [IsStrictOrderedRing R] in
private theorem exists_finite {m : ℕ} {ι : Type*} [Finite ι] (P : ι → (Fin m → R) → Prop)
    (hP : ∀ i, IsSemialgebraic {x | P i x}) : IsSemialgebraic {x | ∃ i, P i x} := by
  have he : {x | ∃ i, P i x} = {x | ∀ i, ¬ P i x}ᶜ := by
    ext x
    simp
  rw [he]
  exact (forall_finite (fun i x => ¬ P i x) fun i => (hP i).compl).compl

/-- A finite system of polynomial-coefficient affine equalities and strict
inequalities admits semialgebraic elimination of its affine coordinate. -/
theorem exists_affine_eq_and_pos {m : ℕ} {ι κ : Type*} [Finite ι] [Finite κ]
    (a b : ι → MvPolynomial (Fin m) R) (c d : κ → MvPolynomial (Fin m) R) :
    IsSemialgebraic {x : (Fin m → R) | ∃ y : R,
      (∀ i, MvPolynomial.eval x (a i) * y + MvPolynomial.eval x (b i) = 0) ∧
      ∀ j, 0 < MvPolynomial.eval x (c j) * y + MvPolynomial.eval x (d j)} := by
  let eval (x : (Fin m → R)) (P : MvPolynomial (Fin m) R) := MvPolynomial.eval x P
  let U := {x : (Fin m → R) | ∀ i, eval x (a i) = 0 ∧ eval x (b i) = 0}
  let V := {x : (Fin m → R) | ∃ y : R, ∀ j, 0 < eval x (c j) * y + eval x (d j)}
  let W (i : ι) (x : (Fin m → R)) : Prop := eval x (a i) ≠ 0 ∧
    (∀ k, eval x (a i * b k - a k * b i) = 0) ∧
    ∀ j, 0 < eval x ((a i * d j - c j * b i) * a i)
  have hU : IsSemialgebraic U :=
    forall_finite _ fun i => (IsSemialgebraic.zero (a i)).inter (IsSemialgebraic.zero (b i))
  have hW (i : ι) : IsSemialgebraic {x | W i x} :=
    (IsSemialgebraic.zero (a i)).compl.inter
      ((forall_finite _ fun k => IsSemialgebraic.zero (a i * b k - a k * b i)).inter
        (forall_finite _ fun j => IsSemialgebraic.positive ((a i * d j - c j * b i) * a i)))
  have he : {x : (Fin m → R) | ∃ y : R,
      (∀ i, eval x (a i) * y + eval x (b i) = 0) ∧
      ∀ j, 0 < eval x (c j) * y + eval x (d j)} = (U ∩ V) ∪ {x | ∃ i, W i x} := by
    ext x
    simpa only [U, V, W, eval, mem_setOf_eq, mem_union, mem_inter_iff,
      MvPolynomial.eval_mul, MvPolynomial.eval_sub] using
      exists_affine_eq_and_pos_iff
        (fun i => eval x (a i)) (fun i => eval x (b i))
        (fun j => eval x (c j)) (fun j => eval x (d j))
  exact he.symm ▸ (hU.inter (exists_affine_pos c d)).union (exists_finite W hW)

private theorem sqrt_affine_pos {m : ℕ} (u v D : MvPolynomial (Fin m) ℝ) :
    IsSemialgebraic {x : Rn m | 0 ≤ MvPolynomial.eval x D ∧
      0 < MvPolynomial.eval x u + MvPolynomial.eval x v * Real.sqrt (MvPolynomial.eval x D)} := by
  letI : IsRealClosed ℝ := real_isRealClosed
  convert exists_nonnegative_root_affine_pos u v D using 1
  ext x
  constructor
  · rintro ⟨hd, hp⟩
    exact ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt hd, hp⟩
  · rintro ⟨r, hr, hsq, hp⟩
    have hd : 0 ≤ MvPolynomial.eval x D := hsq ▸ sq_nonneg r
    have he : Real.sqrt (MvPolynomial.eval x D) = r := by rw [← hsq, Real.sqrt_sq hr]
    exact ⟨hd, he.symm ▸ hp⟩

/-- Eliminate a real coordinate constrained by one quadratic equation and
a finite list of strict affine inequalities with polynomial coefficients. -/
theorem exists_quadratic_eq_and_affine_pos {m : ℕ} {ι : Type*} [Finite ι]
    (a b c : MvPolynomial (Fin m) ℝ) (u v : ι → MvPolynomial (Fin m) ℝ) :
    IsSemialgebraic {x : Rn m | ∃ y : ℝ,
      MvPolynomial.eval x a * (y * y) + MvPolynomial.eval x b * y + MvPolynomial.eval x c = 0 ∧
      ∀ i, 0 < MvPolynomial.eval x (u i) * y + MvPolynomial.eval x (v i)} := by
  let e (x : Rn m) (P : MvPolynomial (Fin m) ℝ) := MvPolynomial.eval x P
  let D := discrim a b c
  let q := MvPolynomial.C (2 : ℝ) * a
  let N (i : ι) := (q * v i - u i * b) * q
  let L (i : ι) := u i * q
  let S₀ := {x : Rn m | e x a = 0 ∧ ∃ y : ℝ,
    e x b * y + e x c = 0 ∧ ∀ i, 0 < e x (u i) * y + e x (v i)}
  let W (negate : Bool) (x : Rn m) : Prop := e x a ≠ 0 ∧ 0 ≤ e x D ∧
    ∀ i, 0 ≤ e x D ∧ 0 < e x (N i) + e x (if negate then -L i else L i) * Real.sqrt (e x D)
  have hS₀ : IsSemialgebraic S₀ := by
    refine (IsSemialgebraic.zero a).inter ?_
    have h := exists_affine_eq_and_pos (fun _ : Unit => b) (fun _ : Unit => c) u v
    simpa only [e, forall_const] using h
  have hD (x : Rn m) : e x D = discrim (e x a) (e x b) (e x c) := by
    simp [e, D, discrim, MvPolynomial.eval_mul, MvPolynomial.eval_sub]
  have hW (negate : Bool) : IsSemialgebraic {x | W negate x} := by
    have hNonneg : IsSemialgebraic {x | 0 ≤ e x D} := by
      convert (IsSemialgebraic.positive (-D)).compl using 1
      ext x
      simp [e, MvPolynomial.eval_neg]
    exact (IsSemialgebraic.zero a).compl.inter (hNonneg.inter (forall_finite _ fun i =>
      sqrt_affine_pos (N i) (if negate then -L i else L i) D))
  have hSign (x : Rn m) (ha : e x a ≠ 0) (i : ι) (w : ℝ) :
      0 < e x (u i) * ((-e x b + w) / (2 * e x a)) + e x (v i) ↔
        0 < e x (N i) + e x (L i) * w := by
    have hz : 2 * e x a ≠ 0 := mul_ne_zero (by norm_num) ha
    have he : e x (u i) * ((-e x b + w) / (2 * e x a)) + e x (v i) =
        ((2 * e x a * e x (v i) - e x (u i) * e x b) + e x (u i) * w) / (2 * e x a) := by
      field_simp
      ring
    rw [he, div_pos_iff_mul_pos hz]
    have hEvalN : e x (N i) = (2 * e x a * e x (v i) - e x (u i) * e x b) * (2 * e x a) := by
      simp [e, N, q, MvPolynomial.eval_sub, MvPolynomial.eval_mul]
    have hEvalL : e x (L i) = e x (u i) * (2 * e x a) := by simp [e, L, q, MvPolynomial.eval_mul]
    rw [hEvalN, hEvalL]
    have hProduct : ((2 * e x a * e x (v i) - e x (u i) * e x b) + e x (u i) * w) * (2 * e x a) =
        (2 * e x a * e x (v i) - e x (u i) * e x b) * (2 * e x a) +
          (e x (u i) * (2 * e x a)) * w := by ring
    rw [hProduct]
  have he : {x : Rn m | ∃ y : ℝ, e x a * (y * y) + e x b * y + e x c = 0 ∧
      ∀ i, 0 < e x (u i) * y + e x (v i)} = S₀ ∪ ({x | W false x} ∪ {x | W true x}) := by
    ext x
    simp only [mem_setOf_eq, mem_union]
    by_cases ha : e x a = 0
    · simp [S₀, W, ha]
    have hRoot (hd : 0 ≤ e x D) :
        discrim (e x a) (e x b) (e x c) = Real.sqrt (e x D) * Real.sqrt (e x D) := by
      rw [← hD x, ← pow_two, Real.sq_sqrt hd]
    constructor
    · rintro ⟨y, hy, hPos⟩
      have hd : 0 ≤ e x D := by
        rw [hD, discrim_eq_sq_of_quadratic_eq_zero hy]
        exact sq_nonneg _
      rcases (quadratic_eq_zero_iff ha (hRoot hd) y).mp hy with hPlus | hMinus
      · exact Or.inr (Or.inl ⟨ha, hd, fun i => ⟨hd, (hSign x ha i _).mp (hPlus ▸ hPos i)⟩⟩)
      · refine Or.inr (Or.inr ⟨ha, hd, fun i => ⟨hd, ?_⟩⟩)
        have h := (hSign x ha i (-Real.sqrt (e x D))).mp (by simpa only [← sub_eq_add_neg, ← hMinus] using hPos i)
        simpa [e, mul_neg, neg_mul] using h
    · rintro (h₀ | ⟨h, hd, hp⟩ | ⟨h, hd, hp⟩)
      · exact (ha h₀.1).elim
      · refine ⟨_, (quadratic_eq_zero_iff h (hRoot hd) _).mpr (Or.inl rfl), fun i => ?_⟩
        exact (hSign x ha i _).mpr (hp i).2
      · refine ⟨_, (quadratic_eq_zero_iff h (hRoot hd) _).mpr (Or.inr rfl), fun i => ?_⟩
        have h' := (hSign x ha i (-Real.sqrt (e x D))).mpr (by simpa [e, mul_neg, neg_mul] using (hp i).2)
        simpa only [← sub_eq_add_neg] using h'
  exact he.symm ▸ hS₀.union ((hW false).union (hW true))

end IsSemialgebraic

end LeanOMIN
