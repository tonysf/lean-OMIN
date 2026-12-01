import LeanOMIN.Chapter1.SemialgebraicSets
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Sign.Defs

/-!
# Projection reduced to polynomial sign realizability

Membership in a semialgebraic set is a Boolean condition on a finite vector
of polynomial signs. Treating the last variable separately gives a finite
union of loci where the corresponding sign vectors are realizable.
-/

open Set Function

namespace LeanOMIN

namespace IsSemialgebraic

section BooleanClosure

variable {R : Type*} [CommRing R] [LT R] {n : ℕ} {ι : Type*}

private theorem biUnion_finset (s : Finset ι) {A : ι → Set (Fin n → R)}
    (hA : ∀ i ∈ s, IsSemialgebraic (A i)) : IsSemialgebraic (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, compl_univ] using
      (IsSemialgebraic.univ (R := R) (n := n)).compl
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (hA i (Finset.mem_insert_self i s)).union
      (ih fun j hj => hA j (Finset.mem_insert_of_mem hj))

/-- A union of finitely many semialgebraic sets is semialgebraic. -/
theorem iUnion_finite [Finite ι] {A : ι → Set (Fin n → R)}
    (hA : ∀ i, IsSemialgebraic (A i)) : IsSemialgebraic (⋃ i, A i) := by
  letI : Fintype ι := Fintype.ofFinite ι
  simpa only [Finset.mem_univ, iUnion_true] using
    (biUnion_finset (A := A) Finset.univ fun i _ => hA i)

/-- An intersection of finitely many semialgebraic sets is semialgebraic. -/
theorem iInter_finite [Finite ι] {A : ι → Set (Fin n → R)}
    (hA : ∀ i, IsSemialgebraic (A i)) : IsSemialgebraic (⋂ i, A i) := by
  simpa only [compl_iUnion, compl_compl] using (iUnion_finite fun i => (hA i).compl).compl

end BooleanClosure

section SignConditions

variable {R : Type*} [CommRing R] [LinearOrder R] {n : ℕ}

/-- A semialgebraic set is a union of sign conditions on one finite
collection of polynomials. -/
theorem exists_signCondition {A : Set (Fin n → R)} (hA : IsSemialgebraic A) :
    ∃ (k : ℕ) (ps : Fin k → MvPolynomial (Fin n) R) (allowed : Set (Fin k → SignType)),
      A = {x | (fun i => SignType.sign (MvPolynomial.eval x (ps i))) ∈ allowed} := by
  induction hA with
  | univ =>
    exact ⟨0, Fin.elim0, Set.univ, by ext x; simp⟩
  | zero P =>
    refine ⟨1, fun _ => P, {s | s 0 = 0}, ?_⟩
    ext x
    exact sign_eq_zero_iff.symm
  | positive P =>
    refine ⟨1, fun _ => P, {s | s 0 = 1}, ?_⟩
    ext x
    exact sign_eq_one_iff.symm
  | compl _ ih =>
    obtain ⟨k, ps, allowed, rfl⟩ := ih
    exact ⟨k, ps, allowedᶜ, rfl⟩
  | union _ _ ihA ihB =>
    obtain ⟨k, ps, allowedA, rfl⟩ := ihA
    obtain ⟨l, qs, allowedB, rfl⟩ := ihB
    refine ⟨k + l, Fin.append ps qs, {s |
      (fun i => s (Fin.castAdd l i)) ∈ allowedA ∨ (fun i => s (Fin.natAdd k i)) ∈ allowedB}, ?_⟩
    ext x
    simp only [mem_union, mem_setOf_eq, Fin.append_left, Fin.append_right]

end SignConditions

end IsSemialgebraic

section LastVariable

variable {R : Type*} [CommSemiring R] {m : ℕ}

/-- Regard a multivariate polynomial as a univariate polynomial in its
last variable with polynomial coefficients in the preceding variables. -/
noncomputable def lastVariableEquiv (R : Type*) [CommSemiring R] (m : ℕ) :
    MvPolynomial (Fin (m + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin m) R) :=
  (MvPolynomial.renameEquiv R finSuccEquivLast).trans (MvPolynomial.optionEquivLeft R (Fin m))

/-- Specializing the coefficients and then evaluating the last variable
recovers multivariate evaluation. -/
theorem eval_lastVariableEquiv (p : MvPolynomial (Fin (m + 1)) R) (x : Fin m → R) (y : R) :
    ((lastVariableEquiv R m p).map (MvPolynomial.eval x)).eval y =
      MvPolynomial.eval (Fin.snoc x y) p := by
  change Polynomial.eval y (Polynomial.map (MvPolynomial.eval x)
    (MvPolynomial.optionEquivLeft R (Fin m) (MvPolynomial.rename finSuccEquivLast p))) = _
  rw [← MvPolynomial.optionEquivLeft_elim_eval, MvPolynomial.eval_rename]
  have he : (fun a : Option (Fin m) => a.elim y x) ∘ finSuccEquivLast = Fin.snoc x y := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      simp
  rw [he]

end LastVariable

namespace IsSemialgebraic

variable {R : Type*} [CommRing R] [LinearOrder R] {m : ℕ}

/-- The locus of parameters where every specified polynomial sign is
attained at the same value of the last coordinate. -/
def signRealizability {k : ℕ} (ps : Fin k → Polynomial (MvPolynomial (Fin m) R))
    (s : Fin k → SignType) : Set (Fin m → R) :=
  {x | ∃ y : R, ∀ i, SignType.sign (((ps i).map (MvPolynomial.eval x)).eval y) = s i}

/-- Semialgebraicity of all polynomial sign realizability loci implies
semialgebraicity of projection away from the last coordinate. -/
theorem projectLast_of_signRealizability {A : Set (Fin (m + 1) → R)} (hA : IsSemialgebraic A)
    (h : ∀ {k : ℕ} (ps : Fin k → Polynomial (MvPolynomial (Fin m) R)) (s : Fin k → SignType),
      IsSemialgebraic (signRealizability ps s)) :
    IsSemialgebraic {x : Fin m → R | ∃ y : R, Fin.snoc x y ∈ A} := by
  obtain ⟨k, ps, allowed, rfl⟩ := hA.exists_signCondition
  let qs (i : Fin k) := lastVariableEquiv R m (ps i)
  have he : {x : Fin m → R | ∃ y : R, Fin.snoc x y ∈
      {z | (fun i => SignType.sign (MvPolynomial.eval z (ps i))) ∈ allowed}} =
      ⋃ s : allowed, signRealizability qs s := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨⟨_, hy⟩, y, fun i => congrArg SignType.sign (eval_lastVariableEquiv (ps i) x y)⟩
    · rintro ⟨s, y, hy⟩
      have hs : (fun i => SignType.sign (MvPolynomial.eval (Fin.snoc x y) (ps i))) = s.val := by
        funext i
        simpa only [qs, eval_lastVariableEquiv] using hy i
      exact ⟨y, hs.symm ▸ s.property⟩
  rw [he]
  exact iUnion_finite fun s => h qs s

/-- Sign realizability supplies the last-coordinate case of the project's
prefix projection lemma over the reals. -/
theorem prefixProjection_one_of_signRealizability {A : Set (Rn (m + 1))} (hA : IsSemialgebraic A)
    (h : ∀ {k : ℕ} (ps : Fin k → Polynomial (MvPolynomial (Fin m) ℝ)) (s : Fin k → SignType),
      IsSemialgebraic (signRealizability ps s)) :
    IsSemialgebraic (prefixProjection m 1 A) := by
  have he : prefixProjection m 1 A = {x : Rn m | ∃ y : ℝ, Fin.snoc x y ∈ A} := by
    ext x
    change (∃ z : Rn 1, Fin.append x z ∈ A) ↔ ∃ y : ℝ, Fin.snoc x y ∈ A
    constructor
    · rintro ⟨z, hzA⟩
      exact ⟨z 0, Fin.append_right_eq_snoc x z ▸ hzA⟩
    · rintro ⟨y, hyA⟩
      exact ⟨scalarToRn1 y, (Fin.append_right_eq_snoc x (scalarToRn1 y)).symm ▸ hyA⟩
  rw [he]
  exact hA.projectLast_of_signRealizability h

end IsSemialgebraic

end LeanOMIN
