import LeanOMIN.Chapter1.ParametricSignSampling
import LeanOMIN.Chapter1.ParametricTarskiQueries

/-!
# Reduction of semialgebraic projection to signed query fibers

Only the semialgebraicity of signed root queries is needed. The Boolean
reduction, existence of samples, and extraction of simultaneous signs from
signed queries all take place in the existing semialgebraic language.
-/

open Set

namespace LeanOMIN

/-- Fiberwise semialgebraicity of signed queries for coefficient polynomials
over an ordered field.
The hypothesis is local to a semialgebraic domain on which the sampling
polynomial has nonzero specialization. -/
def SemialgebraicTarskiQueryFibersOver (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (m : ℕ) : Prop :=
  ∀ (D : Set (Fin m → K)), IsSemialgebraic D →
    ∀ (p q : Polynomial (MvPolynomial (Fin m) K)),
      (∀ x ∈ D, p.map (MvPolynomial.eval x) ≠ 0) →
      ∀ a : ℤ, IsSemialgebraic {x ∈ D | tarskiQuery (p.map (MvPolynomial.eval x))
        (q.map (MvPolynomial.eval x)) = a}

/-- The real instance of the signed-query fiber condition. -/
abbrev SemialgebraicTarskiQueryFibers (m : ℕ) : Prop := SemialgebraicTarskiQueryFibersOver ℝ m

private theorem signRealizability_of_tarskiQueryFibers {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {m k : ℕ}
    (hIVT : Polynomial.HasOrderedIntermediateValue K)
    (hQueries : SemialgebraicTarskiQueryFibersOver K m)
    (ps : Fin k → Polynomial (MvPolynomial (Fin m) K)) (s : Fin k → SignType) :
    IsSemialgebraic (IsSemialgebraic.signRealizability ps s) := by
  apply IsSemialgebraic.signRealizability_of_rootSignRealizability_of_orderedIntermediateValue ps hIVT s
  intro D hD p hp
  exact hD.exists_root_signPattern_of_tarskiQuery_fibers p ps s hp
    (fun q a => hQueries D hD p q hp a)

/-- Over an ordered field with polynomial intermediate values, signed query
fibers suffice for projection away from the last coordinate. -/
theorem IsSemialgebraic.projectLast_of_tarskiQueryFibers {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {m : ℕ} {A : Set (Fin (m + 1) → K)}
    (hA : IsSemialgebraic A) (hIVT : Polynomial.HasOrderedIntermediateValue K)
    (hQueries : SemialgebraicTarskiQueryFibersOver K m) :
    IsSemialgebraic {x : Fin m → K | ∃ y : K, Fin.snoc x y ∈ A} :=
  hA.projectLast_of_signRealizability (fun {_} => signRealizability_of_tarskiQueryFibers hIVT hQueries)

theorem IsSemialgebraic.prefixProjection_one_of_tarskiQueryFibers {m : ℕ}
    {A : Set (Rn (m + 1))} (hA : IsSemialgebraic A) (hQueries : SemialgebraicTarskiQueryFibers m) :
    IsSemialgebraic (prefixProjection m 1 A) :=
  hA.prefixProjection_one_of_signRealizability
    (fun {_} => signRealizability_of_tarskiQueryFibers Polynomial.hasOrderedIntermediateValue_real hQueries)

/-- The single-coordinate reduction iterates to any final coordinate block. -/
theorem IsSemialgebraic.prefixProjection_of_tarskiQueryFibers
    (hQueries : ∀ m, SemialgebraicTarskiQueryFibers m) {m n : ℕ}
    {A : Set (Rn (m + n))} (hA : IsSemialgebraic A) :
    IsSemialgebraic (prefixProjection m n A) := by
  induction n with
  | zero =>
    have append_empty (x : Rn m) (y : Rn 0) : Fin.append x y = x := by
      simpa using Fin.append_right_nil x y rfl
    have h : prefixProjection m 0 A = A := by
      ext x
      simp only [mem_prefixProjection]
      constructor
      · rintro ⟨y, hy⟩
        exact append_empty x y ▸ hy
      · intro hx
        exact ⟨0, (append_empty x 0).symm ▸ hx⟩
    exact h.symm ▸ hA
  | succ n ih =>
    have append_assoc (x : Rn m) (y : Rn n) (t : Rn 1) :
        Fin.append (Fin.append x y) t = Fin.append x (Fin.append y t) := by
      rw [Fin.append_assoc]
      rfl
    have h : prefixProjection m (n + 1) A =
        prefixProjection m n (prefixProjection (m + n) 1 A) := by
      ext x
      simp only [mem_prefixProjection]
      constructor
      · rintro ⟨z, hz⟩
        obtain ⟨⟨y, t⟩, rfl⟩ := (splitAtEquiv n 1).symm.surjective z
        refine ⟨y, t, ?_⟩
        rw [splitAtEquiv_symm_apply] at hz
        rwa [append_assoc]
      · rintro ⟨y, t, hyt⟩
        exact ⟨Fin.append y t, append_assoc x y t ▸ hyt⟩
    rw [h]
    exact ih (hA.prefixProjection_one_of_tarskiQueryFibers (hQueries (m + n)))

end LeanOMIN
