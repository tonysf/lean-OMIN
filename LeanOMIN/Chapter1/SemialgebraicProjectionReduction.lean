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

/-- Fiberwise semialgebraicity of signed queries for coefficient polynomials.
The hypothesis is local to a semialgebraic domain on which the sampling
polynomial has nonzero specialization. -/
def SemialgebraicTarskiQueryFibers (m : ℕ) : Prop :=
  ∀ (D : Set (Rn m)), IsSemialgebraic D →
    ∀ (p q : Polynomial (MvPolynomial (Fin m) ℝ)),
      (∀ x ∈ D, p.map (MvPolynomial.eval x) ≠ 0) →
      ∀ a : ℤ, IsSemialgebraic {x ∈ D | tarskiQuery (p.map (MvPolynomial.eval x))
        (q.map (MvPolynomial.eval x)) = a}

theorem IsSemialgebraic.prefixProjection_one_of_tarskiQueryFibers {m : ℕ}
    {A : Set (Rn (m + 1))} (hA : IsSemialgebraic A) (hQueries : SemialgebraicTarskiQueryFibers m) :
    IsSemialgebraic (prefixProjection m 1 A) := by
  apply hA.prefixProjection_one_of_signRealizability
  intro k ps s
  apply IsSemialgebraic.signRealizability_of_rootSignRealizability ps s
  intro D hD p hp
  exact hD.exists_root_signPattern_of_tarskiQuery_fibers p ps s hp
    (fun q a => hQueries D hD p q hp a)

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
