import LeanOMIN.Chapter5.GenericFibers
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Polynomial equations in generic fibers

A polynomial with germ coefficients is represented by a definable family
of real functions. Its zero set and its strict sign sets are therefore
generic fibers of definable families.
-/

open Set Filter MvPolynomial

namespace LeanOMIN.DefinableGerm

variable {S : OMinStructure} {m n : ℕ} {l : Filter (Rn m)}

private theorem definableMap_evalFamily {F : Rn m × Rn n → ℝ} {f : Rn m → Rn n}
    (hF : S.DefinableMap univ F) (hf : S.DefinableMap univ f) :
    S.DefinableMap univ (fun t => F (t, f t)) := by
  have hI : S.DefinableMap univ (id : Rn m → Rn m) :=
    S.definableMap_coordinateEmbedding (Function.Embedding.refl (Fin m)) S.definable_univ
  exact S.definable_comp (S.definableMap_prodMk hI hf) hF (mapsTo_univ _ _)

theorem exists_definableFamily_eval (P : MvPolynomial (Fin n) (DefinableGerm S l)) :
    ∃ (F : Rn m × Rn n → ℝ) (hF : S.DefinableMap univ F),
      ∀ (f : Rn m → Rn n) (hf : S.DefinableMap univ f),
        ofFun (fun t => F (t, f t)) (definableMap_evalFamily hF hf) =
          MvPolynomial.eval (vectorOfFun (l := l) f hf) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      obtain ⟨g, hg, rfl⟩ := exists_rep a
      refine ⟨fun p : Rn m × Rn n => g p.1,
        S.definable_comp (S.definableMap_prod_fst _ _) hg (mapsTo_univ _ _), ?_⟩
      intro f hf
      rw [eval_C]
  | add P Q hP hQ =>
      obtain ⟨F, hF, hPEval⟩ := hP
      obtain ⟨G, hG, hQEval⟩ := hQ
      refine ⟨fun p => F p + G p, OMinStructure.definableMap_add hF hG, ?_⟩
      intro f hf
      rw [eval_add, ← hPEval f hf, ← hQEval f hf]
      rfl
  | mul_X P i hP =>
      obtain ⟨F, hF, hPEval⟩ := hP
      have hCoord := S.definableMap_coordinate (S.definableMap_prod_snd (Rn m) (Rn n)) i
      refine ⟨fun p => F p * p.2 i, OMinStructure.definableMap_mul hF hCoord, ?_⟩
      intro f hf
      rw [eval_mul, eval_X, ← hPEval f hf]
      rfl

private theorem definable_univ_pair (S : OMinStructure) (m n : ℕ) :
    DefinableSetOf S.Definable (univ : Set (Rn m × Rn n)) := by
  change S.Definable (encodeSet _ _)
  rw [encodeSet, preimage_univ]
  exact S.definable_univ

/-- Every polynomial zero set over the field of germs is a generic fiber. -/
theorem exists_genericFiber_polynomial_eq_zero
    (P : MvPolynomial (Fin n) (DefinableGerm S l)) :
    ∃ X : Set (Rn m × Rn n), DefinableSetOf S.Definable X ∧
      genericFiber S l X = {p | MvPolynomial.eval p P = 0} := by
  obtain ⟨F, hF, hEval⟩ := exists_definableFamily_eval P
  let X : Set (Rn m × Rn n) := {p | F p = 0}
  have hZero : S.DefinableMap univ (fun _ : Rn m × Rn n => (0 : ℝ)) :=
    S.definable_const _ _ (definable_univ_pair S m n)
  refine ⟨X, by simpa only [X, mem_univ, true_and] using S.definable_eq_of_definableMaps hF hZero, ?_⟩
  ext p
  obtain ⟨f, hf, rfl⟩ := exists_vectorRep p
  rw [mem_setOf_eq, vectorOfFun_mem_genericFiber_iff, ← hEval f hf]
  change (∀ᶠ t in l, F (t, f t) = 0) ↔
    ofFun (fun t => F (t, f t)) (definableMap_evalFamily hF hf) =
      ofFun (fun _ : Rn m => (0 : ℝ)) (S.definable_const _ _ S.definable_univ)
  exact ofFun_eq_iff.symm

/-- Strict positivity of a polynomial over the field of germs is a
generic fiber of its family of positivity sets. -/
theorem exists_genericFiber_polynomial_pos [DecidesDefinable S l]
    (P : MvPolynomial (Fin n) (DefinableGerm S l)) :
    ∃ X : Set (Rn m × Rn n), DefinableSetOf S.Definable X ∧
      genericFiber S l X = {p | 0 < MvPolynomial.eval p P} := by
  obtain ⟨F, hF, hEval⟩ := exists_definableFamily_eval P
  let X : Set (Rn m × Rn n) := {p | 0 < F p}
  have hZero : S.DefinableMap univ (fun _ : Rn m × Rn n => (0 : ℝ)) :=
    S.definable_const _ _ (definable_univ_pair S m n)
  refine ⟨X, by simpa only [X, mem_univ, true_and] using S.definable_lt_of_definableMaps hZero hF, ?_⟩
  ext p
  obtain ⟨f, hf, rfl⟩ := exists_vectorRep p
  rw [mem_setOf_eq, vectorOfFun_mem_genericFiber_iff, ← hEval f hf]
  change (∀ᶠ t in l, 0 < F (t, f t)) ↔
    ofFun (fun _ : Rn m => (0 : ℝ)) (S.definable_const _ _ S.definable_univ) <
      ofFun (fun t => F (t, f t)) (definableMap_evalFamily hF hf)
  exact ofFun_lt_iff.symm

end LeanOMIN.DefinableGerm
