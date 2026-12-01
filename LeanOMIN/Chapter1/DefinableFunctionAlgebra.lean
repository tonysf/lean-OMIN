import LeanOMIN.Ominimal.RealField
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# The real algebra of definable functions on a definable set

Coste, Exercise 1.11. The algebra lives on the actual subtype of the domain.
An extension by zero is used only to express its graph in coordinates.
-/

open Set Function

namespace LeanOMIN.OMinStructure

variable {S : OMinStructure} {n : ℕ} {A : Set (Rn n)}

private noncomputable def extendByZero (g : A → ℝ) (x : Rn n) : ℝ := by
  classical
  exact if hx : x ∈ A then g ⟨x, hx⟩ else 0

private theorem extendByZero_of_mem (g : A → ℝ) {x : Rn n} (hx : x ∈ A) :
    extendByZero g x = g ⟨x, hx⟩ := by
  simp only [extendByZero, dif_pos hx]

private theorem definableMap_congrOn {f g : Rn n → ℝ} (hf : S.DefinableMap A f)
    (h : EqOn g f A) : S.DefinableMap A g := by
  change DefinableSetOf S.Definable (rawGraph A g)
  have he : rawGraph A g = rawGraph A f := by
    ext p
    change (p.1 ∈ A ∧ p.2 = g p.1) ↔ p.1 ∈ A ∧ p.2 = f p.1
    exact and_congr_right (fun hp => by rw [h hp])
  rw [he]
  exact hf

/-- The subalgebra of definable real-valued functions on a definable domain. -/
noncomputable def definableFunctionAlgebra (S : OMinStructure) (hA : S.Definable A) : Subalgebra ℝ (A → ℝ) where
  carrier := {g | S.DefinableMap A (extendByZero g)}
  zero_mem' := by
    refine definableMap_congrOn (S.definable_const A (0 : ℝ) hA) ?_
    intro x hx
    rw [extendByZero_of_mem _ hx]
    rfl
  one_mem' := by
    refine definableMap_congrOn (S.definable_const A (1 : ℝ) hA) ?_
    intro x hx
    rw [extendByZero_of_mem _ hx]
    rfl
  add_mem' {g h} hg hh := by
    refine definableMap_congrOn (definableMap_add hg hh) ?_
    intro x hx
    rw [extendByZero_of_mem _ hx]
    change g ⟨x, hx⟩ + h ⟨x, hx⟩ = extendByZero g x + extendByZero h x
    rw [extendByZero_of_mem _ hx, extendByZero_of_mem _ hx]
  mul_mem' {g h} hg hh := by
    refine definableMap_congrOn (definableMap_mul hg hh) ?_
    intro x hx
    rw [extendByZero_of_mem _ hx]
    change g ⟨x, hx⟩ * h ⟨x, hx⟩ = extendByZero g x * extendByZero h x
    rw [extendByZero_of_mem _ hx, extendByZero_of_mem _ hx]
  algebraMap_mem' r := by
    refine definableMap_congrOn (S.definable_const A r hA) ?_
    intro x hx
    rw [extendByZero_of_mem _ hx]
    simp

/-- Membership means that the graph of the subtype function is definable
when its first coordinate is regarded as an ambient point. -/
theorem mem_definableFunctionAlgebra_iff_graph (hA : S.Definable A) (g : A → ℝ) :
    g ∈ S.definableFunctionAlgebra hA ↔
      DefinableSetOf S.Definable {p : Rn n × ℝ | ∃ hx : p.1 ∈ A, p.2 = g ⟨p.1, hx⟩} := by
  change DefinableSetOf S.Definable (rawGraph A (extendByZero g)) ↔ _
  have he : rawGraph A (extendByZero g) = {p : Rn n × ℝ | ∃ hx : p.1 ∈ A, p.2 = g ⟨p.1, hx⟩} := by
    ext p
    change (p.1 ∈ A ∧ p.2 = extendByZero g p.1) ↔ ∃ hx : p.1 ∈ A, p.2 = g ⟨p.1, hx⟩
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, h.trans (extendByZero_of_mem g hx)⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, h.trans (extendByZero_of_mem g hx).symm⟩
  rw [he]

/-- Restricting an ambient function to the subtype retains its graph
on the given domain. -/
theorem restrict_mem_definableFunctionAlgebra_iff (hA : S.Definable A) (f : Rn n → ℝ) :
    (fun x : A => f x) ∈ S.definableFunctionAlgebra hA ↔ S.DefinableMap A f := by
  change S.DefinableMap A (extendByZero (fun x : A => f x)) ↔ S.DefinableMap A f
  have h : EqOn (extendByZero (fun x : A => f x)) f A := fun _ hx => extendByZero_of_mem _ hx
  exact ⟨fun hf => definableMap_congrOn hf h.symm, fun hf => definableMap_congrOn hf h⟩

end LeanOMIN.OMinStructure
