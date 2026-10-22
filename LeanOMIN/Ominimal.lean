import LeanOMIN.Ominimal.Core
import LeanOMIN.Chapter2.OneVariableConsequences

open Set

namespace LeanOMIN

namespace OMinStructure

variable (S : OMinStructure)

/-- Proposition 2.5 for a chosen cell in a decomposition. -/
def cellHomeomorph {n : ℕ} (c : CellOf S.Definable n) :
    c.carrier ≃ₜ Rn c.shape.dim :=
  c.homeomorph

/-- The exported Monotonicity Theorem interface. -/
theorem monotonicity
    {f : ℝ → ℝ} {a b : ℝ} (hf : S.DefinableMap (Set.Ioo a b) f) :
    ∃ bad : Finset ℝ,
      ∀ x ∈ Set.Ioo a b, x ∉ (bad : Set ℝ) →
        ∃ ε > 0,
          Set.Ioo (x - ε) (x + ε) ⊆ Set.Ioo a b ∧
          ContinuousOn f (Set.Ioo (x - ε) (x + ε)) ∧
            (StrictMonoOn f (Set.Ioo (x - ε) (x + ε)) ∨
              StrictAntiOn f (Set.Ioo (x - ε) (x + ε)) ∨
              Set.Subsingleton (f '' Set.Ioo (x - ε) (x + ε))) :=
  monotonicity_finiteBad hf

/-- Endpoint regularity corollary used before Coste 3.2: a definable one-variable map into
`ℝ^n` is continuous on some interval just to the right of the endpoint. -/
theorem oneVarEventuallyContinuous
    {n : ℕ} {a : ℝ} {f : ℝ → Rn n} (hf : S.DefinableMap (Set.Ioi a) f) :
    ∃ ε > 0, ContinuousOn f (Set.Ioo a (a + ε)) :=
  S.vectorEventuallyContinuous_of_definableMap_Ioi hf

/-- The exported Uniform Finiteness interface. -/
theorem uniformFiniteness
    {m : ℕ} {A : Set (Rn (m + 1))} (hA : S.Definable A)
    (hfin : ∀ x : Rn m, Finite {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A}) :
    ∃ k : ℕ, ∀ x : Rn m, Nat.card {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A} ≤ k :=
  S.uniformFiniteness_axiom hA hfin

/-- The exported Cell Decomposition interface. -/
theorem cellDecomposition
    {m n : ℕ} (sets : List (Set (Rn (m + n))))
    (hsets : ∀ A ∈ sets, S.Definable A) :
    ∃ D : SplitCdcdOf S.Definable m n, D.AdaptedTo sets :=
  S.cellDecomposition_axiom sets hsets

/-- The exported Piecewise Continuity interface. -/
theorem piecewiseContinuity
    {n : ℕ} {A : Set (Rn n)} {f : Rn n → ℝ}
    (hA : S.Definable A) (hf : S.DefinableScalarMap A f) :
    ∃ D : CdcdOf S.Definable n,
      D.AdaptedTo [A] ∧ ∀ c ∈ D.cells, c.carrier ⊆ A → ContinuousOn f c.carrier :=
  S.piecewiseContinuity_axiom hA hf

/-- Coste, Theorem 3.1: definable choice on a projection of a definable subset of
`ℝ^m × ℝ^n`. -/
theorem definableChoice
    {m n : ℕ} {A : Set (Rn (m + n))} (hA : S.Definable A) :
    ∃ f : Rn m → Rn n,
      S.DefinableMap (prefixProjection m n A) f ∧
      MapsTo (fun x => Fin.append x (f x)) (prefixProjection m n A) A :=
  S.definableChoice_axiom hA

/-- Coste, Theorem 3.2: curve selection in `ℝ^n`. -/
theorem curveSelection
    {n : ℕ} {A : Set (Rn n)} {b : Rn n}
    (hA : S.Definable A) (hb : b ∈ closure A) :
    ∃ γ : ℝ → Rn n,
      S.DefinableMap (Set.Ico (0 : ℝ) 1) γ ∧
      ContinuousOn γ (Set.Ico (0 : ℝ) 1) ∧
      γ 0 = b ∧
      MapsTo γ (Set.Ioo (0 : ℝ) 1) A :=
  S.curveSelection_axiom hA hb

end OMinStructure

end LeanOMIN
