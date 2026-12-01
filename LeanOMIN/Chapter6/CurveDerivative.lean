import LeanOMIN.Chapter6.DerivativeLocus
import Mathlib.Analysis.Calculus.Deriv.Prod

open Set

namespace LeanOMIN.OMinStructure

/-- The derivative relation of a definable curve into Euclidean space is definable. -/
theorem definableHasDerivAt_curve (S : OMinStructure) {n : ℕ} {A : Set ℝ} {γ : ℝ → Rn n}
    (hA : DefinableSetOf S.Definable A) (hOpen : IsOpen A) (hγ : S.DefinableMap A γ) :
    DefinableSetOf S.Definable {p : ℝ × Rn n | p.1 ∈ A ∧ HasDerivAt γ p.2 p.1} := by
  let agrees (i : Fin n) (p : ℝ × Rn n) := p.1 ∈ A ∧ HasDerivAt (fun t => γ t i) (p.2 i) p.1
  have hFirst : S.DefinableMap (univ : Set (ℝ × Rn n)) Prod.fst :=
    S.definableCoordinateEval (Fin.castAdd n (0 : Fin 1))
  have hOne (i : Fin n) : DefinableSetOf S.Definable {p | agrees i p} := by
    have hEntry : S.DefinableMap (univ : Set (ℝ × Rn n)) (fun p => p.2 i) :=
      S.definableCoordinateEval (Fin.natAdd 1 i)
    have hCoord : S.DefinableMap A (fun t => γ t i) :=
      S.definable_comp hγ (S.definableCoordinateEval i) (mapsTo_univ _ _)
    have hRel := S.definableHasDerivAt hA hOpen hCoord
    simpa only [agrees, mem_univ, true_and, mem_setOf_eq] using
      S.definable_preimageOn (S.definableMap_prodMk hFirst hEntry) hRel
  have hAll : DefinableSetOf S.Definable {p | ∀ i, agrees i p} :=
    S.definable_setOf_forall (fun i : Fin n => hOne i)
  have hProd : DefinableSetOf S.Definable (A ×ˢ (univ : Set (Rn n))) := S.definable_prod hA S.definable_univ
  have hDef : DefinableSetOf S.Definable ((A ×ˢ (univ : Set (Rn n))) ∩ {p | ∀ i, agrees i p}) :=
    S.definable_inter hProd hAll
  convert hDef using 1
  ext p
  change (p.1 ∈ A ∧ HasDerivAt γ p.2 p.1) ↔ (p.1 ∈ A ∧ p.2 ∈ univ) ∧ ∀ i, agrees i p
  simp only [mem_univ, and_true, hasDerivAt_pi, agrees, and_congr_right_iff]
  intro hp
  simp only [hp, true_and]

/-- The differentiability locus of a definable curve in an open domain is definable. -/
theorem definableDifferentiableAtLocus_curve (S : OMinStructure) {n : ℕ} {A : Set ℝ} {γ : ℝ → Rn n}
    (hA : DefinableSetOf S.Definable A) (hOpen : IsOpen A) (hγ : S.DefinableMap A γ) :
    DefinableSetOf S.Definable {t ∈ A | DifferentiableAt ℝ γ t} := by
  have h := S.definable_existsLast (P := fun t v => t ∈ A ∧ HasDerivAt γ v t)
    (S.definableHasDerivAt_curve hA hOpen hγ)
  convert h using 1
  ext t
  exact ⟨fun h => ⟨deriv γ t, h.1, h.2.hasDerivAt⟩, fun ⟨_, ht, hd⟩ => ⟨ht, hd.differentiableAt⟩⟩

/-- The velocity of a definable curve is definable on its differentiability locus. -/
theorem definableMap_deriv_curve (S : OMinStructure) {n : ℕ} {A : Set ℝ} {γ : ℝ → Rn n}
    (hA : DefinableSetOf S.Definable A) (hOpen : IsOpen A) (hγ : S.DefinableMap A γ) :
    S.DefinableMap {t ∈ A | DifferentiableAt ℝ γ t} (deriv γ) := by
  have he : rawGraph {t ∈ A | DifferentiableAt ℝ γ t} (deriv γ) =
      {p : ℝ × Rn n | p.1 ∈ A ∧ HasDerivAt γ p.2 p.1} := by
    ext ⟨t, v⟩
    change ((t ∈ A ∧ DifferentiableAt ℝ γ t) ∧ v = deriv γ t) ↔ t ∈ A ∧ HasDerivAt γ v t
    exact ⟨fun ⟨⟨ht, hd⟩, hv⟩ => ⟨ht, hv.symm ▸ hd.hasDerivAt⟩,
      fun ⟨ht, hd⟩ => ⟨⟨ht, hd.differentiableAt⟩, hd.deriv.symm⟩⟩
  change DefinableSetOf S.Definable (rawGraph _ _)
  rw [he]
  exact S.definableHasDerivAt_curve hA hOpen hγ

end LeanOMIN.OMinStructure
