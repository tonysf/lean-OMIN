import LeanOMIN.Chapter6.CoordinatePartials

open Set

namespace LeanOMIN.OMinStructure

private theorem isOpen_encodeSet_real_pair {A : Set (ℝ × ℝ)} (hA : IsOpen A) :
    IsOpen (encodeSet (ℝ × ℝ) A) := by
  change IsOpen ((fun z : Rn 2 => (z 0, z 1)) ⁻¹' A)
  exact hA.preimage ((continuous_apply 0).prodMk (continuous_apply 1))

/-- In a definable two-parameter scalar map on an open domain, existence of
the derivative in the first variable is a definable relation. -/
theorem definableDifferentiableAt_fst (S : OMinStructure) {A : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} (hA : DefinableSetOf S.Definable A) (hOpen : IsOpen A)
    (hf : S.DefinableMap A f) :
    DefinableSetOf S.Definable {p ∈ A | DifferentiableAt ℝ (fun x => f (x, p.2)) p.1} := by
  let g (z : Rn 2) := f ((RnEncoding.equiv (α := ℝ × ℝ)).symm z)
  have hg : S.DefinableMap (encodeSet (ℝ × ℝ) A) g := hf
  exact S.definableCoordinatePartialLocus hA (isOpen_encodeSet_real_pair hOpen) hg (0 : Fin 2)

/-- The first-variable derivative on an open definable domain is definable,
with Mathlib's default value of zero at points where it does not exist. -/
theorem definableMap_deriv_fst (S : OMinStructure) {A : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} (hA : DefinableSetOf S.Definable A) (hOpen : IsOpen A)
    (hf : S.DefinableMap A f) : S.DefinableMap A (fun p => deriv (fun x => f (x, p.2)) p.1) := by
  let diff (p : ℝ × ℝ) := DifferentiableAt ℝ (fun x => f (x, p.2)) p.1
  let firstDeriv (p : ℝ × ℝ) := deriv (fun x => f (x, p.2)) p.1
  let Good := {p ∈ A | diff p}
  have hGood : DefinableSetOf S.Definable Good := S.definableDifferentiableAt_fst hA hOpen hf
  let g (z : Rn 2) := f ((RnEncoding.equiv (α := ℝ × ℝ)).symm z)
  have hg : S.DefinableMap (encodeSet (ℝ × ℝ) A) g := hf
  have hDeriv : S.DefinableMap Good firstDeriv :=
    S.definableMap_coordinatePartial hA (isOpen_encodeSet_real_pair hOpen) hg (0 : Fin 2)
  let Bad := A \ Good
  have hBad : DefinableSetOf S.Definable Bad := S.definable_inter hA (S.definable_compl hGood)
  have hZero : S.DefinableMap Bad (fun _ => (0 : ℝ)) := S.definable_const _ 0 hBad
  have hDisj : Disjoint Good Bad := disjoint_sdiff_right
  have hCover : Good ∪ Bad = A := by
    ext p
    simp only [Good, Bad, mem_union, mem_diff, mem_setOf_eq]
    tauto
  have hBoth := S.definable_piecewise hDisj hGood hBad hDeriv hZero
  rw [hCover] at hBoth
  change S.Definable (encodeSet ((ℝ × ℝ) × ℝ) (rawGraph A firstDeriv))
  change S.Definable (encodeSet ((ℝ × ℝ) × ℝ) (rawGraph A (piecewiseOn Good firstDeriv (fun _ => 0)))) at hBoth
  convert hBoth using 1
  ext z
  let p := (RnEncoding.equiv (α := (ℝ × ℝ) × ℝ)).symm z
  change (p.1 ∈ A ∧ p.2 = firstDeriv p.1) ↔
    (p.1 ∈ A ∧ p.2 = piecewiseOn Good firstDeriv (fun _ => 0) p.1)
  apply and_congr_right
  intro hp
  by_cases h : p.1 ∈ Good
  · rw [piecewiseOn_of_mem h]
  rw [piecewiseOn_of_not_mem h, show firstDeriv p.1 = 0 from
    deriv_zero_of_not_differentiableAt (fun hd => h ⟨hp, hd⟩)]

end LeanOMIN.OMinStructure
