import LeanOMIN.Chapter2.BandHomeomorph
import LeanOMIN.Ominimal.RealField

open Set Function

namespace LeanOMIN

/-- Encoding a scalar value in `Rn 1` preserves its definable graph. -/
theorem OMinStructure.definableMap_scalarToRn1_iff {S : OMinStructure}
    {α : Type} [RnEncoding α] {A : Set α} {f : α → ℝ} :
    S.DefinableMap A (fun x => scalarToRn1 (f x)) ↔ S.DefinableScalarMap A f := by
  have hgraph : encodeSet (α × Rn 1) (rawGraph A (fun x => scalarToRn1 (f x))) =
      encodeSet (α × ℝ) (rawGraph A f) := by
    ext z
    let p := splitAtEquiv (RnEncoding.dim α) 1 z
    let x := (RnEncoding.equiv (α := α)).symm p.1
    change (x ∈ A ∧ p.2 = scalarToRn1 (f x)) ↔ (x ∈ A ∧ rn1ToScalar p.2 = f x)
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro hy
      rw [hy, rn1ToScalar_scalarToRn1]
    · intro hy
      rw [← hy, scalarToRn1_rn1ToScalar]
  change S.Definable (encodeSet (α × Rn 1) (rawGraph A (fun x => scalarToRn1 (f x)))) ↔
    S.Definable (encodeSet (α × ℝ) (rawGraph A f))
  rw [hgraph]

private theorem definable_scalarAffine {S : OMinStructure} {m : ℕ} {A : Set (Rn m)}
    {f : Rn m → ℝ} (hf : S.DefinableScalarMap A f) (a c : ℝ) :
    S.DefinableScalarMap A (fun x => a * f x + c) :=
  S.definable_comp hf (S.definableRealAffine a c) (mapsTo_univ _ _)

namespace SplitCellOf

private def ofBandSelector {S : OMinStructure} {m : ℕ}
    (base : CellOf S.Definable m) (core : CellOf S.Definable (m + 1))
    {f : Rn m → ℝ} (hf : S.DefinableScalarMap base.carrier f)
    (hproj : prefixProjection m 1 core.carrier = base.carrier)
    (hmem : ∀ x ∈ base.carrier, Fin.append x (scalarToRn1 (f x)) ∈ core.carrier) :
    SplitCellOf S.Definable m 1 where
  core := core
  domain := base.carrier
  domain_definable := base.definable
  selector := fun x => scalarToRn1 (f x)
  selector_definable := OMinStructure.definableMap_scalarToRn1_iff.mpr hf
  selector_mem := fun {x} hx => hmem x hx
  domain_eq_projection x := by
    change x ∈ base.carrier ↔ x ∈ prefixProjection m 1 core.carrier
    rw [hproj]

/-- In a bounded band, select the midpoint of each nonempty fiber. -/
noncomputable def boundedBand {S : OMinStructure} [DefinableRealField S] {m : ℕ}
    (base : CellOf S.Definable m) {f g : Rn m → ℝ}
    (hf : S.DefinableScalarMap base.carrier f) (hg : S.DefinableScalarMap base.carrier g)
    (hfcont : ContinuousOn f base.carrier) (hgcont : ContinuousOn g base.carrier)
    (hlt : ∀ x ∈ base.carrier, f x < g x) : SplitCellOf S.Definable m 1 := by
  have hmid : S.DefinableScalarMap base.carrier (fun x => (f x + g x) / 2) := by
    simpa only [add_zero, div_eq_inv_mul] using
      definable_scalarAffine (OMinStructure.definableMap_add hf hg) ((2 : ℝ)⁻¹) 0
  refine ofBandSelector base (base.boundedBand hf hg hfcont hgcont hlt) hmid
    (prefixProjection_boundedBand_of_lt hlt) ?_
  intro x hx
  have h := hlt x hx
  exact fin_append_mem_boundedBand.mpr ⟨hx, by linarith, by linarith⟩

/-- In a band with a lower endpoint, select the endpoint plus one. -/
noncomputable def halfInfiniteBand {S : OMinStructure} {m : ℕ}
    (base : CellOf S.Definable m) {f : Rn m → ℝ}
    (hf : S.DefinableScalarMap base.carrier f) (hfcont : ContinuousOn f base.carrier) :
    SplitCellOf S.Definable m 1 := by
  have hsel : S.DefinableScalarMap base.carrier (fun x => f x + 1) := by
    simpa only [one_mul] using definable_scalarAffine hf 1 1
  refine ofBandSelector base (base.halfInfiniteBand hf hfcont) hsel
    (prefixProjection_halfInfiniteBand base.carrier f) ?_
  intro x hx
  exact fin_append_mem_halfInfiniteBand.mpr ⟨hx, by linarith⟩

/-- In a band with an upper endpoint, select the endpoint minus one. -/
noncomputable def belowBand {S : OMinStructure} {m : ℕ} (base : CellOf S.Definable m)
    {g : Rn m → ℝ} (hg : S.DefinableScalarMap base.carrier g)
    (hgcont : ContinuousOn g base.carrier) : SplitCellOf S.Definable m 1 := by
  have hsel : S.DefinableScalarMap base.carrier (fun x => g x - 1) := by
    simpa only [one_mul, sub_eq_add_neg] using definable_scalarAffine hg 1 (-1)
  refine ofBandSelector base (base.belowBand hg hgcont) hsel
    (prefixProjection_belowBand base.carrier g) ?_
  intro x hx
  exact fin_append_mem_belowBand.mpr ⟨hx, by linarith⟩

/-- In a band with full fibers, select zero. -/
def fullBand {S : OMinStructure} {m : ℕ} (base : CellOf S.Definable m) :
    SplitCellOf S.Definable m 1 :=
  ofBandSelector base base.fullBand (S.definable_const _ (0 : ℝ) base.definable)
    (prefixProjection_fullBand base.carrier) (fun _ hx => fin_append_mem_fullBand.mpr hx)

end SplitCellOf

end LeanOMIN
