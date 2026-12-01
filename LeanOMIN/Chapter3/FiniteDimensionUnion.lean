import LeanOMIN.Chapter3.DimensionValue

open Set

namespace LeanOMIN.OMinStructure

theorem definable_iUnion_finite (S : OMinStructure) {ι : Type*} [Finite ι] {n : ℕ}
    {B : ι → Set (Rn n)} (hB : ∀ i, S.Definable (B i)) :
    S.Definable (⋃ i, B i) := by
  have he : (⋂ i, (B i)ᶜ) = {x | ∀ i, x ∈ (B i)ᶜ} := by ext x; exact mem_iInter
  have hI : S.Definable (⋂ i, (B i)ᶜ) :=
    he ▸ S.definable_setOf_forall (fun i => S.definable_compl (hB i))
  simpa only [compl_iInter, compl_compl] using S.definable_compl hI

/-- A finite union of definable sets of dimension less than a given
natural number has dimension less than that number. -/
theorem dim_iUnion_finite_lt (S : OMinStructure) {ι : Type*} [Finite ι] {n d : ℕ}
    {B : ι → Set (Rn n)} (hB : ∀ i, S.Definable (B i)) (hDim : ∀ i, S.dim (B i) < (d : WithBot ℕ)) :
    S.dim (⋃ i, B i) < (d : WithBot ℕ) := by
  classical
  letI := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let L := List.ofFn (B ∘ e.symm)
  have he : (⋃ i, B i) = ⋃₀ {C | C ∈ L} := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      refine ⟨B i, List.mem_ofFn.mpr ⟨e i, ?_⟩, hi⟩
      simp
    · rintro ⟨C, hC, hx⟩
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hC
      exact mem_iUnion_of_mem (e.symm j) hx
  have hL : ∀ C ∈ L, S.Definable C := by
    intro C hC
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hC
    exact hB (e.symm j)
  rw [he]
  apply lt_of_not_ge
  intro h
  obtain ⟨C, hC, hInj⟩ := (S.injectsRn_sUnion_list_iff hL).mp (S.coe_le_dim_iff.mp h)
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hC
  exact (not_le_of_gt (hDim (e.symm j))) (S.coe_le_dim_iff.mpr hInj)

theorem definable_biUnion_finite (S : OMinStructure) {ι : Type*} {n : ℕ}
    {I : Set ι} (hI : I.Finite) {B : ι → Set (Rn n)} (hB : ∀ i ∈ I, S.Definable (B i)) :
    S.Definable (⋃ i ∈ I, B i) := by
  letI : Finite I := hI.to_subtype
  have h := S.definable_iUnion_finite (B := fun i : I => B i.val) fun i => hB i.val i.property
  simpa only [iUnion_subtype] using h

theorem dim_biUnion_finite_lt (S : OMinStructure) {ι : Type*} {n d : ℕ}
    {I : Set ι} (hI : I.Finite) {B : ι → Set (Rn n)}
    (hB : ∀ i ∈ I, S.Definable (B i)) (hDim : ∀ i ∈ I, S.dim (B i) < (d : WithBot ℕ)) :
    S.dim (⋃ i ∈ I, B i) < (d : WithBot ℕ) := by
  letI : Finite I := hI.to_subtype
  have h := S.dim_iUnion_finite_lt (B := fun i : I => B i.val)
    (fun i => hB i.val i.property) (fun i => hDim i.val i.property)
  simpa only [iUnion_subtype] using h

end LeanOMIN.OMinStructure
