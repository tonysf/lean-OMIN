import LeanOMIN.Chapter3.ClosureDimension
import LeanOMIN.Chapter6.CoordinatePartials

open Set

namespace LeanOMIN.OMinStructure

/-- A finite intersection of definable sets is definable. -/
theorem definable_iInter_fin (S : OMinStructure) {n m : ℕ} {B : Fin m → Set (Rn n)}
    (hB : ∀ i, S.Definable (B i)) : S.Definable (⋂ i, B i) := by
  have he : (⋂ i, B i) = {x | ∀ i, x ∈ B i} := by ext x; exact mem_iInter
  rw [he]
  exact S.definable_setOf_forall hB

/-- A finite union of definable sets is definable. -/
theorem definable_iUnion_fin (S : OMinStructure) {n m : ℕ} {B : Fin m → Set (Rn n)}
    (hB : ∀ i, S.Definable (B i)) : S.Definable (⋃ i, B i) := by
  simpa only [compl_iInter, compl_compl] using
    S.definable_compl (S.definable_iInter_fin fun i => S.definable_compl (hB i))

/-- A finite union of sets of dimension below the ambient dimension still
has dimension below the ambient dimension. -/
theorem dim_iUnion_fin_lt_ambient (S : OMinStructure) {n m : ℕ} {B : Fin m → Set (Rn n)}
    (hB : ∀ i, S.Definable (B i)) (hDim : ∀ i, S.dim (B i) < (n : WithBot ℕ)) :
    S.dim (⋃ i, B i) < (n : WithBot ℕ) := by
  let L := List.ofFn B
  have he : (⋃ i, B i) = ⋃₀ {C | C ∈ L} := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨B i, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩
    · rintro ⟨C, hC, hx⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hC
      exact mem_iUnion_of_mem i hx
  have hL : ∀ C ∈ L, S.Definable C := by
    intro C hC
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hC
    exact hB i
  rw [he]
  apply lt_of_not_ge
  intro h
  obtain ⟨C, hC, hInj⟩ := (S.injectsRn_sUnion_list_iff hL).mp (S.coe_le_dim_iff.mp h)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hC
  exact (not_le_of_gt (hDim i)) (S.coe_le_dim_iff.mpr hInj)

/-- The coordinate derivatives of a definable map all exist on a definable
open subset whose complement in the domain has smaller dimension than the ambient space. -/
theorem exists_open_coordinatePartials (S : OMinStructure) {n : ℕ} {A : Set (Rn n)} {f : Rn n → ℝ}
    (hA : S.Definable A) (hOpen : IsOpen A) (hf : S.DefinableMap A f) :
    ∃ V : Set (Rn n), V ⊆ A ∧ S.Definable V ∧ IsOpen V ∧ S.dim (A \ V) < (n : WithBot ℕ) ∧
      ∀ i : Fin n, S.DefinableMap V (coordinatePartial f i) ∧
        ∀ x ∈ V, HasCoordinatePartial f i x (coordinatePartial f i x) := by
  let good (i : Fin n) := {x ∈ A | DifferentiableAt ℝ (fun t => f (Function.update x i t)) (x i)}
  let bad (i : Fin n) := {x ∈ A | ¬ DifferentiableAt ℝ (fun t => f (Function.update x i t)) (x i)}
  have hBad (i : Fin n) : S.Definable (bad i) := by
    have he : bad i = A \ good i := by ext x; simp [bad, good]
    rw [he]
    exact S.definable_inter hA (S.definable_compl (S.definableCoordinatePartialLocus hA hOpen hf i))
  let B := ⋃ i, closure (bad i)
  have hClosed : IsClosed B := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hB : S.Definable B := S.definable_iUnion_fin fun i => S.definableClosure (hBad i)
  have hBDim : S.dim B < (n : WithBot ℕ) := by
    apply S.dim_iUnion_fin_lt_ambient (fun i => S.definableClosure (hBad i))
    intro i
    rw [S.dim_closure (hBad i)]
    exact (S.dim_lt_ambient_iff (hBad i)).mpr (S.interior_not_coordinatePartial_eq_empty hf i)
  let V := A \ B
  have hV : S.Definable V := S.definable_inter hA (S.definable_compl hB)
  have hdiff : A \ V ⊆ B := by
    intro x hx
    by_contra h
    exact hx.2 ⟨hx.1, h⟩
  refine ⟨V, diff_subset, hV, hOpen.sdiff hClosed, (S.dim_mono hdiff).trans_lt hBDim, ?_⟩
  intro i
  have hGood : V ⊆ good i := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    by_contra hd
    exact hx.2 (mem_iUnion_of_mem i (subset_closure (show x ∈ bad i from ⟨hx.1, hd⟩)))
  exact ⟨S.definable_restrict hGood hV (S.definableMap_coordinatePartial hA hOpen hf i),
    fun _ hx => (hGood hx).2.hasDerivAt⟩

/-- A definable scalar map on an open domain is continuous on a definable
open subset with complement of smaller ambient dimension. -/
theorem exists_open_continuousOn_small_complement (S : OMinStructure) {n : ℕ}
    {A : Set (Rn n)} {f : Rn n → ℝ} (hA : S.Definable A) (hf : S.DefinableMap A f) :
    ∃ V : Set (Rn n), V ⊆ A ∧ S.Definable V ∧ IsOpen V ∧
      S.dim (A \ V) < (n : WithBot ℕ) ∧ ContinuousOn f V := by
  let good := {x ∈ A | ContinuousWithinAt f A x}
  let V := interior good
  have hV : S.Definable V := S.definableInterior (S.definableContinuousWithinAtLocus hf)
  have hVSub : V ⊆ A := fun _ hx => (interior_subset hx : _ ∈ good).1
  have hRem : S.Definable (A \ V) := S.definable_inter hA (S.definable_compl hV)
  refine ⟨V, hVSub, hV, isOpen_interior, (S.dim_lt_ambient_iff hRem).mpr ?_,
    fun _ hx => (interior_subset hx : _ ∈ good).2.mono hVSub⟩
  by_contra h
  let U := interior (A \ V)
  have hU : S.Definable U := S.definableInterior hRem
  have hUsub : U ⊆ A := interior_subset.trans diff_subset
  have hfU := S.definable_restrict hUsub hU hf
  obtain ⟨W, hWU, _, hWOpen, hWne, hWCont⟩ :=
    (S.chapter2 n).1 hU hfU isOpen_interior (nonempty_iff_ne_empty.mpr h)
  have hWGood : W ⊆ good := fun x hx =>
    ⟨hUsub (hWU hx), ((hWCont x hx).continuousAt (hWOpen.mem_nhds hx)).continuousWithinAt⟩
  obtain ⟨x, hx⟩ := hWne
  exact (interior_subset (hWU hx) : x ∈ A \ V).2 (interior_maximal hWGood hWOpen hx)

end LeanOMIN.OMinStructure
