import LeanOMIN.Chapter3.ClosureDimension
import LeanOMIN.Chapter3.FiberDimensionComparison
import LeanOMIN.Chapter2.MultiCoordinateSplit

open Set Function

namespace LeanOMIN.OMinStructure

/-- The dimension of a coordinate fiber is bounded by the dimension of the
whole definable set. -/
theorem dim_coordinateFiber_le (S : OMinStructure) {m n : ℕ} {A : Set (Rn (m + n))}
    (hA : S.Definable A) (t : Rn m) : S.dim (coordinateFiber t A) ≤ S.dim A := by
  let B := coordinateFiber t A
  let f (z : Rn n) := Fin.append t z
  have hB : S.Definable B := S.definableCoordinateFiber hA t
  have hId : S.DefinableMap B (id : Rn n → Rn n) :=
    S.definableMap_coordinateEmbedding (Function.Embedding.refl (Fin n)) hB
  have hf : S.DefinableMap B f := definableMap_append (S.definable_const B t hB) hId
  have hi : Injective f := by
    intro x y he
    have hh := congrArg (splitAtEquiv m n) he
    simpa only [f, splitAtEquiv_fin_append, Prod.mk.injEq, true_and] using hh
  have hSub : f '' B ⊆ A := by
    rintro z ⟨y, hy, rfl⟩
    exact hy
  rw [← S.dim_image_eq hf hi.injOn]
  exact dim_mono hSub

/-- Thin fibers above a one-dimensional parameter imply that the total set
has dimension at most the fiber ambient dimension. -/
theorem dim_le_of_thin_lineFibers (S : OMinStructure) {n : ℕ} {A : Set (Rn (1 + n))}
    (hA : S.Definable A) (hThin : ∀ t : Rn 1, S.dim (coordinateFiber t A) < (n : WithBot ℕ)) :
    S.dim A ≤ (n : WithBot ℕ) := by
  rcases A.eq_empty_or_nonempty with rfl | hNe
  · rw [S.dim_empty]
    exact bot_le
  have hlt : S.dim A < S.dim (univ : Set (Rn (1 + n))) := by
    apply S.dim_lt_of_coordinateFiber_dim_lt S.definable_univ hA (by simp)
    intro t _
    have hEq : coordinateFiber t (univ : Set (Rn (1 + n))) = univ := by ext x; simp [coordinateFiber]
    rw [hEq, S.dim_univ]
    exact hThin t
  rw [S.dim_univ] at hlt
  obtain ⟨d, hDim, _⟩ := exists_dim_eq (S := S) hNe
  rw [hDim] at hlt ⊢
  have hNat : d < 1 + n := WithBot.coe_lt_coe.mp hlt
  have hdle : d ≤ n := by omega
  exact WithBot.coe_le_coe.mpr hdle

/-- Coste, Lemma 4.7. Closing a definable family over a line whose fibers are
all lower-dimensional preserves that property at every parameter. -/
theorem dim_coordinateFiber_closure_lt (S : OMinStructure) {n : ℕ}
    {A : Set (Rn (1 + n))} (hA : S.Definable A)
    (hThin : ∀ t : Rn 1, S.dim (coordinateFiber t A) < (n : WithBot ℕ)) (t : Rn 1) :
    S.dim (coordinateFiber t (closure A)) < (n : WithBot ℕ) := by
  rcases A.eq_empty_or_nonempty with rfl | hNe
  · simpa only [closure_empty] using hThin t
  let B := closure A \ A
  have hB : S.Definable B := S.definable_inter (S.definableClosure hA) (S.definable_compl hA)
  have hLt : S.dim B < (n : WithBot ℕ) :=
    (S.dim_closure_diff_lt hA hNe).trans_le (S.dim_le_of_thin_lineFibers hA hThin)
  have hULt : S.dim (coordinateFiber t B) < (n : WithBot ℕ) :=
    (S.dim_coordinateFiber_le hB t).trans_lt hLt
  have hEq : coordinateFiber t (closure A) = coordinateFiber t A ∪ coordinateFiber t B := by
    ext x
    change Fin.append t x ∈ closure A ↔ Fin.append t x ∈ A ∨
      (Fin.append t x ∈ closure A ∧ Fin.append t x ∉ A)
    constructor
    · intro h
      by_cases hx : Fin.append t x ∈ A
      · exact Or.inl hx
      · exact Or.inr ⟨h, hx⟩
    · rintro (h | ⟨h, _⟩)
      · exact subset_closure h
      · exact h
  rw [hEq, S.dim_union (S.definableCoordinateFiber hA t) (S.definableCoordinateFiber hB t)]
  exact max_lt (hThin t) hULt

/-- A family of total dimension at most the fiber ambient dimension has
only finitely many full-dimensional fibers over a line. -/
theorem finite_fullDimensional_lineFibers (S : OMinStructure) {n : ℕ}
    {A : Set (Rn (1 + n))} (hA : S.Definable A) (hDim : S.dim A ≤ (n : WithBot ℕ)) :
    {t : Rn 1 | S.dim (coordinateFiber t A) = (n : WithBot ℕ)}.Finite := by
  let C := {t : Rn 1 | S.dim (coordinateFiber t A) = (n : WithBot ℕ)}
  have hC : S.Definable C := S.definable_dim_coordinateFiber_eq hA _
  by_contra hFin
  change ¬ C.Finite at hFin
  have hNe : C.Nonempty := by
    by_contra h
    apply hFin
    rw [not_nonempty_iff_eq_empty.mp h]
    exact Set.finite_empty
  obtain ⟨d, hd, _⟩ := exists_dim_eq (S := S) hNe
  have hdLe : d ≤ 1 := by
    have h : S.dim C ≤ ((1 : ℕ) : WithBot ℕ) := dim_le_ambient
    rw [hd] at h
    exact WithBot.coe_le_coe.mp h
  have hdNe : d ≠ 0 := by
    intro h
    rw [h] at hd
    exact hFin ((S.dim_eq_zero_iff hC).mp hd).2
  have he : d = 1 := by omega
  have hF := S.dim_inter_fiberDimensionLevel hA (n : WithBot ℕ)
  change S.dim (A ∩ rawProdSet 1 n C univ) = S.dim C + (n : WithBot ℕ) at hF
  rw [hd, he] at hF
  change S.dim (A ∩ rawProdSet 1 n C univ) = ((1 + n : ℕ) : WithBot ℕ) at hF
  have hLe : S.dim (A ∩ rawProdSet 1 n C univ) ≤ (n : WithBot ℕ) := (dim_mono inter_subset_left).trans hDim
  rw [hF] at hLe
  have hn : (1 + n : ℕ) ≤ n := WithBot.coe_le_coe.mp hLe
  omega

end LeanOMIN.OMinStructure
