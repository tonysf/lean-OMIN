import LeanOMIN.Chapter5.DefinableTypes
import LeanOMIN.Chapter5.GenericFibers

open Set Filter

namespace LeanOMIN.DefinableType

variable {S : OMinStructure} {m n : ℕ}

instance (p : DefinableType S m) : DecidesDefinable S p.toFilter where
  neBot := p.toFilter_neBot
  mem_or_compl_mem := p.mem_or_compl_mem_toFilter

/-- Coste's ordered field of definable germs at the type `p`. -/
abbrev GermField (p : DefinableType S m) := DefinableGerm S p.toFilter

/-- The fiber of a definable family at a definable type. -/
abbrev fiber (p : DefinableType S m) (X : Set (Rn m × Rn n)) :
    Set (Fin n → p.GermField) := DefinableGerm.genericFiber S p.toFilter X

theorem toFilter_principal (x : Rn m) : (principal S x).toFilter = pure x := by
  ext A
  rw [mem_toFilter_iff, Filter.mem_pure]
  refine ⟨?_, fun hx => ⟨{x}, (principal_large_iff x (S.definable_singleton x)).mpr rfl,
    singleton_subset_iff.mpr hx⟩⟩
  rintro ⟨B, hB, hSub⟩
  exact hSub ((principal_large_iff x ((principal S x).large_definable hB)).mp hB)

/-- At a principal type, the real constants exhaust the field of germs. -/
noncomputable def principalGermEquiv (S : OMinStructure) (x : Rn m) :
    ℝ ≃+* (principal S x).GermField := by
  let l := (principal S x).toFilter
  letI : l.NeBot := (principal S x).toFilter_neBot
  refine RingEquiv.ofBijective (DefinableGerm.ofReal S l) ⟨DefinableGerm.ofReal_injective, ?_⟩
  intro y
  obtain ⟨f, hf, rfl⟩ := DefinableGerm.exists_rep y
  refine ⟨f x, ?_⟩
  change DefinableGerm.ofFun (fun _ : Rn m => f x) (S.definable_const univ (f x) S.definable_univ) =
    DefinableGerm.ofFun f hf
  apply DefinableGerm.ofFun_eq_iff.mpr
  change ∀ᶠ t in (principal S x).toFilter, f x = f t
  rw [toFilter_principal, eventually_pure]

@[simp] theorem principalGermEquiv_apply (x : Rn m) (a : ℝ) :
    principalGermEquiv S x a = DefinableGerm.ofReal S (principal S x).toFilter a := rfl

theorem principalGermEquiv_le_iff (x : Rn m) {a b : ℝ} :
    principalGermEquiv S x a ≤ principalGermEquiv S x b ↔ a ≤ b := by
  letI := (principal S x).toFilter_neBot
  rw [principalGermEquiv_apply, principalGermEquiv_apply]
  exact DefinableGerm.ofReal_le_iff (S := S) (l := (principal S x).toFilter)

theorem mem_fiber_principal_iff (x : Rn m) (u : Rn n) {X : Set (Rn m × Rn n)} :
    (fun i => principalGermEquiv S x (u i)) ∈ (principal S x).fiber X ↔ (x, u) ∈ X := by
  let f : Rn m → Rn n := fun _ => u
  have hf : S.DefinableMap univ f := S.definable_const univ u S.definable_univ
  have he : (fun i => principalGermEquiv S x (u i)) =
      DefinableGerm.vectorOfFun (l := (principal S x).toFilter) f hf := by
    funext i
    rw [principalGermEquiv_apply]
    rfl
  rw [he]
  rw [DefinableGerm.vectorOfFun_mem_genericFiber_iff, toFilter_principal, eventually_pure]

end LeanOMIN.DefinableType
