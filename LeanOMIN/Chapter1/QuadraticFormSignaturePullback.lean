import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Inertia under surjective pullback

Pulling a quadratic form back along a surjective linear map preserves its
positive and negative indices. Every definite subspace maps injectively,
and a linear section gives the reverse inequality.
-/

open QuadraticMap

namespace LeanOMIN

variable {K M N : Type*} [Field K] [LinearOrder K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  [AddCommGroup N] [Module K N] [FiniteDimensional K N]

theorem sigPos_comp_le (Q : QuadraticForm K N) (f : M →ₗ[K] N) :
    sigPos (Q.comp f) ≤ sigPos Q := by
  obtain ⟨V, hRank, hV⟩ := exists_finrank_eq_sigPos_and_posDef (Q.comp f)
  have hInj : Function.Injective (f.comp V.subtype) := by
    intro x y he
    by_contra hn
    have hz : x - y ≠ 0 := sub_ne_zero.mpr hn
    have hp := hV (x - y) hz
    change 0 < Q (f ((x : M) - y)) at hp
    change f (x : M) = f (y : M) at he
    rw [map_sub, he, sub_self, map_zero] at hp
    exact (lt_irrefl _ hp)
  have hEq : Module.finrank K V = Module.finrank K (V.map f) := by
    have h := (LinearEquiv.ofInjective (f.comp V.subtype) hInj).finrank_eq
    rwa [LinearMap.range_comp, Submodule.range_subtype] at h
  have hMap : (Q.restrict (V.map f)).PosDef := by
    rintro ⟨y, hy⟩ hne
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    refine hV ⟨x, hx⟩ (fun he => ?_)
    apply hne
    apply Subtype.ext
    change f x = 0
    rw [show x = 0 from congrArg Subtype.val he, map_zero]
  rw [← hRank, hEq]
  exact le_sigPos_of_posDef Q hMap

theorem sigPos_comp_eq_of_surjective (Q : QuadraticForm K N) (f : M →ₗ[K] N)
    (hf : Function.Surjective f) : sigPos (Q.comp f) = sigPos Q := by
  apply (sigPos_comp_le Q f).antisymm
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have hQ : (Q.comp f).comp g = Q := by
    ext x
    change Q ((f.comp g) x) = Q x
    rw [hg, LinearMap.id_apply]
  calc
    sigPos Q = sigPos ((Q.comp f).comp g) := congrArg sigPos hQ.symm
    _ ≤ sigPos (Q.comp f) := sigPos_comp_le (Q.comp f) g

theorem sigNeg_comp_eq_of_surjective (Q : QuadraticForm K N) (f : M →ₗ[K] N)
    (hf : Function.Surjective f) : sigNeg (Q.comp f) = sigNeg Q := by
  rw [← sigPos_neg, ← sigPos_neg]
  have h : -(Q.comp f) = (-Q).comp f := by ext x; rfl
  rw [h, sigPos_comp_eq_of_surjective (-Q) f hf]

end LeanOMIN
