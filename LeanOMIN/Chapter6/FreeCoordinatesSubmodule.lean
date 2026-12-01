import LeanOMIN.Chapter6.ManifoldRegularProjection
import Mathlib.LinearAlgebra.Dual.Lemmas

open Set Function

namespace LeanOMIN

/-- Every subspace of a finite coordinate space has an injective
projection onto as many coordinate axes as its dimension. -/
theorem exists_freeCoordinates_submodule {n : ℕ} (K : Submodule ℝ (Rn n)) :
    ∃ e : Fin (Module.finrank ℝ K) ↪ Fin n,
      ∀ x : Rn n, x ∈ K → freeCoordinateProjection e x = 0 → x = 0 := by
  classical
  let B := (Pi.basisFun ℝ (Fin n)).dualBasis
  let R := K.subtype.dualMap
  let v : Fin n → Module.Dual ℝ K := R ∘ B
  have hR : Surjective R := LinearMap.dualMap_surjective_of_injective K.injective_subtype
  have hvEval (i : Fin n) (w : K) : v i w = (w : Rn n) i := by
    change B i (w : Rn n) = (w : Rn n) i
    rw [Module.Basis.dualBasis_apply, Pi.basisFun_repr]
  have hSpan : Submodule.span ℝ (range v) = ⊤ := by
    rw [show v = R ∘ B by rfl, Set.range_comp, ← LinearMap.map_span, B.span_eq,
      Submodule.map_top, LinearMap.range_eq_top.mpr hR]
  obtain ⟨I, a, ha, hASpan, hLI⟩ := exists_linearIndependent' ℝ v
  letI : Finite I := Finite.of_injective a ha
  letI : Fintype I := Fintype.ofFinite I
  have hTop : Submodule.span ℝ (range (v ∘ a)) = ⊤ := hASpan.trans hSpan
  let D := Module.Basis.mk hLI hTop.ge
  have hCard : Fintype.card I = Module.finrank ℝ K := by
    rw [← Module.finrank_eq_card_basis D, Subspace.dual_finrank_eq]
  let q : Fin (Module.finrank ℝ K) ≃ I := (Fintype.equivFinOfCardEq hCard).symm
  let e : Fin (Module.finrank ℝ K) ↪ Fin n := q.toEmbedding.trans ⟨a, ha⟩
  refine ⟨e, fun x hx hZero => ?_⟩
  let w : K := ⟨x, hx⟩
  let Z := ((Module.Dual.eval ℝ K) w).ker
  have hZ : Submodule.span ℝ (range (v ∘ a)) ≤ Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change v (a i) w = 0
    rw [hvEval]
    have he := congrArg (fun p : Rn (Module.finrank ℝ K) => p (q.symm i)) hZero
    change x (a (q (q.symm i))) = 0 at he
    simpa only [Equiv.apply_symm_apply] using he
  funext i
  have hi : v i ∈ Submodule.span ℝ (range (v ∘ a)) := by rw [hTop]; exact Submodule.mem_top
  have he : v i w = 0 := hZ hi
  rwa [hvEval] at he

/-- A surjective coordinate-space linear map becomes a linear
equivalence when paired with free coordinates on its kernel. -/
theorem exists_equiv_prod_freeCoordinates_of_surjective {m n : ℕ} (L : Rn n →L[ℝ] Rn m)
    (hL : Surjective L) :
    ∃ (e : Fin (n - m) ↪ Fin n) (E : Rn n ≃L[ℝ] Rn (n - m) × Rn m),
      ∀ x, E x = (freeCoordinateProjection e x, L x) := by
  let K := L.toLinearMap.ker
  have hDim := L.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hL, finrank_top ℝ (Rn m), Module.finrank_fin_fun,
    Module.finrank_fin_fun] at hDim
  have hK : Module.finrank ℝ K = n - m := by dsimp [K]; omega
  have hE := exists_freeCoordinates_submodule K
  rw [hK] at hE
  obtain ⟨e, he⟩ := hE
  let P := (freeCoordinateProjection e).prod L
  have hInj : Injective P.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hf := congrArg (fun t : Rn (n - m) × Rn m => t.1) hx
    have hl := congrArg (fun t : Rn (n - m) × Rn m => t.2) hx
    exact he x hl hf
  have hFin : Module.finrank ℝ (Rn n) = Module.finrank ℝ (Rn (n - m) × Rn m) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, Module.finrank_fin_fun]
    omega
  have hSurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hFin).mp hInj
  exact ⟨e, (LinearEquiv.ofBijective P.toLinearMap ⟨hInj, hSurj⟩).toContinuousLinearEquiv, fun _ => rfl⟩

end LeanOMIN
