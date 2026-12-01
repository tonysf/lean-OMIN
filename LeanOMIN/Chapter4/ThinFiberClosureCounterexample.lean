import LeanOMIN.Chapter4.ThinFiberClosure

open Set Function

namespace LeanOMIN

/-- The nonzero-base part of the multiplication graph, with the first two
coordinates treated as the parameter. -/
def multiplicationFiberFamily : Set (Rn (2 + 1)) :=
  {z | z 0 ≠ 0 ∧ z 1 = z 0 * z 2}

@[simp] theorem fin_append_mem_multiplicationFiberFamily {x : Rn 2} {y : Rn 1} :
    Fin.append x y ∈ multiplicationFiberFamily ↔ x 0 ≠ 0 ∧ x 1 = x 0 * y 0 := by
  change ((Fin.append x y) (Fin.castAdd 1 (0 : Fin 2)) ≠ 0 ∧
    (Fin.append x y) (Fin.castAdd 1 (1 : Fin 2)) =
      (Fin.append x y) (Fin.castAdd 1 (0 : Fin 2)) * (Fin.append x y) (Fin.natAdd 2 (0 : Fin 1))) ↔ _
  simp only [Fin.append_left, Fin.append_right]

theorem OMinStructure.definable_multiplicationFiberFamily (S : OMinStructure) :
    S.Definable multiplicationFiberFamily := by
  have hZero : S.Definable {z : Rn 3 | z 0 = 0} := by
    simpa only [mem_univ, true_and] using S.definable_eq_of_definableMaps
      (S.definableCoordinateEval (0 : Fin 3))
      (S.definable_const (univ : Set (Rn 3)) (0 : ℝ) S.definable_univ)
  have hMul : S.Definable {z : Rn 3 | z 1 = z 0 * z 2} := by
    simpa only [mem_univ, true_and] using S.definable_eq_of_definableMaps
      (S.definableCoordinateEval (1 : Fin 3))
      (OMinStructure.definableMap_mul
        (S.definableCoordinateEval (0 : Fin 3)) (S.definableCoordinateEval (2 : Fin 3)))
  exact S.definable_inter (S.definable_compl hZero) hMul

theorem subsingleton_coordinateFiber_multiplicationFiberFamily (x : Rn 2) :
    (coordinateFiber x multiplicationFiberFamily).Subsingleton := by
  intro u hu v hv
  obtain ⟨hu₀, huEq⟩ := fin_append_mem_multiplicationFiberFamily.mp hu
  obtain ⟨_, hvEq⟩ := fin_append_mem_multiplicationFiberFamily.mp hv
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi]
  exact mul_left_cancel₀ hu₀ (huEq.symm.trans hvEq)

theorem coordinateFiber_closure_multiplicationFiberFamily_zero :
    coordinateFiber (0 : Rn 2) (closure multiplicationFiberFamily) = univ := by
  apply eq_univ_of_forall
  intro y
  let p (r : ℝ) : Rn 2 := ![r, r * y 0]
  let g (r : ℝ) : Rn 3 := Fin.append (p r) y
  have hp : Continuous p := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    · exact continuous_id.mul continuous_const
  have hg : Continuous g := (Fin.appendHomeomorph (X := ℝ) 2 1).continuous.comp
    (hp.prodMk continuous_const)
  have hMaps : MapsTo g ({0} : Set ℝ)ᶜ multiplicationFiberFamily := by
    intro r hr
    change Fin.append (p r) y ∈ multiplicationFiberFamily
    rw [fin_append_mem_multiplicationFiberFamily]
    exact ⟨hr, rfl⟩
  have h0 : (0 : ℝ) ∈ closure ({0} : Set ℝ)ᶜ := by
    rw [closure_compl_singleton]
    exact mem_univ _
  have hp0 : p 0 = 0 := by
    funext i
    fin_cases i <;> simp [p]
  have hg0 := hMaps.closure hg h0
  change Fin.append (p 0) y ∈ closure multiplicationFiberFamily at hg0
  rw [hp0] at hg0
  exact hg0

/-- With two parameter coordinates, closing a definable family can turn
subsingleton fibers into a full-dimensional fiber. -/
theorem OMinStructure.exists_twoParameter_thinFiberClosure_counterexample (S : OMinStructure) :
    ∃ A : Set (Rn (2 + 1)), S.Definable A ∧
      (∀ x : Rn 2, S.dim (coordinateFiber x A) < (1 : WithBot ℕ)) ∧
      S.dim (coordinateFiber (0 : Rn 2) (closure A)) = (1 : WithBot ℕ) := by
  have hA := S.definable_multiplicationFiberFamily
  refine ⟨multiplicationFiberFamily, hA, ?_, ?_⟩
  · intro x
    rcases (coordinateFiber x multiplicationFiberFamily).eq_empty_or_nonempty with h | h
    · rw [h, S.dim_empty]
      simp
    · have hDim := (S.dim_eq_zero_iff (S.definableCoordinateFiber hA x)).mpr
        ⟨h, (subsingleton_coordinateFiber_multiplicationFiberFamily x).finite⟩
      rw [hDim]
      exact WithBot.coe_lt_coe.mpr (by decide : (0 : ℕ) < 1)
  · rw [coordinateFiber_closure_multiplicationFiberFamily_zero]
    exact S.dim_univ 1

end LeanOMIN
