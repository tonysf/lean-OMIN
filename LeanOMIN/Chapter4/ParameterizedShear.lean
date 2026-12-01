import LeanOMIN.Chapter4.ExceptionalSlices
import LeanOMIN.Chapter4.TriangulationStep

open Set Function

namespace LeanOMIN

/-- Apply the same homeomorphism in every coordinate fiber and leave the
parameter coordinates fixed. -/
noncomputable def fiberwiseHomeomorph (m : ℕ) {n : ℕ} (e : Rn n ≃ₜ Rn n) :
    Rn (m + n) ≃ₜ Rn (m + n) :=
  (Fin.appendHomeomorph (X := ℝ) m n).symm.trans
    ((Homeomorph.prodCongr (Homeomorph.refl _) e).trans (Fin.appendHomeomorph (X := ℝ) m n))

@[simp] theorem fiberwiseHomeomorph_apply {m n : ℕ} (e : Rn n ≃ₜ Rn n) (x : Rn m) (y : Rn n) :
    fiberwiseHomeomorph m e (Fin.append x y) = Fin.append x (e y) := by
  let a := Fin.appendHomeomorph (X := ℝ) m n
  have he : a.symm (Fin.append x y) = (x, y) := a.symm_apply_apply (x, y)
  change a ((Homeomorph.prodCongr (Homeomorph.refl (Rn m)) e) (a.symm (Fin.append x y))) = _
  rw [he]
  rfl

@[simp] theorem fiberwiseHomeomorph_symm_apply {m n : ℕ} (e : Rn n ≃ₜ Rn n) (x : Rn m) (y : Rn n) :
    (fiberwiseHomeomorph m e).symm (Fin.append x y) = Fin.append x (e.symm y) := by
  apply (fiberwiseHomeomorph m e).injective
  simp only [Homeomorph.apply_symm_apply, fiberwiseHomeomorph_apply]

theorem OMinStructure.definableMap_fiberwiseHomeomorph (S : OMinStructure) (m : ℕ) {n : ℕ}
    {e : Rn n ≃ₜ Rn n} (he : S.DefinableMap univ e) :
    S.DefinableMap univ (fiberwiseHomeomorph m e) := by
  have hL : S.DefinableMap (univ : Set (Rn (m + n))) (fun z => (splitAtEquiv m n z).1) :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb n) S.definable_univ
  have hR : S.DefinableMap (univ : Set (Rn (m + n))) (fun z => (splitAtEquiv m n z).2) :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb m) S.definable_univ
  have h := definableMap_append hL (S.definable_comp hR he (mapsTo_univ _ _))
  exact h

theorem OMinStructure.definableMap_fiberwiseHomeomorph_symm (S : OMinStructure) (m : ℕ) {n : ℕ}
    {e : Rn n ≃ₜ Rn n} (he : S.DefinableMap univ e.symm) :
    S.DefinableMap univ (fiberwiseHomeomorph m e).symm := by
  convert S.definableMap_fiberwiseHomeomorph m (e := e.symm) he using 1

@[simp] theorem coordinateFiber_image_fiberwiseHomeomorph {m n : ℕ} (e : Rn n ≃ₜ Rn n)
    (x : Rn m) (A : Set (Rn (m + n))) :
    coordinateFiber x (fiberwiseHomeomorph m e '' A) = e '' coordinateFiber x A := by
  ext y
  rw [(fiberwiseHomeomorph m e).image_eq_preimage_symm, e.image_eq_preimage_symm]
  change (fiberwiseHomeomorph m e).symm (Fin.append x y) ∈ A ↔ Fin.append x (e.symm y) ∈ A
  rw [fiberwiseHomeomorph_symm_apply]

theorem image_fiberwiseFrontier_fiberwiseHomeomorph {m n : ℕ}
    (e : Rn n ≃ₜ Rn n) (A : Set (Rn (m + n))) :
    fiberwiseHomeomorph m e '' fiberwiseFrontier (m := m) (n := n) A =
      fiberwiseFrontier (m := m) (n := n) (fiberwiseHomeomorph m e '' A) := by
  ext z
  obtain ⟨⟨x, y⟩, rfl⟩ := (splitAtEquiv m n).symm.surjective z
  rw [splitAtEquiv_symm_apply]
  change y ∈ coordinateFiber x (fiberwiseHomeomorph m e '' fiberwiseFrontier A) ↔
    y ∈ coordinateFiber x (fiberwiseFrontier (fiberwiseHomeomorph m e '' A))
  rw [coordinateFiber_image_fiberwiseHomeomorph, coordinateFiber_fiberwiseFrontier,
    coordinateFiber_fiberwiseFrontier, coordinateFiber_image_fiberwiseHomeomorph, e.image_frontier]

/-- The good-coordinate shear in each parameter fiber, with the parameter block fixed. -/
noncomputable def parameterPolynomialShear (m : ℕ) {n : ℕ} (p : Fin n → Polynomial ℝ) :
    Rn (m + (n + 1)) ≃ₜ Rn (m + (n + 1)) :=
  fiberwiseHomeomorph m (polynomialShearHomeomorph p)

theorem OMinStructure.definableMap_parameterPolynomialShear (S : OMinStructure) (m : ℕ)
    {n : ℕ} (p : Fin n → Polynomial ℝ) :
    S.DefinableMap univ (parameterPolynomialShear m p) :=
  S.definableMap_fiberwiseHomeomorph m (S.definableMap_polynomialShear p)

theorem OMinStructure.definableMap_parameterPolynomialShear_symm (S : OMinStructure) (m : ℕ)
    {n : ℕ} (p : Fin n → Polynomial ℝ) :
    S.DefinableMap univ (parameterPolynomialShear m p).symm :=
  S.definableMap_fiberwiseHomeomorph_symm m (S.definableMap_polynomialShear_symm p)

theorem parameterPolynomialShear_symm_first {n : ℕ} (p : Fin n → Polynomial ℝ)
    (z : Rn (1 + (n + 1))) :
    (parameterPolynomialShear 1 p).symm z 0 = z 0 := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (splitAtEquiv 1 (n + 1)).symm.surjective z
  rw [splitAtEquiv_symm_apply, parameterPolynomialShear, fiberwiseHomeomorph_symm_apply]
  change Fin.append x _ (Fin.castAdd (n + 1) (0 : Fin 1)) =
    Fin.append x y (Fin.castAdd (n + 1) (0 : Fin 1))
  simp only [Fin.append_left]

private theorem coordinateFiber_nested {m n : ℕ} (x : Rn m) (y : Rn n)
    (A : Set (Rn (m + (n + 1)))) :
    coordinateFiber (Fin.append x y) A = coordinateFiber y (coordinateFiber x A) := by
  ext z
  change Fin.append (Fin.append x y) z ∈ A ↔ Fin.append x (Fin.append y z) ∈ A
  have he : Fin.append (Fin.append x y) z = Fin.append x (Fin.append y z) := by
    simpa using Fin.append_assoc x y z
  rw [he]

/-- Put a thin-slice frontier arrangement in finite-fiber position by a
polynomial shear that fixes the first coordinate. -/
theorem OMinStructure.exists_parameterShearedFrontierStacks (S : OMinStructure) {n : ℕ}
    {A : Set (Rn (1 + (n + 1)))} (hA : S.Definable A) (hCompact : IsCompact A)
    (sets : List (Set (Rn (1 + (n + 1))))) (hSets : ∀ B ∈ sets, S.Definable B ∧ B ⊆ A) :
    ∃ p : Fin n → Polynomial ℝ,
      let e := parameterPolynomialShear 1 p
      let targets := (A :: sets).map (fun B => e '' B)
      ∃ F : Set (Rn ((1 + n) + 1)), S.Definable F ∧ IsCompact F ∧
        (∀ x, (coordinateFiber x F).Finite) ∧
        (∀ B ∈ targets, fiberFrontier B ⊆ F) ∧
        prefixProjection (1 + n) 1 F = prefixProjection (1 + n) 1 (e '' A) ∧
        Nonempty (FrontierStackDecomposition S F targets) := by
  obtain ⟨R⟩ := S.exists_parameterFrontierArrangement hA hCompact sets hSets
  obtain ⟨p, _, hFinite⟩ := S.exists_polynomialShear_finite_coordinateFibers R.definable R.thin
  let e := parameterPolynomialShear 1 p
  let F : Set (Rn ((1 + n) + 1)) := e '' R.carrier
  let targets := (A :: sets).map (fun B => e '' B)
  have he : S.DefinableMap univ e := S.definableMap_parameterPolynomialShear 1 p
  have hCDef : DefinableSetOf S.Definable R.carrier := R.definable
  have hF : S.Definable F :=
    S.definable_image (S.definable_restrict (subset_univ R.carrier) hCDef he)
  have hFCompact : IsCompact F := R.compact.image e.continuous
  have hACompact : IsCompact (e '' A) := hCompact.image e.continuous
  have hFFinite (x : Rn (1 + n)) : (coordinateFiber (n := 1) x F).Finite := by
    obtain ⟨⟨t, y⟩, rfl⟩ := (splitAtEquiv 1 n).symm.surjective x
    rw [splitAtEquiv_symm_apply, coordinateFiber_nested]
    change (coordinateFiber y (coordinateFiber t
      (fiberwiseHomeomorph 1 (polynomialShearHomeomorph p) '' R.carrier))).Finite
    rw [coordinateFiber_image_fiberwiseHomeomorph]
    exact hFinite t y
  have hFront (B : Set (Rn ((1 + n) + 1))) (hB : B ∈ targets) : fiberFrontier B ⊆ F := by
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hB
    refine (fiberFrontier_subset_fiberwiseFrontier (m := 1) (n := n) _).trans ?_
    have hC := R.contains_frontiers X hX
    have hImg : e '' fiberwiseFrontier (m := 1) (n := n + 1) X =
        fiberwiseFrontier (m := 1) (n := n + 1) (e '' X) :=
      image_fiberwiseFrontier_fiberwiseHomeomorph (polynomialShearHomeomorph p) X
    rw [← hImg]
    exact image_mono hC
  have hProj : prefixProjection (1 + n) 1 F = prefixProjection (1 + n) 1 (e '' A) := by
    apply subset_antisymm ?_ ?_
    · rintro x ⟨t, ht⟩
      exact ⟨t, image_mono R.subset ht⟩
    · intro x hx
      have hEq : prefixProjection (1 + n) 1 (fiberFrontier (m := 1 + n) (e '' A)) =
          prefixProjection (1 + n) 1 (e '' A) :=
        prefixProjection_fiberFrontier_eq_of_isCompact (n := 1 + n) hACompact
      obtain ⟨t, ht⟩ := hEq.symm ▸ hx
      have hMem : e '' A ∈ targets := List.mem_map_of_mem List.mem_cons_self
      exact ⟨t, hFront (e '' A) hMem ht⟩
  have hDefTargets : ∀ B ∈ targets, S.Definable B := by
    intro B hB
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hB
    have hXDef : DefinableSetOf S.Definable X := by
      rcases List.mem_cons.mp hX with rfl | hX
      · exact hA
      · exact (hSets X hX).1
    exact S.definable_image (S.definable_restrict (subset_univ X) hXDef he)
  exact ⟨p, F, hF, hFCompact, hFFinite, hFront, hProj,
    S.exists_frontierStackDecomposition_of_fiberFrontiers hF hFFinite targets hDefTargets hFront⟩

end LeanOMIN
