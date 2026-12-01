import LeanOMIN.Chapter5.ProjectedFamilyFrontiers

/-!
# Frontier stacks preserving the first fiber coordinate

The same real polynomial shear acts in each parameter fiber while fixing the
marked coordinate. It places the compact frontier arrangement in finite
vertical position, so the existing frontier stack construction applies.
-/

open Set Filter Function

namespace LeanOMIN

private theorem coordinateFiber_append {m n : ℕ} (A : Set (Rn (m + (n + 1))))
    (t : Rn m) (u : Rn n) :
    coordinateFiber (n := 1) (Fin.append t u) A = coordinateFiber u (coordinateFiber t A) := by
  ext h
  change Fin.append (Fin.append t u) h ∈ A ↔ Fin.append t (Fin.append u h) ∈ A
  have he : Fin.append (Fin.append t u) h = Fin.append t (Fin.append u h) := by
    simpa using Fin.append_assoc t u h
  rw [he]

private theorem coordinateFiber_fiberFrontier {m n : ℕ} (A : Set (Rn (m + (n + 1)))) (t : Rn m) :
    coordinateFiber (n := n + 1) t (fiberFrontier (m := m + n) A) =
      fiberFrontier (coordinateFiber t A) := by
  ext z
  obtain ⟨⟨u, r⟩, rfl⟩ := (appendRealLinearEquiv n).surjective z
  rw [appendRealLinearEquiv_apply]
  change Fin.append t (Fin.append u (scalarToRn1 r)) ∈ fiberFrontier A ↔
    Fin.append u (scalarToRn1 r) ∈ fiberFrontier (coordinateFiber t A)
  have he : Fin.append (Fin.append t u) (scalarToRn1 r) = Fin.append t (Fin.append u (scalarToRn1 r)) := by
    simpa using Fin.append_assoc t u (scalarToRn1 r)
  rw [← he, fin_append_mem_fiberFrontier, fin_append_mem_fiberFrontier]
  have hReal : realFiber A (Fin.append t u) = realFiber (coordinateFiber t A) u := by
    ext s
    exact Set.ext_iff.mp (coordinateFiber_append A t u) (scalarToRn1 s)
  rw [hReal]

/-- Compact family fibers admit compatible frontier stacks after a shear of
the unmarked coordinates alone. -/
theorem OMinStructure.exists_projectedFamilyStacks (S : OMinStructure) {m n : ℕ}
    {A : Set (Rn (m + (1 + (n + 1))))} (hA : S.Definable A)
    (sets : List (Set (Rn (m + (1 + (n + 1)))))) (hSets : ∀ B ∈ sets, S.Definable B ∧ B ⊆ A) :
    ∃ q : Fin n → Polynomial ℝ,
      let e := fiberwiseHomeomorph m (parameterPolynomialShear 1 q)
      let targets := (A :: sets).map fun B => e '' B
      ∃ F : Set (Rn (m + (1 + (n + 1)))), S.Definable F ∧
        (∀ (t : Rn m) (u : Rn (1 + n)), (coordinateFiber (n := 1) u (coordinateFiber t F)).Finite) ∧
        (∀ B ∈ targets, ∀ t, fiberFrontier (coordinateFiber t B) ⊆ coordinateFiber t F) ∧
        (∀ t, IsCompact (coordinateFiber t A) →
          IsCompact (coordinateFiber t F) ∧
          prefixProjection (1 + n) 1 (coordinateFiber t F) =
            prefixProjection (1 + n) 1 (coordinateFiber t (e '' A))) ∧
        Nonempty (FrontierStackDecomposition S (m := m + (1 + n)) F targets) := by
  obtain ⟨G, hG, hComp, hThin, hArr⟩ := S.exists_projectedFamilyFrontierArrangement hA sets hSets
  obtain ⟨q, _, hGood⟩ := S.exists_polynomialShear_finite_coordinateFibers
    (S.definable_reindex (markedCoordinateGrouping m (n + 1)) hG) (fun u => by
      obtain ⟨⟨t, r⟩, rfl⟩ := (splitAtEquiv m 1).symm.surjective u
      rw [splitAtEquiv_symm_apply, coordinateFiber_reindex_markedCoordinateGrouping]
      exact hThin t r)
  let η := parameterPolynomialShear 1 q
  let e := fiberwiseHomeomorph m η
  let F := e '' G
  let targets := (A :: sets).map fun B => e '' B
  have hImage {B : Set (Rn (m + (1 + (n + 1))))} (hB : S.Definable B) : S.Definable (e '' B) :=
    S.definable_image (S.definable_restrict (B := B) (subset_univ B) hB
      (S.definableMap_fiberwiseHomeomorph m (S.definableMap_parameterPolynomialShear 1 q)))
  have hDef : S.Definable F := hImage hG
  have hTargets (B : Set (Rn (m + (1 + (n + 1))))) (hB : B ∈ targets) : S.Definable B := by
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hB
    rcases List.mem_cons.mp hZ with rfl | hZ
    · exact hImage hA
    · exact hImage (hSets Z hZ).1
  have hFin (t : Rn m) (u : Rn (1 + n)) : (coordinateFiber (n := 1) u (coordinateFiber t F)).Finite := by
    obtain ⟨⟨r, v⟩, rfl⟩ := (splitAtEquiv 1 n).symm.surjective u
    rw [splitAtEquiv_symm_apply, coordinateFiber_append]
    change (coordinateFiber v (coordinateFiber r (coordinateFiber t (e '' G)))).Finite
    rw [coordinateFiber_image_fiberwiseHomeomorph]
    change (coordinateFiber v (coordinateFiber r
      (fiberwiseHomeomorph 1 (polynomialShearHomeomorph q) '' coordinateFiber t G))).Finite
    rw [coordinateFiber_image_fiberwiseHomeomorph]
    simpa only [coordinateFiber_reindex_markedCoordinateGrouping] using hGood (Fin.append t r) v
  have hFin' (u : Rn (m + (1 + n))) : (coordinateFiber (n := 1) u F).Finite := by
    obtain ⟨⟨t, v⟩, rfl⟩ := (splitAtEquiv m (1 + n)).symm.surjective u
    rw [splitAtEquiv_symm_apply, coordinateFiber_append]
    exact hFin t v
  have hFront (B : Set (Rn (m + (1 + (n + 1))))) (hB : B ∈ targets) (t : Rn m) :
      fiberFrontier (coordinateFiber t B) ⊆ coordinateFiber t F := by
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hB
    change fiberFrontier (coordinateFiber t (e '' Z)) ⊆ coordinateFiber t (e '' G)
    rw [coordinateFiber_image_fiberwiseHomeomorph, coordinateFiber_image_fiberwiseHomeomorph]
    refine (fiberFrontier_subset_fiberwiseFrontier (m := 1) (n := n) _).trans ?_
    have hFrontier : fiberwiseFrontier (m := 1) (n := n + 1) (coordinateFiber t Z) ⊆ coordinateFiber t G := by
      intro z hz
      obtain ⟨⟨r, u⟩, rfl⟩ := (splitAtEquiv 1 (n + 1)).symm.surjective z
      rw [splitAtEquiv_symm_apply] at hz ⊢
      change u ∈ coordinateFiber r (fiberwiseFrontier (coordinateFiber t Z)) at hz
      rw [coordinateFiber_fiberwiseFrontier] at hz
      exact hArr Z hZ t r hz
    change fiberwiseFrontier (m := 1) (n := n + 1)
      (fiberwiseHomeomorph 1 (polynomialShearHomeomorph q) '' coordinateFiber t Z) ⊆
        fiberwiseHomeomorph 1 (polynomialShearHomeomorph q) '' coordinateFiber t G
    rw [← image_fiberwiseFrontier_fiberwiseHomeomorph]
    exact image_mono hFrontier
  have hFront' (B : Set (Rn (m + (1 + (n + 1))))) (hB : B ∈ targets) :
      fiberFrontier (m := m + (1 + n)) B ⊆ F := by
    intro z hz
    obtain ⟨⟨t, u⟩, rfl⟩ := (splitAtEquiv m (1 + (n + 1))).symm.surjective z
    rw [splitAtEquiv_symm_apply] at hz ⊢
    change u ∈ coordinateFiber (n := 1 + (n + 1)) t
      (fiberFrontier (m := m + (1 + n)) B) at hz
    rw [coordinateFiber_fiberFrontier] at hz
    exact hFront B hB t hz
  refine ⟨q, F, hDef, hFin, hFront, ?_,
    S.exists_frontierStackDecomposition_of_fiberFrontiers hDef hFin' targets hTargets hFront'⟩
  intro t ht
  have hFComp : IsCompact (coordinateFiber t F) := by
    change IsCompact (coordinateFiber t (e '' G))
    rw [coordinateFiber_image_fiberwiseHomeomorph]
    exact (hComp t ht).1.image η.continuous
  have hAComp : IsCompact (coordinateFiber t (e '' A)) := by
    rw [coordinateFiber_image_fiberwiseHomeomorph]
    exact ht.image η.continuous
  have hSub : coordinateFiber t F ⊆ coordinateFiber t (e '' A) := by
    change coordinateFiber t (e '' G) ⊆ coordinateFiber t (e '' A)
    rw [coordinateFiber_image_fiberwiseHomeomorph, coordinateFiber_image_fiberwiseHomeomorph]
    exact image_mono (hComp t ht).2
  change IsCompact (coordinateFiber t F) ∧
    prefixProjection (1 + n) 1 (coordinateFiber t F) = prefixProjection (1 + n) 1 (coordinateFiber t (e '' A))
  refine ⟨hFComp, subset_antisymm ?_ ?_⟩
  · rintro u ⟨z, hz⟩
    exact ⟨z, hSub hz⟩
  have hA_mem : e '' A ∈ targets := List.mem_map_of_mem List.mem_cons_self
  intro u hu
  rw [← prefixProjection_fiberFrontier_eq_of_isCompact (n := 1 + n) hAComp] at hu
  obtain ⟨z, hz⟩ := hu
  exact ⟨z, hFront _ hA_mem t hz⟩

end LeanOMIN
