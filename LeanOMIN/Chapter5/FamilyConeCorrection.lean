import LeanOMIN.Chapter5.FamilyConeExtension

/-!
# Correcting a family of cone charts along its boundary

The correction is definable in the parameters and retains continuity and
the distinguished projection on each fiber.
-/

open Set Function

namespace LeanOMIN

/-- The parameterized cone-cell correction balances a preliminary chart
against a prescribed map on the boundary of the fixed model cone. -/
theorem OMinStructure.exists_familyConeCellCorrection (S : OMinStructure)
    {m n k : ℕ} (L : Rn n →ₗ[ℝ] Rn k) {C : Set (Rn m)}
    {a : Rn n} {B : Set (Rn n)} {Q T : Set (Rn m × Rn n)}
    (hC : S.Definable C) (hB : S.Definable B) (hCompact : IsCompact B)
    (ha : a ∉ B) (hRadial : HasUniqueRays a B)
    (hQ : DefinableSetOf S.Definable Q) (hQC : ∀ q ∈ Q, q.1 ∈ C)
    (θ : DefinableFamilyMap S (C ×ˢ coneOver a B) Q)
    (hθc : ∀ t ∈ C, ContinuousOn (fun u => θ.toFun (t, u)) (coneOver a B))
    (hθbij : ∀ t ∈ C, BijOn (fun u => θ.toFun (t, u)) (coneOver a B) (familySlice Q t))
    (hθB : ∀ t ∈ C, BijOn (fun u => θ.toFun (t, u)) B (familySlice T t))
    (φ : Rn m × Rn n → Rn n) (hφ : S.DefinableMap (C ×ˢ B) φ)
    (hφc : ∀ t ∈ C, ContinuousOn (fun u => φ (t, u)) B)
    (hφbij : ∀ t ∈ C, BijOn (fun u => φ (t, u)) B (familySlice T t))
    (hProjθ : ∀ t ∈ C, ∀ u ∈ coneOver a B, L (θ.toFun (t, u)) = L u)
    (hProjφ : ∀ t ∈ C, ∀ u ∈ B, L (φ (t, u)) = L u) :
    ∃ Φ : Rn m × Rn n → Rn n, S.DefinableMap (C ×ˢ coneOver a B) Φ ∧
      (∀ t ∈ C, ContinuousOn (fun u => Φ (t, u)) (coneOver a B)) ∧
      (∀ t ∈ C, BijOn (fun u => Φ (t, u)) (coneOver a B) (familySlice Q t)) ∧
      EqOn Φ φ (C ×ˢ B) ∧
      ∀ t ∈ C, ∀ u ∈ coneOver a B, L (Φ (t, u)) = L u := by
  classical
  let M := coneOver a B
  have hBM : B ⊆ M := fun x hx =>
    ⟨(1, x), ⟨⟨zero_le_one, le_rfl⟩, hx⟩, conePoint_one _ _⟩
  have hMCompact : IsCompact M := (isCompact_Icc.prod hCompact).image (continuous_conePoint a)
  have hsM (t : Rn m) : familySlice (C ×ˢ M) t = if t ∈ C then M else ∅ := by
    classical
    by_cases ht : t ∈ C <;> ext x <;> simp only [familySlice, mem_setOf_eq, mem_prod, ht, true_and, false_and,
      if_true, if_false, mem_empty_iff_false]
  have hOut (t : Rn m) (ht : t ∉ C) : familySlice Q t = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hu => ht (hQC _ hu)
  have hCap (t : Rn m) : IsCompact (familySlice (C ×ˢ M) t) := by
    classical
    by_cases ht : t ∈ C
    · simpa only [hsM, ht, if_true] using hMCompact
    · simpa only [hsM, ht, if_false] using (isCompact_empty : IsCompact (∅ : Set (Rn n)))
  have hθc' (t : Rn m) : ContinuousOn (fun u => θ.toFun (t, u)) (familySlice (C ×ˢ M) t) := by
    classical
    by_cases ht : t ∈ C
    · simpa only [hsM, ht, if_true] using hθc t ht
    · rw [hsM, if_neg ht]
      exact continuousOn_empty _
  have hθbij' (t : Rn m) : BijOn (fun u => θ.toFun (t, u)) (familySlice (C ×ˢ M) t) (familySlice Q t) := by
    classical
    by_cases ht : t ∈ C
    · simpa only [hsM, ht, if_true] using hθbij t ht
    · rw [hsM, if_neg ht, hOut t ht]
      exact bijOn_empty _
  obtain ⟨ψ, hψc, hInv⟩ := θ.exists_inverse_of_bijOn_slices hQ hCap hθc' hθbij'
  have hTQ (t : Rn m) (ht : t ∈ C) : familySlice T t ⊆ familySlice Q t := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (hθB t ht).surjOn hy
    exact (hθbij t ht).mapsTo (hBM hx)
  have hψB (t : Rn m) (ht : t ∈ C) : BijOn (fun y => ψ.toFun (t, y)) (familySlice T t) B := by
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := (hθB t ht).surjOn hy
      have he : ψ.toFun (t, θ.toFun (t, x)) = x :=
        (hInv t).1 (show x ∈ familySlice (C ×ˢ M) t from ⟨ht, hBM hx⟩)
      change ψ.toFun (t, θ.toFun (t, x)) ∈ B
      rw [he]
      exact hx
    · intro y hy z hz he
      exact ((hInv t).2 (hTQ t ht hy)).symm.trans
        ((congrArg (fun u => θ.toFun (t, u)) he).trans ((hInv t).2 (hTQ t ht hz)))
    · intro x hx
      exact ⟨θ.toFun (t, x), (hθB t ht).mapsTo hx,
        (hInv t).1 (show x ∈ familySlice (C ×ˢ M) t from ⟨ht, hBM hx⟩)⟩
  let A := C ×ˢ B
  have hA : DefinableSetOf S.Definable A := S.definable_prod hC hB
  let ρ (q : Rn m × Rn n) := ψ.toFun (q.1, φ q)
  have hρ : S.DefinableMap A ρ := by
    have ht := S.definable_restrict (B := A) (subset_univ A) hA (S.definableMap_prod_fst (Rn m) (Rn n))
    exact S.definable_comp (S.definableMap_prodMk ht hφ) ψ.definable_toFun
      (fun q hq => hTQ q.1 hq.1 ((hφbij q.1 hq.1).mapsTo hq.2))
  have hρc (t : Rn m) (ht : t ∈ C) : ContinuousOn (fun u => ρ (t, u)) B :=
    (hψc t).comp (hφc t ht) (fun _ hx => hTQ t ht ((hφbij t ht).mapsTo hx))
  have hρbij (t : Rn m) (ht : t ∈ C) : BijOn (fun u => ρ (t, u)) B B :=
    (hψB t ht).comp (hφbij t ht)
  have hProjection (t : Rn m) (ht : t ∈ C) : EqOn (L ∘ fun u => ρ (t, u)) L B := by
    intro u hu
    have hMem := hTQ t ht ((hφbij t ht).mapsTo hu)
    have he : θ.toFun (t, ρ (t, u)) = φ (t, u) := (hInv t).2 hMem
    have hC := hProjθ t ht (ρ (t, u)) (hBM ((hρbij t ht).mapsTo hu))
    change L (ρ (t, u)) = L u
    rw [← hC, he, hProjφ t ht u hu]
  obtain ⟨η, hη, hηc, hηbij, hηρ, hRad⟩ := S.exists_familyConeExtension
    hC hB hCompact ha hRadial hρ hρc hρbij
  let Φ (q : Rn m × Rn n) := θ.toFun (q.1, η q)
  have hDef : S.DefinableMap (C ×ˢ M) Φ := by
    have ht := S.definable_restrict (B := C ×ˢ M) (subset_univ _) θ.definable_domain
      (S.definableMap_prod_fst (Rn m) (Rn n))
    exact S.definable_comp (S.definableMap_prodMk ht hη) θ.definable_toFun
      (fun q hq => ⟨hq.1, (hηbij q.1 hq.1).mapsTo hq.2⟩)
  refine ⟨Φ, hDef, fun t ht => (hθc t ht).comp (hηc t ht) (hηbij t ht).mapsTo,
    fun t ht => (hθbij t ht).comp (hηbij t ht), ?_, ?_⟩
  · intro q hq
    change θ.toFun (q.1, η q) = φ q
    rw [hηρ hq]
    exact (hInv q.1).2 (hTQ q.1 hq.1 ((hφbij q.1 hq.1).mapsTo hq.2))
  · intro t ht u hu
    change L (θ.toFun (t, η (t, u))) = L u
    rw [hProjθ t ht _ ((hηbij t ht).mapsTo hu)]
    exact coneExtension_preserves_linearMap (g := fun w => η (t, w)) L (hProjection t ht) (hRad t ht) hu

end LeanOMIN
