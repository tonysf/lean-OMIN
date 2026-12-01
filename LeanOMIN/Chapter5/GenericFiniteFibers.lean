import LeanOMIN.Chapter2.Chapter2Induction
import LeanOMIN.Chapter5.FamilyMapCalculus
import LeanOMIN.Chapter5.TypeGerms

/-!
# Uniform finiteness in generic fibers

A real definable family with finite vertical fibers has a uniform cardinal
bound. Distinct tuples in a generic vertical fiber have distinct real
representatives on a large set, so the bound applies there as well.
-/

open Set Filter Function

namespace LeanOMIN.DefinableGerm

variable {S : OMinStructure} {m n : ℕ} {l : Filter (Rn m)}

/-- The vertical line fiber above a generic prefix. -/
def genericVerticalFiber (Γ : Set (Rn m × Rn (n + 1)))
    (u : Fin n → DefinableGerm S l) : Set (DefinableGerm S l) :=
  {r | Fin.append u (fun _ : Fin 1 => r) ∈ genericFiber S l Γ}

private theorem eventually_injective_reps [DecidesDefinable S l] {ι : Type*} [Finite ι]
    (g : ι → Rn m → ℝ) (hg : ∀ i, S.DefinableMap univ (g i))
    (hInj : Injective (fun i => ofFun (l := l) (g i) (hg i))) :
    ∀ᶠ t in l, Injective (fun i => g i t) := by
  have hDist (i j : ι) (hNe : i ≠ j) : ∀ᶠ t in l, g i t ≠ g j t := by
    have hDef : S.Definable {t : Rn m | g i t = g j t} := by
      simpa only [mem_univ, true_and] using S.definable_eq_of_definableMaps (hg i) (hg j)
    have hNo : ¬ ∀ᶠ t in l, g i t = g j t := fun h => hNe (hInj (ofFun_eq_iff.mpr h))
    exact (DecidesDefinable.compl_mem_iff hDef).mpr hNo
  have hPair (i j : ι) : ∀ᶠ t in l, g i t = g j t → i = j := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    · exact (hDist i j h).mono fun _ ht he => (ht he).elim
  exact eventually_all.mpr fun i => eventually_all.mpr fun j => hPair i j

/-- A fixed cardinal bound on finite real fibers makes every generic vertical fiber finite. -/
theorem genericVerticalFiber_finite_of_uniform_bound [DecidesDefinable S l]
    {Γ : Set (Rn m × Rn (n + 1))} (N : ℕ)
    (hFinite : ∀ t u, Finite {r : ℝ // (t, Fin.append u (scalarToRn1 r)) ∈ Γ})
    (hBound : ∀ t u, Nat.card {r : ℝ // (t, Fin.append u (scalarToRn1 r)) ∈ Γ} ≤ N)
    (u : Fin n → DefinableGerm S l) : (genericVerticalFiber Γ u).Finite := by
  classical
  letI : l.NeBot := DecidesDefinable.neBot (S := S)
  by_contra hNot
  let A := genericVerticalFiber Γ u
  have hInf : A.Infinite := hNot
  let e : Fin (N + 1) ↪ A := (⟨fun i => i.val, Fin.val_injective⟩ : Fin (N + 1) ↪ ℕ).trans (hInf.natEmbedding A)
  obtain ⟨U, hU, rfl⟩ := exists_vectorRep u
  choose g hg hG using fun i => exists_rep (e i).val
  have hInj : Injective (fun i => ofFun (l := l) (g i) (hg i)) := by
    intro i j h
    apply e.injective
    exact Subtype.ext ((hG i).symm.trans (h.trans (hG j)))
  have hInjNear := eventually_injective_reps g hg hInj
  have hMem (i : Fin (N + 1)) : ∀ᶠ t in l, (t, Fin.append (U t) (scalarToRn1 (g i t))) ∈ Γ := by
    have hScalar := OMinStructure.definableMap_scalarToRn1_iff.mpr (hg i)
    apply (append_vectorOfFun_mem_genericFiber_iff (l := l) hU hScalar).mp
    have he : vectorOfFun (l := l) (fun t => scalarToRn1 (g i t)) hScalar = fun _ : Fin 1 => (e i).val := by
      funext j
      exact hG i
    rw [he]
    exact (e i).property
  obtain ⟨t, htInj, htMem⟩ := (hInjNear.and (eventually_all.mpr hMem)).exists
  let B := {r : ℝ | (t, Fin.append (U t) (scalarToRn1 r)) ∈ Γ}
  letI : Finite B := hFinite t (U t)
  let f : Fin (N + 1) ↪ B := ⟨fun i => ⟨g i t, htMem i⟩,
    fun _ _ h => htInj (congrArg Subtype.val h)⟩
  have hCard := (Finite.card_le_of_embedding f).trans (hBound t (U t))
  rw [Nat.card_fin] at hCard
  exact (Nat.not_succ_le_self _ hCard)

/-- Uniform finiteness transfers a real finite-fiber condition to all generic vertical fibers. -/
theorem genericVerticalFiber_finite [DefinableRealField S] [DecidesDefinable S l]
    {Γ : Set (Rn m × Rn (n + 1))} (hΓ : DefinableSetOf S.Definable Γ)
    (hFinite : ∀ t u, Finite {r : ℝ // (t, Fin.append u (scalarToRn1 r)) ∈ Γ})
    (u : Fin n → DefinableGerm S l) : (genericVerticalFiber Γ u).Finite := by
  let e : Fin (m + (n + 1)) ≃ Fin ((m + n) + 1) := finCongr (Nat.add_assoc m n 1).symm
  let A := reindexSet e (encodeSet (Rn m × Rn (n + 1)) Γ)
  have hA : S.Definable A := S.definable_reindex e hΓ
  have hAppend (t : Rn m) (x : Rn n) (r : ℝ) :
      (reindexRn e).symm (Fin.append (Fin.append t x) (scalarToRn1 r)) =
        Fin.append t (Fin.append x (scalarToRn1 r)) := by
    have he : (reindexRn e).symm (Fin.append (Fin.append t x) (scalarToRn1 r)) =
        (Fin.append (Fin.append t x) (scalarToRn1 r)) ∘ Fin.cast (Nat.add_assoc m n 1).symm := rfl
    rw [he, Fin.append_assoc]
    funext j
    simp only [Function.comp_apply, Fin.cast_eq_self]
  have hEq (t : Rn m) (x : Rn n) :
      {r : ℝ | Fin.append (Fin.append t x) (scalarToRn1 r) ∈ A} =
        {r : ℝ | (t, Fin.append x (scalarToRn1 r)) ∈ Γ} := by
    ext r
    simp only [A, mem_setOf_eq, mem_reindexSet, hAppend]
    change (splitAtEquiv m (n + 1) (Fin.append t (Fin.append x (scalarToRn1 r)))) ∈ Γ ↔ _
    rw [splitAtEquiv_fin_append]
  have hF (x : Rn (m + n)) : Finite {r : ℝ // Fin.append x (scalarToRn1 r) ∈ A} := by
    obtain ⟨⟨t, u⟩, rfl⟩ := (splitAtEquiv m n).symm.surjective x
    rw [splitAtEquiv_symm_apply]
    change Finite ↥{r : ℝ | Fin.append (Fin.append t u) (scalarToRn1 r) ∈ A}
    rw [hEq t u]
    exact hFinite t u
  obtain ⟨N, hN⟩ := S.hasUniformFiniteness (m + n) hA hF
  apply genericVerticalFiber_finite_of_uniform_bound N hFinite _ u
  intro t x
  have h := hN (Fin.append t x)
  change Nat.card ↥{r : ℝ | Fin.append (Fin.append t x) (scalarToRn1 r) ∈ A} ≤ N at h
  rw [hEq t x] at h
  exact h

end LeanOMIN.DefinableGerm
