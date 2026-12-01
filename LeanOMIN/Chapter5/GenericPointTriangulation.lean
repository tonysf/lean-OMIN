import LeanOMIN.Chapter5.FamilyFiberTrivialization
import LeanOMIN.Chapter5.HardtCompactification
import LeanOMIN.Chapter5.TriangulatedTrivializations

/-!
# The zero-dimensional generic fiber

Each real zero-dimensional fiber is empty or consists of the unique point.
A type decides these alternatives for the target and all its subfamilies.
-/

open Set Filter Function
open scoped LeanOMIN.DefinableGerm

namespace LeanOMIN

private theorem eventually_mem_iff_large {S : OMinStructure} {m : ℕ} (p : DefinableType S m)
    {A : Set (Rn m)} (hA : S.Definable A) : ∀ᶠ t in p.toFilter, t ∈ A ↔ p.large A := by
  by_cases h : p.large A
  · have hNear : ∀ᶠ t in p.toFilter, t ∈ A := (p.mem_toFilter_iff_of_definable hA).mpr h
    exact hNear.mono fun _ ht => iff_of_true ht h
  · have hL := (p.large_compl_iff hA).mpr h
    have hNear : ∀ᶠ t in p.toFilter, t ∉ A := (p.mem_toFilter_iff_of_definable (S.definable_compl hA)).mpr hL
    exact hNear.mono fun _ ht => iff_of_false ht h

/-- The generic triangulation premise holds for point fibers over arbitrary bases. -/
theorem OMinStructure.hasClosedBoundedGenericTriangulation_zero_fiber (S : OMinStructure)
    [DefinableRealField S] (m : ℕ) (ι : Type*) [Finite ι] : S.HasClosedBoundedGenericTriangulation m 0 ι := by
  classical
  intro p X Y hX hY _ hClosed _
  letI : Subsingleton (Rn 0) := ⟨fun f g => funext (fun i => Fin.elim0 i)⟩
  let e (t : Rn m) := (t, (0 : Rn 0))
  have he : S.DefinableMap (univ : Set (Rn m)) e := S.definableMap_prodMk
    (S.definableMap_coordinateEmbedding (Embedding.refl _) S.definable_univ)
    (S.definable_const _ 0 S.definable_univ)
  let A := e ⁻¹' X
  let P (i : ι) := e ⁻¹' Y i
  have hA : S.Definable A := by
    simpa only [A, mem_univ, true_and, setOf_mem_eq] using S.definable_preimageOn he hX
  have hP (i : ι) : S.Definable (P i) := by
    simpa only [P, mem_univ, true_and, setOf_mem_eq] using S.definable_preimageOn he (hY i)
  obtain ⟨B, hB, hNear⟩ := p.mem_toFilter_iff.mp
    ((eventually_mem_iff_large p hA).and (eventually_all.mpr fun i => eventually_mem_iff_large p (hP i)))
  have hBDef := p.large_definable hB
  let S₀ (Q : Set (Rn m)) : Set (Rn 0) := if p.large Q then univ else ∅
  have hS₀ (Q : Set (Rn m)) : S.Definable (S₀ Q) := by
    by_cases h : p.large Q
    · simpa only [S₀, if_pos h] using (S.definable_univ (n := 0))
    · simpa only [S₀, if_neg h] using (S.definable_empty (n := 0))
  have hMem (Q : Set (Rn m)) (u : Rn 0) : u ∈ S₀ Q ↔ p.large Q := by
    by_cases h : p.large Q <;> simp only [S₀, h, if_true, if_false, mem_univ, mem_empty_iff_false]
  let M := S₀ A
  let G (i : ι) := M ∩ S₀ (P i)
  have hM := hS₀ A
  have hG (i : ι) : S.Definable (G i) := S.definable_inter hM (hS₀ (P i))
  have hSubsingle : M.Subsingleton := fun _ _ _ _ => Subsingleton.elim _ _
  have hMCompact : IsCompact M := hSubsingle.finite.isCompact
  have hModel (t : Rn m) (ht : t ∈ B) : familySlice X t = M := by
    ext u
    have hu : u = 0 := Subsingleton.elim _ _
    rw [hu]
    exact (hNear ht).1.trans (hMem A 0).symm
  have hD : DefinableSetOf S.Definable (B ×ˢ M) := S.definable_prod hBDef hM
  let f : DefinableFamilyMap S (B ×ˢ M) (restrictFamily X B) := {
    toFun := Prod.snd
    definable_domain := hD
    definable_toFun := S.definable_restrict (subset_univ (B ×ˢ M)) hD (S.definableMap_prod_snd (Rn m) (Rn 0))
    mapsInto := fun q hq => ⟨hq.1, show q.2 ∈ familySlice X q.1 from (hModel q.1 hq.1).symm ▸ hq.2⟩ }
  have hBij (t : Rn m) (ht : t ∈ B) : BijOn (fun u => f.toFun (t, u)) M (familySlice X t) := by
    rw [hModel t ht]
    exact bijOn_id _
  have hCompat (i : ι) (t : Rn m) (ht : t ∈ B) (u : Rn 0) (hu : u ∈ M) :
      (t, f.toFun (t, u)) ∈ Y i ↔ u ∈ G i := by
    have he : (t, u) ∈ Y i ↔ e t ∈ Y i := by rw [show u = 0 from Subsingleton.elim _ _]
    exact he.trans (((hNear ht).2 i).trans ((hMem (P i) u).symm.trans (and_iff_right hu).symm))
  obtain ⟨C, hC, _, ⟨T⟩⟩ := p.exists_trivialization_of_compact_bijective_slices hB hX hM hMCompact
    hG (fun _ => inter_subset_left) f (fun _ _ => continuous_id.continuousOn) hBij hCompat
  exact T.hasCompatibleGenericTriangulation p hC hX hClosed ⟨1, zero_lt_one, fun _ _ i => Fin.elim0 i⟩

end LeanOMIN
