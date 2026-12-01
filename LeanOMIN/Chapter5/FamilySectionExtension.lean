import LeanOMIN.Chapter4.FiniteFiberExtension
import LeanOMIN.Chapter5.FamilyMaps
import LeanOMIN.Chapter5.GenericFiberClosure

/-!
# Extension of ordered sections in a family

Closing each section's graph within its own fiber gives a definable family
of extensions from a convex set to its closure. The construction applies
in particular to the open simplices in a fixed projected triangulation.
-/

open Set Function

namespace LeanOMIN

private theorem definable_scalarToRn1_global (S : OMinStructure) : S.DefinableMap univ scalarToRn1 := by
  apply OMinStructure.definableMap_scalarToRn1_iff.mpr
  simpa only [one_mul, add_zero] using S.definableRealAffine 1 0

private theorem definableMap_fixParameter (S : OMinStructure) {m n : ℕ}
    {A : Set (Rn n)} (hA : S.Definable A) (t : Rn m) :
    S.DefinableMap A (fun x => (t, x)) :=
  S.definableMap_prodMk (S.definable_const A t hA)
    (S.definableMap_coordinateEmbedding (Embedding.refl _) hA)

private theorem mem_encoded_scalar_graph {n : ℕ} {A : Set (Rn n)} {g : Rn n → ℝ}
    (x : Rn n) (r : ℝ) :
    Fin.append x (scalarToRn1 r) ∈ encodeSet (Rn n × ℝ) (rawGraph A g) ↔ x ∈ A ∧ r = g x := by
  rw [mem_encodeSet_rn_prod_real, splitAtEquiv_fin_append, rn1ToScalar_scalarToRn1]
  rfl

/-- A definable family of continuous sections on a fixed convex domain
extends to a definable family of continuous sections on its closure.
Compactness and finiteness of the vertical fibers are required for each
parameter separately. -/
theorem OMinStructure.exists_familySectionExtension_of_finiteFibers_of_convex
    (S : OMinStructure) [DefinableRealField S] {m n : ℕ} {C : Set (Rn m)}
    {A : Set (Rn n)} {F : Set (Rn m × Rn (n + 1))} {f : Rn m × Rn n → ℝ}
    (hC : S.Definable C) (hA : S.Definable A) (hConvex : Convex ℝ A)
    (hCompact : ∀ t ∈ C, IsCompact {z | (t, z) ∈ F})
    (hFinite : ∀ t ∈ C, ∀ x, (coordinateFiber x {z | (t, z) ∈ F}).Finite)
    (hf : S.DefinableMap (C ×ˢ A) f)
    (hCont : ∀ t ∈ C, ContinuousOn (fun x => f (t, x)) A)
    (hGraph : ∀ t ∈ C, ∀ x ∈ A, (t, Fin.append x (scalarToRn1 (f (t, x)))) ∈ F) :
    ∃ g : Rn m × Rn n → ℝ, S.DefinableMap (C ×ˢ closure A) g ∧
      (∀ t ∈ C, ContinuousOn (fun x => g (t, x)) (closure A)) ∧
      EqOn g f (C ×ˢ A) ∧
      ∀ t ∈ C, ∀ x ∈ closure A, (t, Fin.append x (scalarToRn1 (g (t, x)))) ∈ F := by
  let G := DefinableGerm.familyRelation (rawGraph (C ×ˢ A) (scalarToRn1 ∘ f))
  have hG : DefinableSetOf S.Definable G := DefinableGerm.definable_familyRelation
    (S.definable_comp hf (definable_scalarToRn1_global S) (mapsTo_univ _ _))
  let H := fiberClosureFamily G
  have hH : DefinableSetOf S.Definable H := definable_fiberClosureFamily hG
  let R : Set ((Rn m × Rn n) × ℝ) :=
    {p | (p.1.1, Fin.append p.1.2 (scalarToRn1 p.2)) ∈ H}
  have hR : DefinableSetOf S.Definable R := by
    let P := Rn m × Rn n
    have hp := S.definableMap_prod_fst P ℝ
    have ht := S.definableMap_prod_snd P ℝ
    have hQ := S.definableMap_prodMk hp
      (S.definable_comp ht (definable_scalarToRn1_global S) (mapsTo_univ _ _))
    simpa only [R, DefinableGerm.graphRelation, mem_univ, true_and] using
      S.definable_preimageOn hQ (DefinableGerm.definable_graphRelation hH)
  have hGslice (t : Rn m) (ht : t ∈ C) :
      {z | (t, z) ∈ G} = encodeSet (Rn n × ℝ) (rawGraph A (fun x => f (t, x))) := by
    ext z
    obtain ⟨⟨x, y⟩, rfl⟩ := (splitAtEquiv n 1).symm.surjective z
    rw [splitAtEquiv_symm_apply, ← scalarToRn1_rn1ToScalar y, mem_encoded_scalar_graph]
    change (t, Fin.append x (scalarToRn1 (rn1ToScalar y))) ∈ G ↔ _
    rw [DefinableGerm.mem_familyRelation_append]
    change (t ∈ C ∧ x ∈ A) ∧ scalarToRn1 (rn1ToScalar y) = scalarToRn1 (f (t, x)) ↔ _
    exact ⟨fun h => ⟨h.1.2, realEquivRn1.injective h.2⟩,
      fun h => ⟨⟨ht, h.1⟩, congrArg scalarToRn1 h.2⟩⟩
  have hLocal (t : Rn m) (ht : t ∈ C) : ∃ g : Rn n → ℝ,
      ContinuousOn g (closure A) ∧ EqOn g (fun x => f (t, x)) A ∧
      ∀ x r, ((t, x), r) ∈ R ↔ x ∈ closure A ∧ r = g x := by
    have hDef : S.DefinableMap A (fun x => f (t, x)) :=
      S.definable_comp (definableMap_fixParameter S hA t) hf (fun _ hx => ⟨ht, hx⟩)
    obtain ⟨g, _, hgc, hEq, hGcl⟩ :=
      S.exists_continuous_definable_extension_of_finiteFibers_of_convex hA hConvex
        (hCompact t ht).isClosed (hCompact t ht).isBounded (hFinite t ht) hDef (hCont t ht) (hGraph t ht)
    refine ⟨g, hgc, hEq, fun x r => ?_⟩
    change Fin.append x (scalarToRn1 r) ∈ closure {z | (t, z) ∈ G} ↔ _
    rw [hGslice t ht, ← hGcl, mem_encoded_scalar_graph]
  have hDomain : DefinableSetOf S.Definable (C ×ˢ closure A) := S.definable_prod hC (S.definableClosure hA)
  have hExists (q : Rn m × Rn n) (hq : q ∈ C ×ˢ closure A) : ∃ r, (q, r) ∈ R := by
    obtain ⟨g, _, _, h⟩ := hLocal q.1 hq.1
    exact ⟨g q.2, (h q.2 _).mpr ⟨hq.2, rfl⟩⟩
  obtain ⟨g, hg, hRg⟩ := S.definableChoiceOn hDomain hR hExists
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨g₀, hg₀, _, h⟩ := hLocal t ht
    exact hg₀.congr fun x hx => ((h x _).mp (hRg (t, x) ⟨ht, hx⟩)).2
  · intro q hq
    obtain ⟨g₀, _, he, h⟩ := hLocal q.1 hq.1
    exact ((h q.2 _).mp (hRg q ⟨hq.1, subset_closure hq.2⟩)).2.trans (he hq.2)
  · intro t ht x hx
    have hSub : {z | (t, z) ∈ G} ⊆ {z | (t, z) ∈ F} := by
      intro z hz
      obtain ⟨⟨u, r⟩, rfl⟩ := (splitAtEquiv n 1).symm.surjective z
      rw [splitAtEquiv_symm_apply, ← scalarToRn1_rn1ToScalar r] at hz ⊢
      rw [hGslice t ht, mem_encoded_scalar_graph] at hz
      obtain ⟨hxa, hEq⟩ := hz
      rw [hEq]
      exact hGraph t ht _ hxa
    exact closure_minimal hSub (hCompact t ht).isClosed (hRg (t, x) ⟨ht, hx⟩)

end LeanOMIN
