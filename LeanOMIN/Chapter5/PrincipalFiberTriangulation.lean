import LeanOMIN.Chapter4.CompactRelation
import LeanOMIN.Chapter4.DefinableTriangulation
import LeanOMIN.Chapter4.TriangulationSections
import LeanOMIN.Chapter5.HardtCompactification

/-!
# Triangulation at a principal type

At a principal type the ordered germ field is the real field. A real
definable triangulation of the evaluated fiber supplies the compatible
generic triangulation required in the Hardt reduction.
-/

open Set Filter Function Geometry
open scoped LeanOMIN.DefinableGerm

namespace LeanOMIN

namespace DefinableType

variable {S : OMinStructure} {m n : ℕ}

/-- The order on the principal germ field is the real order. -/
noncomputable def principalGermOrderIso (S : OMinStructure) (t : Rn m) :
    ℝ ≃o (principal S t).GermField where
  toEquiv := (principalGermEquiv S t).toEquiv
  map_rel_iff' := fun {_ _} => principalGermEquiv_le_iff t

/-- Coordinatewise evaluation of germs at a principal type is a homeomorphism. -/
noncomputable def principalVectorHomeomorph (S : OMinStructure) (t : Rn m) (n : ℕ) :
    Rn n ≃ₜ (Fin n → (principal S t).GermField) :=
  Homeomorph.piCongrRight fun _ => (principalGermOrderIso S t).toHomeomorph

@[simp] theorem principalVectorHomeomorph_apply (t : Rn m) (x : Rn n) :
    principalVectorHomeomorph S t n x = (principal S t).realVector x := rfl

@[simp] theorem principal_realVector_mem_fiber_iff {X : Set (Rn m × Rn n)}
    (t : Rn m) (x : Rn n) : (principal S t).realVector x ∈ (principal S t).fiber X ↔ (t, x) ∈ X :=
  mem_fiber_principal_iff t x

/-- The actual fiber and the generic fiber at its principal type have the same topology. -/
noncomputable def principalFiberHomeomorph (S : OMinStructure) (t : Rn m) (X : Set (Rn m × Rn n)) :
    {x : Rn n | (t, x) ∈ X} ≃ₜ (principal S t).fiber X := by
  let e := principalVectorHomeomorph S t n
  have he : e '' {x | (t, x) ∈ X} = (principal S t).fiber X := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [e.injective.mem_set_image]
    exact (principal_realVector_mem_fiber_iff t y).symm
  exact (e.image _).trans (Homeomorph.setCongr he)

@[simp] theorem principalFiberHomeomorph_apply (t : Rn m) (X : Set (Rn m × Rn n))
    (x : {x : Rn n | (t, x) ∈ X}) :
    (principalFiberHomeomorph S t X x).val = (principal S t).realVector x.val := rfl

/-- A constant family at a principal type realizes its actual real set. -/
noncomputable def principalExtensionHomeomorph (S : OMinStructure) (t : Rn m) (A : Set (Rn n)) :
    A ≃ₜ (principal S t).extend A := by
  let e := principalVectorHomeomorph S t n
  have he : e '' A = (principal S t).extend A := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [e.injective.mem_set_image]
    exact ((principal S t).realVector_mem_extend_iff y A).symm
  exact (e.image A).trans (Homeomorph.setCongr he)

@[simp] theorem principalExtensionHomeomorph_apply (t : Rn m) (A : Set (Rn n)) (x : A) :
    (principalExtensionHomeomorph S t A x).val = (principal S t).realVector x.val := rfl

private theorem definable_realFiber_at {X : Set (Rn m × Rn n)}
    (hX : DefinableSetOf S.Definable X) (t : Rn m) : S.Definable {x : Rn n | (t, x) ∈ X} := by
  have hI : S.DefinableMap (univ : Set (Rn n)) id :=
    S.definableMap_coordinateEmbedding (Function.Embedding.refl (Fin n)) S.definable_univ
  have ht : S.DefinableMap (univ : Set (Rn n)) (fun _ => t) := S.definable_const _ t S.definable_univ
  simpa only [mem_univ, true_and, id_eq] using S.definable_preimageOn (S.definableMap_prodMk ht hI) hX

private theorem realVector_principal_append {k : ℕ} (t : Rn m) (u : Rn n) (v : Rn k) :
    Fin.append ((principal S t).realVector u) ((principal S t).realVector v) =
      (principal S t).realVector (Fin.append u v) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, realVector]
  · simp only [Fin.append_right, realVector]

/-- The closed bounded generic triangulation hypothesis holds at every principal type. -/
theorem hasCompatibleGenericTriangulation_principal {ι : Type*} [Finite ι]
    (t : Rn m) {Z : Set (Rn m × Rn n)} {W : ι → Set (Rn m × Rn n)}
    (hZ : DefinableSetOf S.Definable Z) (hW : ∀ i, DefinableSetOf S.Definable (W i))
    (hSub : ∀ i, W i ⊆ Z) (hClosed : IsClosed ((principal S t).fiber Z))
    (hBound : ∀ u ∈ (principal S t).fiber Z, ∀ i, u i ∈ Icc (-1) 1) :
    (principal S t).HasCompatibleGenericTriangulation Z W := by
  classical
  let p := principal S t
  let A : Set (Rn n) := {u | (t, u) ∈ Z}
  let B (i : ι) : Set (Rn n) := {u | (t, u) ∈ W i}
  let E := principalVectorHomeomorph S t n
  have hA : S.Definable A := definable_realFiber_at hZ t
  have hB (i : ι) : S.Definable (B i) := definable_realFiber_at (hW i) t
  have hPre : E ⁻¹' p.fiber Z = A := Set.ext fun _ => principal_realVector_mem_fiber_iff t _
  have hAClosed : IsClosed A := hPre ▸ hClosed.preimage E.continuous
  have hACube : A ⊆ closedUnitCube n := by
    intro u hu
    have hG := hBound (E u) (show u ∈ E ⁻¹' p.fiber Z from hPre.symm ▸ hu)
    rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
    intro i
    have hLo : principalGermEquiv S t (-1 : ℝ) = -1 := by simp only [map_neg, map_one]
    have hHi : principalGermEquiv S t (1 : ℝ) = 1 := map_one _
    have hLow : principalGermEquiv S t (-1 : ℝ) ≤ principalGermEquiv S t (u i) :=
      hLo.symm ▸ (hG i).1
    have hHigh : principalGermEquiv S t (u i) ≤ principalGermEquiv S t (1 : ℝ) :=
      hHi.symm ▸ (hG i).2
    simpa only [Real.dist_eq, Pi.zero_apply, sub_zero, abs_le] using
      And.intro ((principalGermEquiv_le_iff t).mp hLow) ((principalGermEquiv_le_iff t).mp hHigh)
  have hABounded := (isCompact_closedBall (0 : Rn n) 1).isBounded.subset hACube
  letI : Fintype ι := Fintype.ofFinite ι
  let eι := Fintype.equivFin ι
  let parts := List.ofFn (fun j => B (eι.symm j))
  have hPartMem (i : ι) : B i ∈ parts := List.mem_ofFn.mpr ⟨eι i, by simp only [Equiv.symm_apply_apply]⟩
  have hSets : ∀ D ∈ parts, S.Definable D := by
    rintro D hD
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hD
    exact hB (eι.symm i)
  have hPartsSub : ∀ D ∈ parts, D ⊆ A := by
    rintro D hD
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hD
    exact fun _ h => hSub _ h
  obtain ⟨T⟩ := S.exists_definableTriangulation hA hAClosed hABounded parts hSets hPartsSub
  let K := T.complex
  choose U hU hAdapt using fun i : ι => T.adapted (B i) (hPartMem i)
  letI : Finite (SimplexFace K) := T.finite_faces.to_subtype
  let I (i : ι) : Finset (SimplexFace K) := (Set.toFinite {s : SimplexFace K | s.val ∈ U i}).toFinset
  have hI (i : ι) (s : SimplexFace K) : s ∈ I i ↔ s.val ∈ U i := Set.Finite.mem_toFinset _
  have hRealPart (i : ι) (u : Rn n) (hu : u ∈ K.space) :
      T.map u ∈ B i ↔ u ∈ ⋃ s ∈ I i, s.interior := by
    rw [hAdapt i, mem_iUnion₂, mem_iUnion₂]
    constructor
    · rintro ⟨s, hs, v, hv, he⟩
      let face : SimplexFace K := ⟨s, hU i hs⟩
      have hvK : v ∈ K.space := face.hull_subset_space (face.interior_subset_hull hv)
      exact ⟨face, (hI i face).mpr hs, T.map_bijective.injOn hvK hu he ▸ hv⟩
    · rintro ⟨s, hs, hu⟩
      exact ⟨s.val, (hI i s).mp hs, u, hu, rfl⟩
  let TReal : DefinableHomeomorph S K.space A := DefinableHomeomorph.of_invFunOn
    T.map_bijective T.map_definable (S.definableMap_invFunOn T.map_definable T.map_bijective)
    T.map_continuous (continuousOn_invFunOn_of_compact_bijOn T.isCompact_space T.map_continuous T.map_bijective)
  let EF := principalExtensionHomeomorph S t K.space
  let EX := principalFiberHomeomorph S t Z
  let H : p.extend K.space ≃ₜ p.fiber Z := EF.symm.trans (TReal.toHomeomorph.trans EX)
  have hH (u : K.space) : (H (EF u)).val = p.realVector (T.map u.val) := by
    simp only [H, Homeomorph.trans_apply, EF.symm_apply_apply, EX]
    rfl
  have hHAny (u : Rn n) (hu : p.realVector u ∈ p.extend K.space) :
      (H ⟨p.realVector u, hu⟩).val = p.realVector (T.map u) := by
    let z : K.space := ⟨u, (p.realVector_mem_extend_iff u K.space).mp hu⟩
    have hZ : EF z = ⟨p.realVector u, hu⟩ := Subtype.ext rfl
    rw [← hZ]
    exact hH z
  let Q : Set (Rn m × Rn n) := univ ×ˢ K.space
  have hQ : DefinableSetOf S.Definable Q := S.definable_prod S.definable_univ T.space_definable
  let f : DefinableFamilyMap S Q ((univ : Set (Rn m)) ×ˢ A) := {
    toFun := fun q => T.map q.2
    definable_domain := hQ
    definable_toFun := S.definable_comp
      (S.definable_restrict (subset_univ Q) hQ (S.definableMap_prod_snd (Rn m) (Rn n)))
      T.map_definable (fun _ hq => hq.2)
    mapsInto := fun q hq => ⟨hq.1, T.map_bijective.mapsTo hq.2⟩ }
  refine ⟨K, I, T.finite_faces, f.graph, f.definable_graph, H, ?_, ?_⟩
  · intro u v
    obtain ⟨x, rfl⟩ := E.surjective u
    obtain ⟨y, rfl⟩ := E.surjective v
    change (Fin.append (p.realVector x) (p.realVector y) ∈ p.fiber f.graph) ↔
      ∃ hu : p.realVector x ∈ p.extend K.space, (H ⟨p.realVector x, hu⟩).val = p.realVector y
    rw [realVector_principal_append, principal_realVector_mem_fiber_iff, f.mem_graph_append_iff]
    constructor
    · rintro ⟨hx, hxy⟩
      have hxG := (p.realVector_mem_extend_iff x K.space).mpr hx.2
      exact ⟨hxG, (hHAny x hxG).trans (congrArg p.realVector hxy.symm)⟩
    · rintro ⟨hx, hxy⟩
      exact ⟨⟨mem_univ _, (p.realVector_mem_extend_iff x K.space).mp hx⟩,
        p.realVector_injective (hxy.symm.trans (hHAny x hx))⟩
  · intro i x
    obtain ⟨u, rfl⟩ := EF.surjective x
    rw [hH, principal_realVector_mem_fiber_iff, ← p.extend_openFaces (I i)]
    change T.map u.val ∈ B i ↔ p.realVector u.val ∈ p.extend (⋃ s ∈ I i, s.interior)
    rw [p.realVector_mem_extend_iff]
    exact hRealPart i u.val u.property

/-- Every type on the zero-dimensional coordinate space is principal. -/
theorem eq_principal_zero (p : DefinableType S 0) : p = principal S (0 : Rn 0) := by
  apply ext_large
  intro A
  constructor
  · intro hA
    obtain ⟨x, hx⟩ := p.large_nonempty hA
    exact (principal_large_iff (0 : Rn 0) (p.large_definable hA)).mpr
      ((Subsingleton.elim x (0 : Rn 0)) ▸ hx)
  · intro hA
    have hDef := (principal S (0 : Rn 0)).large_definable hA
    have hZero := (principal_large_iff (0 : Rn 0) hDef).mp hA
    exact p.large_mono p.large_univ (fun x _ => (Subsingleton.elim (0 : Rn 0) x) ▸ hZero) hDef

end DefinableType

theorem OMinStructure.hasClosedBoundedGenericTriangulation_zero_base (S : OMinStructure)
    (n : ℕ) (ι : Type*) [Finite ι] : S.HasClosedBoundedGenericTriangulation 0 n ι := by
  intro p
  rw [p.eq_principal_zero]
  intro Z W hZ hW hSub hClosed hBound
  exact DefinableType.hasCompatibleGenericTriangulation_principal 0 hZ hW hSub hClosed hBound

end LeanOMIN
