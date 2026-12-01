import LeanOMIN.Chapter5.ProjectedFamilySections

/-!
# Uniform incidence of ordered sections near a type

A section from a larger simplex restricts to one section on each face.
There are finitely many restriction indices, and all become constant on a
large definable part of the parameter space.
-/

open Set Filter Function Geometry

namespace LeanOMIN

/-- A type makes a constant choice in an eventually inhabited finite
collection of definable alternatives. -/
theorem DefinableType.eventually_choose_finite {S : OMinStructure} {m : ℕ}
    (p : DefinableType S m) {ι : Type*} [Finite ι] (A : ι → Set (Rn m))
    (hA : ∀ i, S.Definable (A i)) (hCover : ∀ᶠ t in p.toFilter, ∃ i, t ∈ A i) :
    ∃ i, ∀ᶠ t in p.toFilter, t ∈ A i := by
  letI : p.toFilter.NeBot := p.toFilter_neBot
  by_contra hNot
  have hAvoid (i : ι) : ∀ᶠ t in p.toFilter, t ∉ A i :=
    (DecidesDefinable.compl_mem_iff (l := p.toFilter) (hA i)).mpr (fun h => hNot ⟨i, h⟩)
  obtain ⟨t, ⟨i, hi⟩, h⟩ := (hCover.and (eventually_all.mpr hAvoid)).exists
  exact h i hi

namespace FamilySimplexSections

variable {S : OMinStructure} {m n : ℕ} {C : Set (Rn m)}
  {K : SimplicialComplex ℝ (Rn n)} {F : Set (Rn m × Rn (n + 1))}

private theorem cut_at_definable (D : FamilySimplexSections S C K F) (hC : S.Definable C)
    (s : SimplexFace K) (i : Fin (D.size s)) {x : Rn n} (hx : x ∈ s.hull) :
    S.DefinableMap C (fun t => D.cut s i (t, x)) := by
  have hMap := S.definableMap_prodMk (S.definableMap_coordinateEmbedding (Embedding.refl _) hC)
    (S.definable_const C x hC)
  exact S.definable_comp hMap (D.cut_definable s i) (fun _ ht => ⟨ht, hx⟩)

/-- All restriction indices of the fibers have a common value on a large
subset of the parameter base. -/
theorem exists_uniform_restrictionIndices (D : FamilySimplexSections S C K F)
    (p : DefinableType S m) (hC : p.large C) (hK : K.faces.Finite) :
    ∃ B, p.large B ∧ ∃ hBC : B ⊆ C,
      ∃ I : ∀ {s r : SimplexFace K}, r.val ⊆ s.val → Fin (D.size s) → Fin (D.size r),
        ∀ t (ht : t ∈ B) (s r : SimplexFace K) (h : r.val ⊆ s.val) (i : Fin (D.size s)),
          (D.fiber (hBC ht)).restrictionIndex h i = I h i := by
  letI : Finite (SimplexFace K) := hK.to_subtype
  have hCDef := p.large_definable hC
  have hCNear : ∀ᶠ t in p.toFilter, t ∈ C := (p.mem_toFilter_iff_of_definable hCDef).mpr hC
  have hChoice (s r : SimplexFace K) (h : r.val ⊆ s.val) (i : Fin (D.size s)) :
      ∃ j : Fin (D.size r), ∀ᶠ t in p.toFilter, ∃ ht : t ∈ C, (D.fiber ht).restrictionIndex h i = j := by
    have hx : r.centroid ∈ r.hull := r.interior_subset_hull r.centroid_mem_interior
    let A (j : Fin (D.size r)) := {t | t ∈ C ∧ D.cut s i (t, r.centroid) = D.cut r j (t, r.centroid)}
    have hA (j : Fin (D.size r)) : S.Definable (A j) :=
      S.definable_eq_of_definableMaps (D.cut_at_definable hCDef s i (SimplexFace.hull_mono h hx))
        (D.cut_at_definable hCDef r j hx)
    have hEq (t : Rn m) (ht : t ∈ C) := (D.fiber ht).cut_eqOn_restrictionIndex h i hx
    have hCover : ∀ᶠ t in p.toFilter, ∃ j, t ∈ A j :=
      hCNear.mono fun t ht => ⟨(D.fiber ht).restrictionIndex h i, ht, hEq t ht⟩
    obtain ⟨j, hNear⟩ := p.eventually_choose_finite A hA hCover
    refine ⟨j, hNear.mono fun t ht => ⟨ht.1, ?_⟩⟩
    exact (D.cut_strictMono t ht.1 r r.centroid r.centroid_mem_interior).injective
      ((hEq t ht.1).symm.trans ht.2)
  choose I hI using hChoice
  have hPair (s r : SimplexFace K) : ∀ᶠ t in p.toFilter, ∀ h : r.val ⊆ s.val,
      ∀ i, ∃ ht : t ∈ C, (D.fiber ht).restrictionIndex h i = I s r h i := by
    by_cases h : r.val ⊆ s.val
    · filter_upwards [eventually_all.mpr (hI s r h)] with t ht h' i
      exact ht i
    · exact Eventually.of_forall fun _ h' => (h h').elim
  have hAll : ∀ᶠ t in p.toFilter, t ∈ C ∧ ∀ (s r : SimplexFace K) (h : r.val ⊆ s.val) i,
      ∃ ht : t ∈ C, (D.fiber ht).restrictionIndex h i = I s r h i :=
    hCNear.and (eventually_all.mpr fun s => eventually_all.mpr (hPair s))
  obtain ⟨B, hB, hGood⟩ := p.mem_toFilter_iff.mp hAll
  exact ⟨B, hB, fun _ ht => (hGood ht).1, fun {s r} => I s r, fun t ht s r h i =>
    ((hGood ht).2 s r h i).choose_spec⟩

end FamilySimplexSections

end LeanOMIN
