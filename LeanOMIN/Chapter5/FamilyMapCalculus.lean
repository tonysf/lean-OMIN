import LeanOMIN.Chapter5.FamilyMapDescent

/-!
# Calculus of definable families of maps

Equality, composition and images of definable maps commute with passing
to the generic fiber.
-/

open Set Filter Function

namespace LeanOMIN.DefinableFamilyMap

open DefinableGerm

variable {S : OMinStructure} {m n k d : ℕ} {l : Filter (Rn m)}
    {X : Set (Rn m × Rn n)} {Y : Set (Rn m × Rn k)} {Z : Set (Rn m × Rn d)}

private theorem exists_append {α : Type*} (w : Fin (n + k) → α) :
    ∃ (u : Fin n → α) (v : Fin k → α), Fin.append u v = w := by
  refine ⟨fun i => w (Fin.castAdd k i), fun i => w (Fin.natAdd n i), ?_⟩
  funext i
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i

theorem genericMap_eq_iff_graph_eq (f g : DefinableFamilyMap S X Y) :
    f.genericMap l = g.genericMap l ↔ genericFiber S l f.graph = genericFiber S l g.graph := by
  constructor
  · intro he
    ext w
    obtain ⟨u, v, rfl⟩ := exists_append w
    constructor
    · intro hf
      let p : genericFiber S l X := ⟨u, (f.mem_domain_iff_exists u).mpr ⟨v, hf⟩⟩
      have h := (f.genericMap_eq_iff_mem_graph p v).mpr hf
      exact (g.genericMap_eq_iff_mem_graph p v).mp (by rwa [← he])
    · intro hg
      let p : genericFiber S l X := ⟨u, (g.mem_domain_iff_exists u).mpr ⟨v, hg⟩⟩
      have h := (g.genericMap_eq_iff_mem_graph p v).mpr hg
      exact (f.genericMap_eq_iff_mem_graph p v).mp (by rwa [he])
  · intro he
    funext p
    apply Subtype.ext
    apply f.eq_of_mem_graph (f.genericMap_mem_graph p)
    rw [he]
    exact g.genericMap_mem_graph p

/-- Coste Exercise 5.14. Equality of induced maps is eventual equality
of the maps on each real fiber. -/
theorem genericMap_eq_iff_eventually_eq [DecidesDefinable S l] (f g : DefinableFamilyMap S X Y) :
    f.genericMap l = g.genericMap l ↔ ∀ᶠ t in l, ∀ u, (t, u) ∈ X → f.toFun (t, u) = g.toFun (t, u) := by
  rw [genericMap_eq_iff_graph_eq, genericFiber_eq_iff_eventually f.definable_graph g.definable_graph]
  refine eventually_congr (Eventually.of_forall fun t => ⟨?_, ?_⟩)
  · intro h u hu
    exact (g.mem_graph_append_iff.mp
      ((h (Fin.append u (f.toFun (t, u)))).mp (f.mem_graph_append_iff.mpr ⟨hu, rfl⟩))).2
  · intro h w
    obtain ⟨u, v, rfl⟩ := exists_append w
    rw [f.mem_graph_append_iff, g.mem_graph_append_iff]
    exact and_congr_right (fun hu => by rw [h u hu])

/-- Composition of two maps with the same parameter. -/
def comp (g : DefinableFamilyMap S Y Z) (f : DefinableFamilyMap S X Y) :
    DefinableFamilyMap S X Z where
  toFun p := g.toFun (p.1, f.toFun p)
  definable_domain := f.definable_domain
  definable_toFun :=
    S.definable_comp (S.definableMap_prodMk
      (S.definable_restrict (subset_univ _) f.definable_domain (S.definableMap_prod_fst _ _)) f.definable_toFun)
      g.definable_toFun f.mapsInto
  mapsInto p hp := g.mapsInto _ (f.mapsInto p hp)

theorem mem_graph_comp (g : DefinableFamilyMap S Y Z) (f : DefinableFamilyMap S X Y)
    {u : Fin n → DefinableGerm S l} {v : Fin k → DefinableGerm S l} {w : Fin d → DefinableGerm S l}
    (hf : Fin.append u v ∈ genericFiber S l f.graph)
    (hg : Fin.append v w ∈ genericFiber S l g.graph) :
    Fin.append u w ∈ genericFiber S l (g.comp f).graph := by
  obtain ⟨U, hU, rfl⟩ := exists_vectorRep u
  obtain ⟨V, hV, rfl⟩ := exists_vectorRep v
  obtain ⟨W, hW, rfl⟩ := exists_vectorRep w
  rw [append_vectorOfFun_mem_genericFiber_iff hU hV] at hf
  rw [append_vectorOfFun_mem_genericFiber_iff hV hW] at hg
  apply (append_vectorOfFun_mem_genericFiber_iff hU hW).mpr
  filter_upwards [hf, hg] with t htF htG
  obtain ⟨hu, hv⟩ := f.mem_graph_append_iff.mp htF
  obtain ⟨_, hw⟩ := g.mem_graph_append_iff.mp htG
  exact (g.comp f).mem_graph_append_iff.mpr ⟨hu, by simpa only [comp, hv] using hw⟩

/-- Passing to the generic fiber commutes with composition. -/
theorem genericMap_comp (g : DefinableFamilyMap S Y Z) (f : DefinableFamilyMap S X Y) :
    (g.comp f).genericMap l = g.genericMap l ∘ f.genericMap l := by
  funext p
  apply Subtype.ext
  apply ((g.comp f).genericMap_eq_iff_mem_graph p _).mpr
  exact g.mem_graph_comp f (f.genericMap_mem_graph p) (g.genericMap_mem_graph (f.genericMap l p))

/-- The parameterwise image of a subfamily under a family of maps. -/
def imageFamily (f : DefinableFamilyMap S X Y) (A : Set (Rn m × Rn n)) :
    Set (Rn m × Rn k) :=
  {p | ∃ u, (p.1, u) ∈ A ∧ f.toFun (p.1, u) = p.2}

theorem definable_imageFamily (f : DefinableFamilyMap S X Y) {A : Set (Rn m × Rn n)}
    (hA : DefinableSetOf S.Definable A) (hSub : A ⊆ X) :
    DefinableSetOf S.Definable (f.imageFamily A) := by
  have hDef := S.definableMap_prodMk
    (S.definable_restrict (subset_univ _) hA (S.definableMap_prod_fst (Rn m) (Rn n)))
    (S.definable_restrict hSub hA f.definable_toFun)
  convert S.definable_image hDef using 1
  ext ⟨t, v⟩
  change (∃ u, (t, u) ∈ A ∧ f.toFun (t, u) = v) ↔
    ∃ p ∈ A, (p.1, f.toFun p) = (t, v)
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(t, u), hu, rfl⟩
  · rintro ⟨⟨t', u⟩, hU, he⟩
    have ht : t' = t := congrArg Prod.fst he
    subst t'
    exact ⟨u, hU, congrArg Prod.snd he⟩

/-- Passing to the generic fiber commutes with taking parameterwise images. -/
theorem mem_genericFiber_imageFamily_iff (f : DefinableFamilyMap S X Y)
    {A : Set (Rn m × Rn n)} (hA : DefinableSetOf S.Definable A) (hSub : A ⊆ X)
    (v : Fin k → DefinableGerm S l) :
    v ∈ genericFiber S l (f.imageFamily A) ↔
      ∃ u ∈ genericFiber S l A, Fin.append u v ∈ genericFiber S l f.graph := by
  obtain ⟨V, hV, rfl⟩ := exists_vectorRep v
  rw [vectorOfFun_mem_genericFiber_iff hV]
  constructor
  · intro h
    let R : Set (Rn m × Rn n) := {q | q ∈ A ∧ (q.1, Fin.append q.2 (V q.1)) ∈ f.graph}
    have ht := S.definableMap_prod_fst (Rn m) (Rn n)
    have hu := S.definableMap_prod_snd (Rn m) (Rn n)
    have hv := S.definable_comp ht hV (mapsTo_univ _ _)
    have hR' : DefinableSetOf S.Definable {q : Rn m × Rn n |
        (q.1, Fin.append q.2 (V q.1)) ∈ f.graph} := by
      simpa only [mem_univ, true_and] using
        S.definable_preimageOn (S.definableMap_prodMk ht (definableMap_append_encoded hu hv)) f.definable_graph
    have hR : DefinableSetOf S.Definable R := S.definable_inter hA hR'
    have hNear : ∀ᶠ t in l, ∃ u, (t, u) ∈ R := h.mono fun t ⟨u, hu, he⟩ =>
      ⟨u, hu, f.mem_graph_append_iff.mpr ⟨hSub hu, he.symm⟩⟩
    obtain ⟨U, hU, hNear⟩ := S.exists_definable_witness_eventually hR hNear
    exact ⟨vectorOfFun U hU, (vectorOfFun_mem_genericFiber_iff hU).mpr (hNear.mono fun _ h => h.1),
      (append_vectorOfFun_mem_genericFiber_iff hU hV).mpr (hNear.mono fun _ h => h.2)⟩
  · rintro ⟨u, hu, hG⟩
    obtain ⟨U, hU, rfl⟩ := exists_vectorRep u
    rw [vectorOfFun_mem_genericFiber_iff hU] at hu
    rw [append_vectorOfFun_mem_genericFiber_iff hU hV] at hG
    filter_upwards [hu, hG] with t htA htG
    exact ⟨U t, htA, (f.mem_graph_append_iff.mp htG).2.symm⟩

end LeanOMIN.DefinableFamilyMap
