import LeanOMIN.Chapter5.FiberTransfer

/-!
# Definable families of maps

The parameter is shared by the domain and codomain. Taking the generic
fiber of the graph gives the graph of a map on the generic fibers.
-/

open Set Filter Function

namespace LeanOMIN

namespace DefinableGerm

variable {S : OMinStructure} {m n k : ℕ} {l : Filter (Rn m)}

/-- Convert a relation on parameter, input and output to a family with
the input and output blocks appended. -/
def familyRelation (R : Set ((Rn m × Rn n) × Rn k)) : Set (Rn m × Rn (n + k)) :=
  {p | ((p.1, (splitAtEquiv n k p.2).1), (splitAtEquiv n k p.2).2) ∈ R}

@[simp] theorem mem_familyRelation_append {R : Set ((Rn m × Rn n) × Rn k)}
    {t : Rn m} {u : Rn n} {v : Rn k} :
    (t, Fin.append u v) ∈ familyRelation R ↔ ((t, u), v) ∈ R := by
  simp [familyRelation]

/-- Regard a family with appended input and output blocks as an ordinary relation. -/
def graphRelation (Γ : Set (Rn m × Rn (n + k))) : Set ((Rn m × Rn n) × Rn k) :=
  {p | (p.1.1, Fin.append p.1.2 p.2) ∈ Γ}

theorem definable_familyRelation {R : Set ((Rn m × Rn n) × Rn k)}
    (hR : DefinableSetOf S.Definable R) : DefinableSetOf S.Definable (familyRelation R) := by
  let P := Rn m × Rn (n + k)
  have ht := S.definableMap_prod_fst (Rn m) (Rn (n + k))
  have hw := S.definableMap_prod_snd (Rn m) (Rn (n + k))
  have hFirst : S.DefinableMap univ (fun z : Rn (n + k) => (splitAtEquiv n k z).1) :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb k) S.definable_univ
  have hSecond : S.DefinableMap univ (fun z : Rn (n + k) => (splitAtEquiv n k z).2) :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb n) S.definable_univ
  have hu : S.DefinableMap (univ : Set P) (fun p => (splitAtEquiv n k p.2).1) :=
    S.definable_comp (f := Prod.snd) (g := fun z => (splitAtEquiv n k z).1) hw hFirst (mapsTo_univ _ _)
  have hv : S.DefinableMap (univ : Set P) (fun p => (splitAtEquiv n k p.2).2) :=
    S.definable_comp (f := Prod.snd) (g := fun z => (splitAtEquiv n k z).2) hw hSecond (mapsTo_univ _ _)
  simpa only [familyRelation, mem_univ, true_and] using
    S.definable_preimageOn (S.definableMap_prodMk (S.definableMap_prodMk ht hu) hv) hR

theorem definable_graphRelation {Γ : Set (Rn m × Rn (n + k))}
    (hΓ : DefinableSetOf S.Definable Γ) : DefinableSetOf S.Definable (graphRelation Γ) := by
  let P := Rn m × Rn n
  have hP := S.definableMap_prod_fst P (Rn k)
  have hv := S.definableMap_prod_snd P (Rn k)
  have ht := S.definable_comp hP (S.definableMap_prod_fst (Rn m) (Rn n)) (mapsTo_univ _ _)
  have hu := S.definable_comp hP (S.definableMap_prod_snd (Rn m) (Rn n)) (mapsTo_univ _ _)
  simpa only [graphRelation, mem_univ, true_and] using
    S.definable_preimageOn (S.definableMap_prodMk ht (definableMap_append_encoded hu hv)) hΓ

theorem append_vectorOfFun_mem_genericFiber_iff {Γ : Set (Rn m × Rn (n + k))}
    {f : Rn m → Rn n} {g : Rn m → Rn k}
    (hf : S.DefinableMap univ f) (hg : S.DefinableMap univ g) :
    Fin.append (vectorOfFun f hf) (vectorOfFun g hg) ∈ genericFiber S l Γ ↔
      ∀ᶠ t in l, (t, Fin.append (f t) (g t)) ∈ Γ := by
  rw [← vectorOfFun_append hf hg, vectorOfFun_mem_genericFiber_iff]

end DefinableGerm

/-- A definable map between two families over the same parameter space. -/
structure DefinableFamilyMap (S : OMinStructure) {m n k : ℕ}
    (X : Set (Rn m × Rn n)) (Y : Set (Rn m × Rn k)) where
  toFun : Rn m × Rn n → Rn k
  definable_domain : DefinableSetOf S.Definable X
  definable_toFun : S.DefinableMap X toFun
  mapsInto : ∀ p ∈ X, (p.1, toFun p) ∈ Y

namespace DefinableFamilyMap

open DefinableGerm

variable {S : OMinStructure} {m n k : ℕ} {l : Filter (Rn m)}
    {X : Set (Rn m × Rn n)} {Y : Set (Rn m × Rn k)}

def graph (f : DefinableFamilyMap S X Y) : Set (Rn m × Rn (n + k)) :=
  familyRelation (rawGraph X f.toFun)

theorem definable_graph (f : DefinableFamilyMap S X Y) :
    DefinableSetOf S.Definable f.graph := definable_familyRelation f.definable_toFun

@[simp] theorem mem_graph_append_iff (f : DefinableFamilyMap S X Y)
    {t : Rn m} {u : Rn n} {v : Rn k} :
    (t, Fin.append u v) ∈ f.graph ↔ (t, u) ∈ X ∧ v = f.toFun (t, u) :=
  mem_familyRelation_append

theorem graph_prefix_eq (f : DefinableFamilyMap S X Y) : genericFiberPrefix f.graph = X := by
  ext ⟨t, u⟩
  exact ⟨fun ⟨_, h⟩ => (f.mem_graph_append_iff.mp h).1,
    fun h => ⟨f.toFun (t, u), f.mem_graph_append_iff.mpr ⟨h, rfl⟩⟩⟩

theorem mem_domain_iff_exists (f : DefinableFamilyMap S X Y) (p : Fin n → DefinableGerm S l) :
    p ∈ genericFiber S l X ↔ ∃ q, Fin.append p q ∈ genericFiber S l f.graph := by
  rw [← mem_genericFiberPrefix_iff f.definable_graph, f.graph_prefix_eq]

theorem mem_range_of_mem_graph (f : DefinableFamilyMap S X Y)
    {p : Fin n → DefinableGerm S l} {q : Fin k → DefinableGerm S l}
    (h : Fin.append p q ∈ genericFiber S l f.graph) : q ∈ genericFiber S l Y := by
  obtain ⟨u, hu, rfl⟩ := exists_vectorRep p
  obtain ⟨v, hv, rfl⟩ := exists_vectorRep q
  rw [append_vectorOfFun_mem_genericFiber_iff hu hv] at h
  apply (vectorOfFun_mem_genericFiber_iff hv).mpr
  filter_upwards [h] with t ht
  obtain ⟨hX, hV⟩ := f.mem_graph_append_iff.mp ht
  rw [hV]
  exact f.mapsInto _ hX

theorem eq_of_mem_graph (f : DefinableFamilyMap S X Y)
    {p : Fin n → DefinableGerm S l} {q r : Fin k → DefinableGerm S l}
    (hq : Fin.append p q ∈ genericFiber S l f.graph)
    (hr : Fin.append p r ∈ genericFiber S l f.graph) : q = r := by
  obtain ⟨u, hu, rfl⟩ := exists_vectorRep p
  obtain ⟨v, hv, rfl⟩ := exists_vectorRep q
  obtain ⟨w, hw, rfl⟩ := exists_vectorRep r
  rw [append_vectorOfFun_mem_genericFiber_iff hu hv] at hq
  rw [append_vectorOfFun_mem_genericFiber_iff hu hw] at hr
  apply vectorOfFun_eq_iff.mpr
  filter_upwards [hq, hr] with t htq htr
  exact (f.mem_graph_append_iff.mp htq).2.trans (f.mem_graph_append_iff.mp htr).2.symm

/-- The map induced on generic fibers by a definable family. -/
noncomputable def genericMap (l : Filter (Rn m)) (f : DefinableFamilyMap S X Y) :
    genericFiber S l X → genericFiber S l Y := fun p =>
  let q := (f.mem_domain_iff_exists p.val).mp p.property
  ⟨q.choose, f.mem_range_of_mem_graph q.choose_spec⟩

theorem genericMap_mem_graph (f : DefinableFamilyMap S X Y) (p : genericFiber S l X) :
    Fin.append p.val (f.genericMap l p).val ∈ genericFiber S l f.graph :=
  ((f.mem_domain_iff_exists p.val).mp p.property).choose_spec

theorem genericMap_eq_iff_mem_graph (f : DefinableFamilyMap S X Y)
    (p : genericFiber S l X) (q : Fin k → DefinableGerm S l) :
    (f.genericMap l p).val = q ↔ Fin.append p.val q ∈ genericFiber S l f.graph :=
  ⟨fun he => he ▸ f.genericMap_mem_graph p, f.eq_of_mem_graph (f.genericMap_mem_graph p)⟩

end DefinableFamilyMap

end LeanOMIN
