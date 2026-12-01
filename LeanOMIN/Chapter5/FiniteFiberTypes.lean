import LeanOMIN.Chapter5.LowDimensionalHardt

open Set Function

namespace LeanOMIN

/-- The real fiber of a family at a fixed parameter. -/
def familyFiber {m n : ℕ} (X : Set (Rn m × Rn n)) (t : Rn m) : Set (Rn n) :=
  {x | (t, x) ∈ X}

namespace DefinableFamilyTrivialization

variable {S : OMinStructure} {m n : ℕ} {ι : Type*} {X : Set (Rn m × Rn n)}
  {Y : ι → Set (Rn m × Rn n)} {C : Set (Rn m)}

/-- A compatible trivialization gives a definable homeomorphism of its model
with any of its real fibers. -/
def fiberHomeomorph (T : DefinableFamilyTrivialization S X Y C) {t : Rn m} (ht : t ∈ C) :
    DefinableHomeomorph S T.model (familyFiber X t) := by
  let r (x : Rn n) := (t, x)
  let f (x : Rn n) := (T.homeomorph.forward (r x)).2
  let g (x : Rn n) := (T.homeomorph.inverse (r x)).2
  let F := familyFiber X t
  have hFwd (x : Rn n) (hx : x ∈ T.model) : (t, f x) = T.homeomorph.forward (r x) :=
    Prod.ext (T.preserves_base (r x) ⟨ht, hx⟩).symm rfl
  have hInv (x : Rn n) (hx : x ∈ F) : (t, g x) = T.homeomorph.inverse (r x) :=
    Prod.ext (T.inverse_preserves_base (show r x ∈ restrictFamily X C from ⟨ht, hx⟩)).symm rfl
  have hR : S.DefinableMap (univ : Set (Rn n)) r := S.definableMap_prodMk
    (S.definable_const _ t S.definable_univ)
    (S.definableMap_coordinateEmbedding (Embedding.refl (Fin n)) S.definable_univ)
  have hF : S.Definable F := by
    have h := S.definable_preimageOn hR T.homeomorph.definable_target
    simpa only [r, F, familyFiber, restrictFamily, mem_univ, mem_setOf_eq, true_and, ht] using h
  have hModelDef : DefinableSetOf S.Definable T.model := T.definable_model
  have hFiberDef : DefinableSetOf S.Definable F := hF
  have hRa : S.DefinableMap T.model r := S.definable_restrict (subset_univ _) hModelDef hR
  have hRb : S.DefinableMap F r := S.definable_restrict (subset_univ _) hFiberDef hR
  have hRaMap : MapsTo r T.model (C ×ˢ T.model) := fun _ hx => ⟨ht, hx⟩
  have hRbMap : MapsTo r F (restrictFamily X C) := fun _ hx => ⟨ht, hx⟩
  have hRtc : Continuous r := continuous_const.prodMk continuous_id
  have hfDef : S.DefinableMap T.model f := S.definable_comp (f := r) (g := T.forwardFamily.toFun)
    hRa T.forwardFamily.definable_toFun hRaMap
  have hgDef : S.DefinableMap F g := S.definable_comp (f := r) (g := T.inverseFamily.toFun)
    hRb T.inverseFamily.definable_toFun hRbMap
  refine ⟨f, g, ?_, ?_, ?_, hfDef, hgDef,
    T.homeomorph.continuous_forward.snd.comp hRtc.continuousOn hRaMap,
    T.homeomorph.continuous_inverse.snd.comp hRtc.continuousOn hRbMap⟩
  · intro x hx
    exact (T.forwardFamily.mapsInto _ (hRaMap hx)).2
  · intro x hx
    exact (T.inverseFamily.mapsInto _ (hRbMap hx)).2
  · constructor
    · intro x hx
      change (T.homeomorph.inverse (t, f x)).2 = x
      rw [hFwd x hx]
      exact congrArg Prod.snd (T.homeomorph.invOn.1 (hRaMap hx))
    · intro x hx
      change (T.homeomorph.forward (t, g x)).2 = x
      rw [hInv x hx]
      exact congrArg Prod.snd (T.homeomorph.invOn.2 (hRbMap hx))

theorem fiberHomeomorph_mem_part (T : DefinableFamilyTrivialization S X Y C) {t : Rn m} (ht : t ∈ C)
    (i : ι) {x : Rn n} (hx : x ∈ T.model) :
    (t, (T.fiberHomeomorph ht).forward x) ∈ Y i ↔ x ∈ T.modelParts i := by
  have he : (t, (T.fiberHomeomorph ht).forward x) = T.homeomorph.forward (t, x) :=
    Prod.ext (T.preserves_base (t, x) ⟨ht, hx⟩).symm rfl
  rw [he]
  exact T.compatible i (t, x) ⟨ht, hx⟩

/-- Any two fibers over a common trivialization piece are definably
homeomorphic, compatibly with each designated subfamily. -/
theorem exists_compatible_fiberHomeomorph (T : DefinableFamilyTrivialization S X Y C)
    {r t : Rn m} (hr : r ∈ C) (ht : t ∈ C) :
    ∃ e : DefinableHomeomorph S (familyFiber X r) (familyFiber X t),
      ∀ i x, x ∈ familyFiber X r → ((t, e.forward x) ∈ Y i ↔ (r, x) ∈ Y i) := by
  let e := T.fiberHomeomorph hr
  let f := T.fiberHomeomorph ht
  refine ⟨e.symm.trans f, ?_⟩
  intro i x hx
  have hx' := e.maps_inverse hx
  have hr' := T.fiberHomeomorph_mem_part hr i hx'
  change (r, e.forward (e.inverse x)) ∈ Y i ↔ e.inverse x ∈ T.modelParts i at hr'
  rw [e.invOn.2 hx] at hr'
  exact (T.fiberHomeomorph_mem_part ht i hx').trans hr'.symm

end DefinableFamilyTrivialization

/-- A finite collection of reference parameters represents the compatible
definable topological types occurring over the base. -/
def HasFiniteCompatibleFiberTypes (S : OMinStructure) {m n : ℕ} {ι : Type*}
    (B : Set (Rn m)) (X : Set (Rn m × Rn n)) (Y : ι → Set (Rn m × Rn n)) : Prop :=
  ∃ R : Set (Rn m), R.Finite ∧ R ⊆ B ∧ ∀ t ∈ B, ∃ r ∈ R,
    ∃ e : DefinableHomeomorph S (familyFiber X r) (familyFiber X t),
      ∀ i x, x ∈ familyFiber X r → ((t, e.forward x) ∈ Y i ↔ (r, x) ∈ Y i)

/-- Coste, Corollary 5.25, as a consequence of a compatible Hardt partition. -/
theorem IsDefinablePartition.hasFiniteCompatibleFiberTypes {S : OMinStructure} {m n : ℕ} {ι : Type*}
    {B : Set (Rn m)} {X : Set (Rn m × Rn n)} {Y : ι → Set (Rn m × Rn n)} {P : Set (Set (Rn m))}
    (hP : IsDefinablePartition S B P) (hTriv : ∀ C ∈ P, Nonempty (DefinableFamilyTrivialization S X Y C)) :
    HasFiniteCompatibleFiberTypes S B X Y := by
  classical
  letI : Finite P := hP.finite.to_subtype
  choose a ha using fun i : P => hP.nonempty i.val i.property
  refine ⟨range a, finite_range a, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hP.subset i.property (ha i)
  · intro t ht
    have ht' : t ∈ ⋃₀ P := hP.cover.symm ▸ ht
    obtain ⟨C, hC, htC⟩ := ht'
    obtain ⟨T⟩ := hTriv C hC
    let b : P := ⟨C, hC⟩
    exact ⟨a b, mem_range_self b, T.exists_compatible_fiberHomeomorph (ha b) htC⟩

/-- Finitely many compatible fiber types occur over any definable base of
dimension at most one. -/
theorem OMinStructure.hasFiniteCompatibleFiberTypes_of_dim_le_one (S : OMinStructure)
    {m n : ℕ} {ι : Type*} [Finite ι] {B : Set (Rn m)} (hB : S.Definable B) (hDim : S.dim B ≤ (1 : WithBot ℕ))
    {X : Set (Rn m × Rn n)} {Y : ι → Set (Rn m × Rn n)}
    (hX : DefinableSetOf S.Definable X) (hY : ∀ i, DefinableSetOf S.Definable (Y i)) :
    HasFiniteCompatibleFiberTypes S B X Y := by
  obtain ⟨_, hP, hTriv⟩ := S.exists_hardt_partition_of_dim_le_one hB hDim hX hY
  exact hP.hasFiniteCompatibleFiberTypes hTriv

/-- Finitely many compatible fiber types occur for line fibers over any
finite-dimensional definable parameter space. -/
theorem OMinStructure.hasFiniteCompatibleLineFiberTypes (S : OMinStructure)
    {m : ℕ} {ι : Type*} [Finite ι] {X : Set (Rn m × Rn 1)} {Y : ι → Set (Rn m × Rn 1)}
    (hX : DefinableSetOf S.Definable X) (hY : ∀ i, DefinableSetOf S.Definable (Y i)) :
    HasFiniteCompatibleFiberTypes S univ X Y := by
  obtain ⟨_, hP, hTriv⟩ := S.exists_trivialization_partition_of_type_local hX
    (fun p => S.exists_lineFiberTrivialization_near_type p hX hY)
  exact hP.hasFiniteCompatibleFiberTypes hTriv

end LeanOMIN
