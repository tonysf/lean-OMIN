import LeanOMIN.Ominimal.Coordinates

open Set

namespace LeanOMIN

private theorem encodePair {α β : Type*} [RnEncoding α] [RnEncoding β] (x : α) (y : β) :
    RnEncoding.equiv (α := α × β) (x, y) =
      Fin.append (RnEncoding.equiv x) (RnEncoding.equiv y) :=
  splitAtEquiv_symm_apply _ _

private theorem fin_append_mem_encodePair {α β : Type*} [RnEncoding α] [RnEncoding β]
    {E : Set (α × β)} (x : α) (y : β) :
    Fin.append (RnEncoding.equiv x) (RnEncoding.equiv y) ∈ encodeSet (α × β) E ↔ (x, y) ∈ E := by
  rw [← encodePair]
  change (RnEncoding.equiv (α := α × β)).symm (RnEncoding.equiv (α := α × β) (x, y)) ∈ E ↔ _
  rw [Equiv.symm_apply_apply]

/-- Keep the entire first block and select distinct coordinates in the second block. -/
private def keepBase {a b c : ℕ} (e : Fin b ↪ Fin c) : Fin (a + b) ↪ Fin (a + c) :=
  finSumFinEquiv.symm.toEmbedding.trans <|
    ((Function.Embedding.refl (Fin a)).sumMap e).trans finSumFinEquiv.toEmbedding

private theorem append_comp_keepBase {a b c : ℕ} (e : Fin b ↪ Fin c) (x : Rn a) (y : Rn c) :
    Fin.append x y ∘ keepBase e = Fin.append x (y ∘ e) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    change (Fin.append x y) (finSumFinEquiv
      ((Function.Embedding.refl (Fin a)).sumMap e (finSumFinEquiv.symm (Fin.castAdd b j)))) = _
    simp
  · intro j
    change (Fin.append x y) (finSumFinEquiv
      ((Function.Embedding.refl (Fin a)).sumMap e (finSumFinEquiv.symm (Fin.natAdd a j)))) = _
    simp

namespace OMinStructure

/-- Combining two definable functions on the same domain gives a definable pair. -/
theorem definableMap_prodMk (S : OMinStructure) {α β γ : Type*}
    [RnEncoding α] [RnEncoding β] [RnEncoding γ] {A : Set α} {f : α → β} {g : α → γ}
    (hf : S.DefinableMap A f) (hg : S.DefinableMap A g) :
    S.DefinableMap A (fun x => (f x, g x)) := by
  let a := RnEncoding.dim α
  let b := RnEncoding.dim β
  let c := RnEncoding.dim γ
  let ef : Fin (a + b) ↪ Fin (a + (b + c)) := keepBase (Fin.castAddEmb c)
  let eg : Fin (a + c) ↪ Fin (a + (b + c)) := keepBase (Fin.natAddEmb b)
  have hF : S.Definable ((fun z => z ∘ ef) ⁻¹' encodeSet (α × β) (rawGraph A f)) :=
    S.definable_preimage_coordinateEmbedding ef hf
  have hG : S.Definable ((fun z => z ∘ eg) ⁻¹' encodeSet (α × γ) (rawGraph A g)) :=
    S.definable_preimage_coordinateEmbedding eg hg
  change S.Definable (encodeSet (α × (β × γ)) (rawGraph A (fun x => (f x, g x))))
  convert S.definable_inter hF hG using 1
  ext z
  obtain ⟨⟨x, y, w⟩, rfl⟩ := (RnEncoding.equiv (α := α × (β × γ))).surjective z
  rw [encodePair, fin_append_mem_encodePair, mem_inter_iff]
  change (x ∈ A ∧ (y, w) = (f x, g x)) ↔
    (Fin.append (RnEncoding.equiv x) (RnEncoding.equiv (y, w)) ∘ ef ∈
        encodeSet (α × β) (rawGraph A f)) ∧
      (Fin.append (RnEncoding.equiv x) (RnEncoding.equiv (y, w)) ∘ eg ∈
        encodeSet (α × γ) (rawGraph A g))
  simp only [ef, eg, encodePair, append_comp_keepBase]
  have hleft : Fin.append (RnEncoding.equiv y) (RnEncoding.equiv w) ∘ Fin.castAddEmb c =
      RnEncoding.equiv y := by
    funext j
    exact Fin.append_left _ _ j
  have hright : Fin.append (RnEncoding.equiv y) (RnEncoding.equiv w) ∘ Fin.natAddEmb b =
      RnEncoding.equiv w := by
    funext j
    exact Fin.append_right _ _ j
  rw [hleft, hright, fin_append_mem_encodePair, fin_append_mem_encodePair]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx, congrArg Prod.fst h⟩, ⟨hx, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨hx, hy⟩, ⟨_, hw⟩⟩
    exact ⟨hx, Prod.ext hy hw⟩

/-- Quantifying over the final factor of an encoded product is a coordinate projection. -/
theorem definable_existsLast (S : OMinStructure) {α β : Type} [RnEncoding α] [RnEncoding β]
    {P : α → β → Prop} (h : DefinableSetOf S.Definable {p : α × β | P p.1 p.2}) :
    DefinableSetOf S.Definable {x | ∃ y, P x y} := by
  let a := RnEncoding.dim α
  let b := RnEncoding.dim β
  change S.Definable (encodeSet α _)
  convert S.definable_projection (m := a) (n := b) h using 1
  ext z
  let x := (RnEncoding.equiv (α := α)).symm z
  have hw (y : β) : Fin.append z (RnEncoding.equiv y) ∈
      encodeSet (α × β) {p : α × β | P p.1 p.2} ↔ P x y := by
    change P ((RnEncoding.equiv (α := α)).symm ((splitAtEquiv a b (Fin.append z _)).1))
      ((RnEncoding.equiv (α := β)).symm ((splitAtEquiv a b (Fin.append z _)).2)) ↔ _
    simp [x]
  change (∃ y, P x y) ↔ ∃ w, _
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨RnEncoding.equiv y, (hw y).mpr hy⟩
  · rintro ⟨w, hw'⟩
    obtain ⟨y, rfl⟩ := (RnEncoding.equiv (α := β)).surjective w
    exact ⟨y, (hw y).mp hw'⟩

/-- On its domain of definability, a definable map pulls back definable sets to definable sets. -/
theorem definable_preimageOn (S : OMinStructure) {α β : Type*} [RnEncoding α] [RnEncoding β]
    {A : Set α} {B : Set β} {f : α → β} (hf : S.DefinableMap A f)
    (hB : DefinableSetOf S.Definable B) :
    DefinableSetOf S.Definable {x ∈ A | f x ∈ B} := by
  let a := RnEncoding.dim α
  let b := RnEncoding.dim β
  let graph := encodeSet (α × β) (rawGraph A f)
  let target := rawProdSet a b Set.univ (encodeSet β B)
  have htarget : S.Definable target := S.definable_prod S.definable_univ hB
  have hproj : S.Definable (prefixProjection a b (graph ∩ target)) :=
    S.definable_projection (S.definable_inter hf htarget)
  change S.Definable (encodeSet α _)
  convert hproj using 1
  ext z
  obtain ⟨x, rfl⟩ := (RnEncoding.equiv (α := α)).surjective z
  simp only [encodeSet, Set.mem_preimage, Equiv.symm_apply_apply, Set.mem_setOf_eq,
    mem_prefixProjection]
  constructor
  · rintro ⟨hx, hfx⟩
    refine ⟨RnEncoding.equiv (f x), (fin_append_mem_encodePair x (f x)).2 ⟨hx, rfl⟩, ?_⟩
    simp [target, encodeSet, hfx]
  · rintro ⟨w, hwG, hwB⟩
    obtain ⟨y, rfl⟩ := (RnEncoding.equiv (α := β)).surjective w
    have hg : x ∈ A ∧ y = f x := (fin_append_mem_encodePair x y).1 hwG
    have hy : y ∈ B := by simpa [target, encodeSet] using hwB
    exact ⟨hg.1, hg.2 ▸ hy⟩

/-- Strict comparison of two definable scalar functions on their common domain. -/
theorem definable_lt_of_definableMaps (S : OMinStructure) {α : Type*} [RnEncoding α]
    {A : Set α} {f g : α → ℝ} (hf : S.DefinableMap A f) (hg : S.DefinableMap A g) :
    DefinableSetOf S.Definable {x ∈ A | f x < g x} :=
  S.definable_preimageOn (S.definableMap_prodMk hf hg) (B := {p : ℝ × ℝ | p.1 < p.2})
    S.definable_lt

/-- Equality of two definable scalar functions on their common domain. -/
theorem definable_eq_of_definableMaps (S : OMinStructure) {α : Type*} [RnEncoding α]
    {A : Set α} {f g : α → ℝ} (hf : S.DefinableMap A f) (hg : S.DefinableMap A g) :
    DefinableSetOf S.Definable {x ∈ A | f x = g x} :=
  S.definable_preimageOn (S.definableMap_prodMk hf hg) (B := {p : ℝ × ℝ | p.1 = p.2})
    (S.definable_eq_coordinates (0 : Fin 2) 1)

/-- Quantifying over a unique real witness preserves definability. -/
theorem definable_existsUniqueReal (S : OMinStructure) {α : Type} [RnEncoding α]
    {P : α → ℝ → Prop} (h : DefinableSetOf S.Definable {p : α × ℝ | P p.1 p.2}) :
    DefinableSetOf S.Definable {x | ∃! y, P x y} := by
  let a := RnEncoding.dim α
  have hfirst : DefinableSetOf S.Definable {p : (α × ℝ) × ℝ | P p.1.1 p.1.2} :=
    S.definable_preimage_coordinateEmbedding (Fin.castAddEmb 1) h
  have hsecond : DefinableSetOf S.Definable {p : (α × ℝ) × ℝ | P p.1.1 p.2} := by
    change S.Definable (encodeSet ((α × ℝ) × ℝ) _)
    convert S.definable_preimage_coordinateEmbedding (keepBase (Fin.natAddEmb 1)) h using 1
    ext z
    obtain ⟨⟨⟨x, y⟩, w⟩, rfl⟩ := (RnEncoding.equiv (α := (α × ℝ) × ℝ)).surjective z
    rw [encodePair, fin_append_mem_encodePair, mem_preimage, encodePair]
    have hAssoc :
        Fin.append (Fin.append (RnEncoding.equiv x) (RnEncoding.equiv y)) (RnEncoding.equiv w) =
          Fin.append (RnEncoding.equiv x) (Fin.append (RnEncoding.equiv y) (RnEncoding.equiv w)) := by
      simpa only [Fin.cast_refl, Function.comp_id] using
        Fin.append_assoc (RnEncoding.equiv x) (RnEncoding.equiv y) (RnEncoding.equiv w)
    have hlast : Fin.append (RnEncoding.equiv y) (RnEncoding.equiv w) ∘ Fin.natAddEmb 1 =
        RnEncoding.equiv w := by
      funext i
      exact Fin.append_right _ _ i
    rw [hAssoc, append_comp_keepBase, hlast, fin_append_mem_encodePair]
    rfl
  have hne : DefinableSetOf S.Definable {p : (α × ℝ) × ℝ | p.1.2 ≠ p.2} :=
    S.definable_compl (S.definable_eq_coordinates (Fin.castAdd 1 (Fin.last a)) (Fin.last (a + 1)))
  have hdup : DefinableSetOf S.Definable {x | ∃ y z, P x y ∧ P x z ∧ y ≠ z} :=
    S.definable_existsLast (S.definable_existsLast (S.definable_inter hfirst
      (S.definable_inter hsecond hne)))
  have he := S.definable_inter (S.definable_existsLast h) (S.definable_compl hdup)
  change S.Definable (encodeSet α _)
  convert he using 1
  ext z
  let x := (RnEncoding.equiv (α := α)).symm z
  change (∃! y, P x y) ↔ (∃ y, P x y) ∧ ¬ ∃ y z, P x y ∧ P x z ∧ y ≠ z
  constructor
  · rintro ⟨y, hy, huniq⟩
    exact ⟨⟨y, hy⟩, fun ⟨u, v, hu, hv, hn⟩ => hn ((huniq u hu).trans (huniq v hv).symm)⟩
  · rintro ⟨⟨y, hy⟩, hnodup⟩
    refine ⟨y, hy, fun z hz => ?_⟩
    by_contra hne
    exact hnodup ⟨z, y, hz, hy, hne⟩

end OMinStructure

end LeanOMIN
