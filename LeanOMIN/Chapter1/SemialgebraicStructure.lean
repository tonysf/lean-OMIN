import LeanOMIN.Chapter1.SemialgebraicCoordinates
import LeanOMIN.Chapter1.HermiteSignature

/-!
# The semialgebraic structure over the reals

The structure's set predicate is semialgebraicity. Its graph operations
come from polynomial substitution and projection of encoded relations.
-/

open Set
open scoped Polynomial

namespace LeanOMIN

/-- Tarski–Seidenberg in the coordinate form used by `OMinStructure`. -/
def SemialgebraicProjectionClosed : Prop :=
  ∀ ⦃m n : ℕ⦄ ⦃A : Set (Rn (m + n))⦄, IsSemialgebraic A → IsSemialgebraic (prefixProjection m n A)

theorem semialgebraicProjectionClosed_of_hermiteSignature
    (hHermite : ∀ (p q : ℝ[X]), p ≠ 0 →
      (hermiteTraceMatrix p q).symmetricSignature = tarskiQuery p q) :
    SemialgebraicProjectionClosed := by
  intro m n A hA
  exact hA.prefixProjection_of_hermiteSignature hHermite

private theorem encodePairCoords {α β : Type*} [RnEncoding α] [RnEncoding β] (x : α) (y : β) :
    RnEncoding.equiv (α := α × β) (x, y) =
      Fin.append (RnEncoding.equiv x) (RnEncoding.equiv y) :=
  splitAtEquiv_symm_apply _ _

private theorem append_mem_encoded_pair {α β : Type*} [RnEncoding α] [RnEncoding β]
    {E : Set (α × β)} (x : α) (y : β) :
    Fin.append (RnEncoding.equiv x) (RnEncoding.equiv y) ∈ encodeSet (α × β) E ↔ (x, y) ∈ E := by
  rw [← encodePairCoords]
  change _ ∈ E ↔ _
  rw [Equiv.symm_apply_apply]

namespace IsSemialgebraic

variable {α β γ : Type*} [RnEncoding α] [RnEncoding β] [RnEncoding γ]

private theorem product_encoded {A : Set α} {B : Set β}
    (hA : IsSemialgebraic (encodeSet α A)) (hB : IsSemialgebraic (encodeSet β B)) :
    IsSemialgebraic (encodeSet (α × β) (A ×ˢ B)) :=
  hA.rawProd hB

private theorem constant_graph (A : Set α) (y : β) (hA : IsSemialgebraic (encodeSet α A)) :
    IsSemialgebraic (encodeSet (α × β) (rawGraph A fun _ => y)) := by
  have hy : encodeSet β {y} = {RnEncoding.equiv y} := by
    ext z
    change (RnEncoding.equiv (α := β)).symm z = y ↔ z = RnEncoding.equiv y
    exact (RnEncoding.equiv (α := β)).symm_apply_eq
  have hs : IsSemialgebraic (encodeSet β {y}) := hy ▸ singleton (RnEncoding.equiv y)
  exact product_encoded hA hs

private theorem restrict_graph {A B : Set α} {f : α → β} (hBA : B ⊆ A)
    (hB : IsSemialgebraic (encodeSet α B)) (hf : IsSemialgebraic (encodeSet (α × β) (rawGraph A f))) :
    IsSemialgebraic (encodeSet (α × β) (rawGraph B f)) := by
  convert hf.inter (product_encoded hB (B := Set.univ (α := β)) IsSemialgebraic.univ) using 1
  ext z
  obtain ⟨⟨x, y⟩, rfl⟩ := (RnEncoding.equiv (α := α × β)).surjective z
  simp only [encodeSet, mem_preimage, Equiv.symm_apply_apply, mem_inter_iff, mem_prod, mem_univ, and_true]
  change (x ∈ B ∧ y = f x) ↔ (x ∈ A ∧ y = f x) ∧ x ∈ B
  exact ⟨fun ⟨hx, h⟩ => ⟨⟨hBA hx, h⟩, hx⟩, fun ⟨⟨_, h⟩, hx⟩ => ⟨hx, h⟩⟩

private theorem piecewise_graph {A B : Set α} {f g : α → β} (hAB : Disjoint A B)
    (hf : IsSemialgebraic (encodeSet (α × β) (rawGraph A f)))
    (hg : IsSemialgebraic (encodeSet (α × β) (rawGraph B g))) :
    IsSemialgebraic (encodeSet (α × β) (rawGraph (A ∪ B) (piecewiseOn A f g))) := by
  convert hf.union hg using 1
  ext z
  obtain ⟨⟨x, y⟩, rfl⟩ := (RnEncoding.equiv (α := α × β)).surjective z
  simp only [encodeSet, mem_union, mem_preimage, Equiv.symm_apply_apply]
  change ((x ∈ A ∨ x ∈ B) ∧ y = piecewiseOn A f g x) ↔ (x ∈ A ∧ y = f x) ∨ (x ∈ B ∧ y = g x)
  by_cases hx : x ∈ A
  · have hx' : x ∉ B := fun hb => Set.disjoint_left.mp hAB hx hb
    simp [hx, hx']
  · simp [hx]

private theorem existsLast (hProj : SemialgebraicProjectionClosed) {P : α → β → Prop}
    (hP : IsSemialgebraic (encodeSet (α × β) {p : α × β | P p.1 p.2})) :
    IsSemialgebraic (encodeSet α {x | ∃ y, P x y}) := by
  convert hProj hP using 1
  ext z
  obtain ⟨x, rfl⟩ := (RnEncoding.equiv (α := α)).surjective z
  rw [mem_prefixProjection]
  change (∃ y, P ((RnEncoding.equiv (α := α)).symm (RnEncoding.equiv x)) y) ↔
    ∃ z, Fin.append (RnEncoding.equiv x) z ∈ encodeSet (α × β) {p : α × β | P p.1 p.2}
  simp only [Equiv.symm_apply_apply]
  have he (y : β) : Fin.append (RnEncoding.equiv x) (RnEncoding.equiv y) ∈
      encodeSet (α × β) {p : α × β | P p.1 p.2} ↔ P x y := append_mem_encoded_pair x y
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨RnEncoding.equiv y, (he y).mpr hy⟩
  · rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := (RnEncoding.equiv (α := β)).surjective z
    exact ⟨y, (he y).mp hz⟩

private theorem image_graph (hProj : SemialgebraicProjectionClosed) {A : Set α} {f : α → β}
    (hf : IsSemialgebraic (encodeSet (α × β) (rawGraph A f))) :
    IsSemialgebraic (encodeSet β (f '' A)) := by
  change IsSemialgebraic (encodeSet β {y | ∃ x ∈ A, f x = y})
  apply existsLast hProj (P := fun y x => x ∈ A ∧ f x = y)
  · have h := hf.reindex (finAddFlip (m := RnEncoding.dim α) (n := RnEncoding.dim β))
    convert h using 1
    ext z
    obtain ⟨⟨y, x⟩, rfl⟩ := (RnEncoding.equiv (α := β × α)).surjective z
    simp only [mem_reindexSet, encodePairCoords]
    have he : (reindexRn (finAddFlip (m := RnEncoding.dim α) (n := RnEncoding.dim β))).symm
        (Fin.append (RnEncoding.equiv y) (RnEncoding.equiv x)) =
        Fin.append (RnEncoding.equiv x) (RnEncoding.equiv y) := by
      funext i
      refine Fin.addCases ?_ ?_ i <;> intro k <;>
        simp [finAddFlip]
    rw [he, append_mem_encoded_pair, append_mem_encoded_pair]
    change (x ∈ A ∧ f x = y) ↔ x ∈ A ∧ y = f x
    rw [eq_comm (a := f x) (b := y)]

private theorem append_comp_leftMiddle {a b c : ℕ} (x : Rn a) (t : Rn c) (y : Rn b) :
    Fin.append (Fin.append x t) y ∘
      (Fin.addCases (fun i => Fin.castAdd b (Fin.castAdd c i)) (Fin.natAdd (a + c))) =
      Fin.append x y := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro k <;> simp

private theorem append_comp_middleRight {a b c : ℕ} (x : Rn a) (t : Rn c) (y : Rn b) :
    Fin.append (Fin.append x t) y ∘
      (Fin.addCases (Fin.natAdd (a + c)) (fun k => Fin.castAdd b (Fin.natAdd a k))) =
      Fin.append y t := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro k <;> simp

private theorem comp_graph (hProj : SemialgebraicProjectionClosed) {A : Set α} {B : Set β}
    {f : α → β} {g : β → γ} (hf : IsSemialgebraic (encodeSet (α × β) (rawGraph A f)))
    (hg : IsSemialgebraic (encodeSet (β × γ) (rawGraph B g))) (hmap : MapsTo f A B) :
    IsSemialgebraic (encodeSet (α × γ) (rawGraph A (g ∘ f))) := by
  let a := RnEncoding.dim α
  let b := RnEncoding.dim β
  let c := RnEncoding.dim γ
  let σ : Fin (a + b) → Fin (a + c + b) :=
    Fin.addCases (fun i => Fin.castAdd b (Fin.castAdd c i)) (Fin.natAdd (a + c))
  let τ : Fin (b + c) → Fin (a + c + b) :=
    Fin.addCases (Fin.natAdd (a + c)) (fun k => Fin.castAdd b (Fin.natAdd a k))
  let P (p : α × γ) (y : β) : Prop := (p.1, y) ∈ rawGraph A f ∧ (y, p.2) ∈ rawGraph B g
  have hP : IsSemialgebraic (encodeSet ((α × γ) × β) {p : (α × γ) × β | P p.1 p.2}) := by
    convert (hf.preimage_comp σ).inter (hg.preimage_comp τ) using 1
    ext z
    obtain ⟨⟨⟨x, t⟩, y⟩, rfl⟩ := (RnEncoding.equiv (α := (α × γ) × β)).surjective z
    rw [encodePairCoords, append_mem_encoded_pair]
    simp only [encodePairCoords, mem_inter_iff, mem_preimage, mem_setOf_eq]
    have hσ : Fin.append (Fin.append (RnEncoding.equiv x) (RnEncoding.equiv t)) (RnEncoding.equiv y) ∘ σ =
        Fin.append (RnEncoding.equiv x) (RnEncoding.equiv y) :=
      append_comp_leftMiddle (RnEncoding.equiv x) (RnEncoding.equiv t) (RnEncoding.equiv y)
    have hτ : Fin.append (Fin.append (RnEncoding.equiv x) (RnEncoding.equiv t)) (RnEncoding.equiv y) ∘ τ =
        Fin.append (RnEncoding.equiv y) (RnEncoding.equiv t) :=
      append_comp_middleRight (RnEncoding.equiv x) (RnEncoding.equiv t) (RnEncoding.equiv y)
    rw [hσ, hτ, append_mem_encoded_pair, append_mem_encoded_pair]
  convert existsLast hProj hP using 1
  ext z
  obtain ⟨⟨x, t⟩, rfl⟩ := (RnEncoding.equiv (α := α × γ)).surjective z
  simp only [encodeSet, mem_preimage, Equiv.symm_apply_apply, mem_setOf_eq]
  change (x ∈ A ∧ t = g (f x)) ↔ ∃ y, (x ∈ A ∧ y = f x) ∧ y ∈ B ∧ t = g y
  exact ⟨fun ⟨hx, ht⟩ => ⟨f x, ⟨hx, rfl⟩, hmap hx, ht⟩,
    fun ⟨y, ⟨hx, hy⟩, _, ht⟩ => ⟨hx, hy ▸ ht⟩⟩

end IsSemialgebraic

/-- The semialgebraic model over the reals, constructed from projection closure. -/
def OMinStructure.semialgebraicOfProjection (hProj : SemialgebraicProjectionClosed) : OMinStructure where
  Definable := IsSemialgebraic
  definable_univ := IsSemialgebraic.univ
  definable_compl := IsSemialgebraic.compl
  definable_union := IsSemialgebraic.union
  definable_prod := IsSemialgebraic.rawProd
  definable_projection := fun hA => hProj hA
  definable_reindex := fun {_ _} e {_} hA => IsSemialgebraic.reindex hA e
  definable_singleton := IsSemialgebraic.singleton
  definable_coordinateHalfspace := IsSemialgebraic.coordinate_lt
  definable_lt := IsSemialgebraic.encoded_lt
  definable_openBall := IsSemialgebraic.ball
  definable_metricTube := IsSemialgebraic.metricTube
  definable_Ioi := IsSemialgebraic.scalar_Ioi
  definable_Ioo := IsSemialgebraic.scalar_Ioo
  definable_Icc := IsSemialgebraic.scalar_Icc
  definable_Ico := IsSemialgebraic.scalar_Ico
  definable_subset_real_finite_or_contains_Ioo := fun hA => hA.finite_or_contains_interval
  definable_const := IsSemialgebraic.constant_graph
  definable_restrict := IsSemialgebraic.restrict_graph
  definable_comp := IsSemialgebraic.comp_graph hProj
  definable_image := IsSemialgebraic.image_graph hProj
  definable_piecewise := fun hAB _ _ hf hg => IsSemialgebraic.piecewise_graph hAB hf hg
  definable_realAffine := IsSemialgebraic.realAffine_graph
  definable_add := IsSemialgebraic.add_graph
  definable_mul := IsSemialgebraic.mul_graph

@[simp] theorem OMinStructure.semialgebraicOfProjection_definable (hProj : SemialgebraicProjectionClosed)
    {n : ℕ} {A : Set (Rn n)} :
    (OMinStructure.semialgebraicOfProjection hProj).Definable A ↔ IsSemialgebraic A := Iff.rfl

/-- The semialgebraic sets are closed under projection, by Tarski–Seidenberg. -/
theorem semialgebraicProjectionClosed : SemialgebraicProjectionClosed := by
  intro m n A hA
  exact hA.prefixProjection

/-- The o-minimal structure of real semialgebraic sets. -/
def OMinStructure.semialgebraic : OMinStructure :=
  OMinStructure.semialgebraicOfProjection semialgebraicProjectionClosed

@[simp] theorem OMinStructure.semialgebraic_definable {n : ℕ} {A : Set (Rn n)} :
    OMinStructure.semialgebraic.Definable A ↔ IsSemialgebraic A := Iff.rfl

end LeanOMIN
