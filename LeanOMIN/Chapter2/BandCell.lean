import LeanOMIN.Ominimal.Coordinates
import Mathlib.Data.Fin.Embedding

open Set

namespace LeanOMIN

/-- The band between two real-valued sections of the base. -/
def boundedBand {m : ℕ} (A : Set (Rn m)) (f g : Rn m → ℝ) : Set (Rn (m + 1)) :=
  encodeSet (Rn m × ℝ) {p : Rn m × ℝ | p.1 ∈ A ∧ f p.1 < p.2 ∧ p.2 < g p.1}

/-- The band above a real-valued lower section, with no upper bound. -/
def halfInfiniteBand {m : ℕ} (A : Set (Rn m)) (f : Rn m → ℝ) : Set (Rn (m + 1)) :=
  encodeSet (Rn m × ℝ) {p : Rn m × ℝ | p.1 ∈ A ∧ f p.1 < p.2}

/-- The band below a real-valued upper section, with no lower bound. -/
def belowBand {m : ℕ} (A : Set (Rn m)) (g : Rn m → ℝ) : Set (Rn (m + 1)) :=
  encodeSet (Rn m × ℝ) {p : Rn m × ℝ | p.1 ∈ A ∧ p.2 < g p.1}

/-- The band whose fibers over the base are the whole real line. -/
def fullBand {m : ℕ} (A : Set (Rn m)) : Set (Rn (m + 1)) :=
  rawProdSet m 1 A univ

private theorem fin_append_scalar_mem_encodeSet {m : ℕ} {B : Set (Rn m × ℝ)}
    {x : Rn m} {t : ℝ} :
    Fin.append x (scalarToRn1 t) ∈ encodeSet (Rn m × ℝ) B ↔ (x, t) ∈ B := by
  change ((splitAtEquiv m 1 (Fin.append x (scalarToRn1 t))).1,
    rn1ToScalar (splitAtEquiv m 1 (Fin.append x (scalarToRn1 t))).2) ∈ B ↔ (x, t) ∈ B
  simp

@[simp] theorem fin_append_mem_boundedBand {m : ℕ} {A : Set (Rn m)}
    {f g : Rn m → ℝ} {x : Rn m} {t : ℝ} :
    Fin.append x (scalarToRn1 t) ∈ boundedBand A f g ↔ x ∈ A ∧ f x < t ∧ t < g x :=
  fin_append_scalar_mem_encodeSet

@[simp] theorem fin_append_mem_halfInfiniteBand {m : ℕ} {A : Set (Rn m)}
    {f : Rn m → ℝ} {x : Rn m} {t : ℝ} :
    Fin.append x (scalarToRn1 t) ∈ halfInfiniteBand A f ↔ x ∈ A ∧ f x < t :=
  fin_append_scalar_mem_encodeSet

@[simp] theorem fin_append_mem_belowBand {m : ℕ} {A : Set (Rn m)}
    {g : Rn m → ℝ} {x : Rn m} {t : ℝ} :
    Fin.append x (scalarToRn1 t) ∈ belowBand A g ↔ x ∈ A ∧ t < g x :=
  fin_append_scalar_mem_encodeSet

@[simp] theorem fin_append_mem_fullBand {m : ℕ} {A : Set (Rn m)} {x : Rn m} {y : Rn 1} :
    Fin.append x y ∈ fullBand A ↔ x ∈ A := by
  simp [fullBand]

private theorem prefixProjection_encodeSet_real {m : ℕ} (B : Set (Rn m × ℝ)) :
    prefixProjection m 1 (encodeSet (Rn m × ℝ) B) = {x | ∃ t : ℝ, (x, t) ∈ B} := by
  ext x
  rw [mem_prefixProjection, mem_setOf_eq]
  constructor
  · rintro ⟨y, hy⟩
    rw [← scalarToRn1_rn1ToScalar y] at hy
    exact ⟨rn1ToScalar y, fin_append_scalar_mem_encodeSet.mp hy⟩
  · rintro ⟨t, ht⟩
    exact ⟨scalarToRn1 t, fin_append_scalar_mem_encodeSet.mpr ht⟩

/-- A bounded band's projection consists of the base points with nonempty fibers. -/
theorem prefixProjection_boundedBand {m : ℕ} (A : Set (Rn m)) (f g : Rn m → ℝ) :
    prefixProjection m 1 (boundedBand A f g) = {x | x ∈ A ∧ f x < g x} := by
  ext x
  simp only [boundedBand, prefixProjection_encodeSet_real, mem_setOf_eq]
  constructor
  · rintro ⟨t, hx, hft, htg⟩
    exact ⟨hx, hft.trans htg⟩
  · rintro ⟨hx, hfg⟩
    obtain ⟨t, hft, htg⟩ := exists_between hfg
    exact ⟨t, hx, hft, htg⟩

/-- If the lower section is strictly below the upper section, the projection is the base. -/
theorem prefixProjection_boundedBand_of_lt {m : ℕ} {A : Set (Rn m)} {f g : Rn m → ℝ}
    (hfg : ∀ x ∈ A, f x < g x) : prefixProjection m 1 (boundedBand A f g) = A := by
  rw [prefixProjection_boundedBand]
  exact Set.ext fun x => ⟨And.left, fun hx => ⟨hx, hfg x hx⟩⟩

@[simp] theorem prefixProjection_halfInfiniteBand {m : ℕ} (A : Set (Rn m))
    (f : Rn m → ℝ) : prefixProjection m 1 (halfInfiniteBand A f) = A := by
  ext x
  simp only [halfInfiniteBand, prefixProjection_encodeSet_real, mem_setOf_eq]
  constructor
  · rintro ⟨_, hx, _⟩
    exact hx
  · intro hx
    obtain ⟨t, ht⟩ := exists_gt (f x)
    exact ⟨t, hx, ht⟩

@[simp] theorem prefixProjection_belowBand {m : ℕ} (A : Set (Rn m)) (g : Rn m → ℝ) :
    prefixProjection m 1 (belowBand A g) = A := by
  ext x
  simp only [belowBand, prefixProjection_encodeSet_real, mem_setOf_eq]
  constructor
  · rintro ⟨_, hx, _⟩
    exact hx
  · intro hx
    obtain ⟨t, ht⟩ := exists_lt (g x)
    exact ⟨t, hx, ht⟩

@[simp] theorem prefixProjection_fullBand {m : ℕ} (A : Set (Rn m)) :
    prefixProjection m 1 (fullBand A) = A := by
  ext x
  simp

private def bandSectionCoordinates (m : ℕ) : Fin (m + 1) ↪ Fin (m + 2) :=
  (Fin.last m).castSucc.succAboveEmb

private theorem append_comp_bandSectionCoordinates {m : ℕ} (x : Rn m) (t u : ℝ) :
    Fin.append (Fin.append x (scalarToRn1 t)) (scalarToRn1 u) ∘ bandSectionCoordinates m =
      Fin.append x (scalarToRn1 u) := by
  simp only [Fin.append_right_eq_snoc, scalarToRn1]
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [bandSectionCoordinates]
  · intro j
    simp [bandSectionCoordinates, Fin.succAbove_castSucc_of_lt _ _ (Fin.castSucc_lt_last j)]

/-- Witnesses `(x,t,u)` with `u = f x` and the given relation between `u` and `t`. -/
private def bandSectionWitness {m : ℕ} (A : Set (Rn m)) (f : Rn m → ℝ)
    (rel : ℝ → ℝ → Prop) : Set (Rn (m + 2)) :=
  ((fun w : Rn (m + 2) => w ∘ bandSectionCoordinates m) ⁻¹'
      encodeSet (Rn m × ℝ) (rawGraph A f)) ∩
    {w | rel (w (Fin.last (m + 1))) (w (Fin.last m).castSucc)}

private theorem mem_bandSectionWitness {m : ℕ} {A : Set (Rn m)} {f : Rn m → ℝ}
    {rel : ℝ → ℝ → Prop} {x : Rn m} {t u : ℝ} :
    Fin.append (Fin.append x (scalarToRn1 t)) (scalarToRn1 u) ∈ bandSectionWitness A f rel ↔
      (x ∈ A ∧ u = f x) ∧ rel u t := by
  rw [bandSectionWitness, mem_inter_iff, mem_preimage, append_comp_bandSectionCoordinates,
    fin_append_scalar_mem_encodeSet]
  simp only [rawGraph, mem_setOf_eq, Fin.append_right_eq_snoc, scalarToRn1, Fin.snoc_last,
    Fin.snoc_castSucc]

private theorem definable_bandSectionRelation {S : OMinStructure} {m : ℕ}
    {A : Set (Rn m)} {f : Rn m → ℝ} {rel : ℝ → ℝ → Prop}
    (hf : S.DefinableScalarMap A f)
    (hrel : S.Definable {w : Rn (m + 2) | rel (w (Fin.last (m + 1))) (w (Fin.last m).castSucc)}) :
    S.Definable (encodeSet (Rn m × ℝ) {p : Rn m × ℝ | p.1 ∈ A ∧ rel (f p.1) p.2}) := by
  have hWitness : S.Definable (bandSectionWitness A f rel) :=
    S.definable_inter (S.definable_preimage_coordinateEmbedding (bandSectionCoordinates m) hf) hrel
  have hProjection := S.definable_projection (m := m + 1) (n := 1) hWitness
  have hEq : prefixProjection (m + 1) 1 (bandSectionWitness A f rel) =
      encodeSet (Rn m × ℝ) {p : Rn m × ℝ | p.1 ∈ A ∧ rel (f p.1) p.2} := by
    ext z
    let x := (splitAtEquiv m 1 z).1
    let t := rn1ToScalar (splitAtEquiv m 1 z).2
    have hz : Fin.append x (scalarToRn1 t) = z := by
      dsimp [x, t]
      rw [scalarToRn1_rn1ToScalar, ← splitAtEquiv_symm_apply]
      exact (splitAtEquiv m 1).symm_apply_apply z
    rw [← hz, mem_prefixProjection, fin_append_scalar_mem_encodeSet, mem_setOf_eq]
    constructor
    · rintro ⟨y, hy⟩
      rw [← scalarToRn1_rn1ToScalar y, mem_bandSectionWitness] at hy
      obtain ⟨⟨hx, hu⟩, ht⟩ := hy
      exact ⟨hx, hu ▸ ht⟩
    · rintro ⟨hx, ht⟩
      exact ⟨scalarToRn1 (f x), mem_bandSectionWitness.mpr ⟨⟨hx, rfl⟩, ht⟩⟩
  exact hEq ▸ hProjection

namespace OMinStructure

/-- The band above a definable section is definable. -/
theorem definableHalfInfiniteBand {S : OMinStructure} {m : ℕ} {A : Set (Rn m)}
    {f : Rn m → ℝ} (hf : S.DefinableScalarMap A f) : S.Definable (halfInfiniteBand A f) :=
  definable_bandSectionRelation (rel := (· < ·)) hf
    (S.definable_lt_coordinates (Fin.last (m + 1)) (Fin.last m).castSucc)

/-- The band below a definable section is definable. -/
theorem definableBelowBand {S : OMinStructure} {m : ℕ} {A : Set (Rn m)}
    {g : Rn m → ℝ} (hg : S.DefinableScalarMap A g) : S.Definable (belowBand A g) :=
  definable_bandSectionRelation (rel := fun u t => t < u) hg
    (S.definable_lt_coordinates (Fin.last m).castSucc (Fin.last (m + 1)))

/-- The band between two definable sections is definable. -/
theorem definableBoundedBand {S : OMinStructure} {m : ℕ} {A : Set (Rn m)}
    {f g : Rn m → ℝ} (hf : S.DefinableScalarMap A f) (hg : S.DefinableScalarMap A g) :
    S.Definable (boundedBand A f g) := by
  have hEq : halfInfiniteBand A f ∩ belowBand A g = boundedBand A f g := by
    ext z
    change ((_ ∈ _) ∧ (_ ∈ _)) ↔ _
    simp only [halfInfiniteBand, belowBand, boundedBand, encodeSet, mem_preimage,
      mem_setOf_eq]
    constructor
    · exact fun ⟨⟨hx, hlow⟩, ⟨_, hupp⟩⟩ => ⟨hx, hlow, hupp⟩
    · exact fun ⟨hx, hlow, hupp⟩ => ⟨⟨hx, hlow⟩, ⟨hx, hupp⟩⟩
  exact hEq ▸ S.definable_inter (S.definableHalfInfiniteBand hf) (S.definableBelowBand hg)

/-- The band with full fibers over a definable set is definable. -/
theorem definableFullBand {S : OMinStructure} {m : ℕ} {A : Set (Rn m)}
    (hA : S.Definable A) : S.Definable (fullBand A) :=
  S.definable_prod hA S.definable_univ

end OMinStructure

end LeanOMIN
