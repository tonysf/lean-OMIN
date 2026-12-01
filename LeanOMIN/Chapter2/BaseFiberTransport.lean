import LeanOMIN.Chapter2.GraphCell
import LeanOMIN.Ominimal.MapOperations

open Set

namespace LeanOMIN

/-- Pull back a real-fiber family along a map on the base, leaving its height coordinate fixed. -/
def baseFiberPreimage {m n : ℕ} (D : Set (Rn n)) (φ : Rn n → Rn m)
    (A : Set (Rn (m + 1))) : Set (Rn (n + 1)) :=
  {z | let p := splitAtEquiv n 1 z
       p.1 ∈ D ∧ Fin.append (φ p.1) p.2 ∈ A}

@[simp] theorem fin_append_mem_baseFiberPreimage {m n : ℕ} {D : Set (Rn n)}
    {φ : Rn n → Rn m} {A : Set (Rn (m + 1))} {x : Rn n} {u : Rn 1} :
    Fin.append x u ∈ baseFiberPreimage D φ A ↔ x ∈ D ∧ Fin.append (φ x) u ∈ A := by
  simp [baseFiberPreimage]

@[simp] theorem prefixProjection_baseFiberPreimage {m n : ℕ} (D : Set (Rn n))
    (φ : Rn n → Rn m) (A : Set (Rn (m + 1))) :
    prefixProjection n 1 (baseFiberPreimage D φ A) = D ∩ φ ⁻¹' prefixProjection m 1 A := by
  ext x
  simp only [mem_prefixProjection, fin_append_mem_baseFiberPreimage, mem_inter_iff,
    mem_preimage]
  exact exists_and_left

/-- The definable pullback of a real-fiber family along a definable map of bases. -/
theorem OMinStructure.definableBaseFiberPreimage {S : OMinStructure} {m n : ℕ}
    {D : Set (Rn n)} {φ : Rn n → Rn m} {A : Set (Rn (m + 1))}
    (hφ : S.DefinableMap D φ) (hA : S.Definable A) :
    S.Definable (baseFiberPreimage D φ A) := by
  have hD : S.Definable D := by
    have h := S.definable_preimageOn hφ (B := (univ : Set (Rn m))) S.definable_univ
    change S.Definable {x | x ∈ D ∧ φ x ∈ univ} at h
    simpa only [mem_univ, and_true] using h
  let B := rawProdSet n 1 D univ
  have hB : S.Definable B := S.definable_prod hD S.definable_univ
  have hfst : S.DefinableMap B (fun z => (splitAtEquiv n 1 z).1) :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb 1) hB
  have hsnd : S.DefinableMap B (fun z => (splitAtEquiv n 1 z).2) :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb n) hB
  have hbase := S.definable_comp hfst hφ (fun z hz => (mem_rawProdSet.mp hz).1)
  have hrel : DefinableSetOf S.Definable {p : Rn m × Rn 1 | Fin.append p.1 p.2 ∈ A} := by
    change S.Definable (encodeSet (Rn m × Rn 1) _)
    convert hA using 1
    ext z
    change Fin.append (splitAtEquiv m 1 z).1 (splitAtEquiv m 1 z).2 ∈ A ↔ z ∈ A
    rw [← splitAtEquiv_symm_apply, Equiv.symm_apply_apply]
  have hp := S.definable_preimageOn (S.definableMap_prodMk hbase hsnd) hrel
  change S.Definable {z | z ∈ B ∧ Fin.append (φ ((splitAtEquiv n 1 z).1))
    (splitAtEquiv n 1 z).2 ∈ A} at hp
  simpa only [baseFiberPreimage, B, mem_rawProdSet, mem_univ, and_true] using hp

/-- The fiber over a point in the new base is identified with the old fiber over its image. -/
def baseFiberPreimageEquiv {m n : ℕ} {D : Set (Rn n)} {φ : Rn n → Rn m}
    {A : Set (Rn (m + 1))} {x : Rn n} (hx : x ∈ D) :
    {t : ℝ // Fin.append x (scalarToRn1 t) ∈ baseFiberPreimage D φ A} ≃
      {t : ℝ // Fin.append (φ x) (scalarToRn1 t) ∈ A} :=
  Equiv.subtypeEquivRight fun _ => fin_append_mem_baseFiberPreimage.trans (and_iff_right hx)

theorem baseFiberPreimage_card {m n : ℕ} {D : Set (Rn n)} {φ : Rn n → Rn m}
    {A : Set (Rn (m + 1))} {x : Rn n} (hx : x ∈ D) :
    Nat.card {t : ℝ // Fin.append x (scalarToRn1 t) ∈ baseFiberPreimage D φ A} =
      Nat.card {t : ℝ // Fin.append (φ x) (scalarToRn1 t) ∈ A} :=
  Nat.card_congr (baseFiberPreimageEquiv hx)

theorem baseFiberPreimage_finite_iff {m n : ℕ} {D : Set (Rn n)} {φ : Rn n → Rn m}
    {A : Set (Rn (m + 1))} {x : Rn n} (hx : x ∈ D) :
    Finite {t : ℝ // Fin.append x (scalarToRn1 t) ∈ baseFiberPreimage D φ A} ↔
      Finite {t : ℝ // Fin.append (φ x) (scalarToRn1 t) ∈ A} :=
  (baseFiberPreimageEquiv hx).finite_iff

private theorem baseFiberPreimage_isEmpty_of_not_mem {m n : ℕ} {D : Set (Rn n)}
    {φ : Rn n → Rn m} {A : Set (Rn (m + 1))} {x : Rn n} (hx : x ∉ D) :
    IsEmpty {t : ℝ // Fin.append x (scalarToRn1 t) ∈ baseFiberPreimage D φ A} :=
  ⟨fun t => hx (fin_append_mem_baseFiberPreimage.mp t.property).1⟩

/-- Every pullback fiber is finite if the old fibers over the image of the new base are finite. -/
theorem finite_baseFiberPreimage {m n : ℕ} {D : Set (Rn n)} {φ : Rn n → Rn m}
    {A : Set (Rn (m + 1))}
    (hA : ∀ x ∈ D, Finite {t : ℝ // Fin.append (φ x) (scalarToRn1 t) ∈ A}) (x : Rn n) :
    Finite {t : ℝ // Fin.append x (scalarToRn1 t) ∈ baseFiberPreimage D φ A} := by
  by_cases hx : x ∈ D
  · exact (baseFiberPreimage_finite_iff hx).2 (hA x hx)
  · letI := baseFiberPreimage_isEmpty_of_not_mem (φ := φ) (A := A) hx
    infer_instance

/-- A surjective chart preserves uniform fiber bounds over the portion of the base it covers. -/
theorem baseFiberPreimage_card_le_iff {m n : ℕ} {D : Set (Rn n)} {C : Set (Rn m)}
    {φ : Rn n → Rn m} {A : Set (Rn (m + 1))}
    (hmap : MapsTo φ D C) (hsurj : SurjOn φ D C) (k : ℕ) :
    (∀ x : Rn n, Nat.card {t : ℝ // Fin.append x (scalarToRn1 t) ∈ baseFiberPreimage D φ A} ≤ k) ↔
      ∀ y ∈ C, Nat.card {t : ℝ // Fin.append y (scalarToRn1 t) ∈ A} ≤ k := by
  constructor
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := hsurj hy
    simpa only [baseFiberPreimage_card hx] using h x
  · intro h x
    by_cases hx : x ∈ D
    · rw [baseFiberPreimage_card hx]
      exact h (φ x) (hmap hx)
    · letI := baseFiberPreimage_isEmpty_of_not_mem (φ := φ) (A := A) hx
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le k

end LeanOMIN
