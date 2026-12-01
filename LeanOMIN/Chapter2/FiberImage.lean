import LeanOMIN.Chapter2.CoordinateEval
import LeanOMIN.Chapter2.GraphCell
import LeanOMIN.Ominimal.MapOperations

open Set Function

namespace LeanOMIN

/-- Apply a map to the last coordinate of a family, keeping the base coordinates fixed. -/
def fiberImage {m : ℕ} (A : Set (Rn (m + 1))) (μ : ℝ → ℝ) : Set (Rn (m + 1)) :=
  encodeSet (Rn m × ℝ) ((fun z =>
    ((splitAtEquiv m 1 z).1, μ (rn1ToScalar (splitAtEquiv m 1 z).2))) '' A)

@[simp] theorem fin_append_mem_fiberImage {m : ℕ} {A : Set (Rn (m + 1))} {μ : ℝ → ℝ}
    {x : Rn m} {t : ℝ} :
    Fin.append x (scalarToRn1 t) ∈ fiberImage A μ ↔
      ∃ s : ℝ, Fin.append x (scalarToRn1 s) ∈ A ∧ μ s = t := by
  rw [fiberImage, mem_encodeSet_rn_prod_real, splitAtEquiv_fin_append,
    rn1ToScalar_scalarToRn1, mem_image]
  constructor
  · rintro ⟨z, hz, heq⟩
    let p := splitAtEquiv m 1 z
    have hx : p.1 = x := congrArg Prod.fst heq
    refine ⟨rn1ToScalar p.2, ?_, congrArg Prod.snd heq⟩
    rw [← hx, scalarToRn1_rn1ToScalar, ← splitAtEquiv_symm_apply]
    simpa [p] using hz
  · rintro ⟨s, hs, heq⟩
    exact ⟨Fin.append x (scalarToRn1 s), hs, by simp [heq]⟩

@[simp] theorem prefixProjection_fiberImage {m : ℕ} (A : Set (Rn (m + 1))) (μ : ℝ → ℝ) :
    prefixProjection m 1 (fiberImage A μ) = prefixProjection m 1 A := by
  ext x
  constructor
  · rintro ⟨t, ht⟩
    rw [← scalarToRn1_rn1ToScalar t] at ht
    obtain ⟨s, hs, -⟩ := fin_append_mem_fiberImage.mp ht
    exact ⟨scalarToRn1 s, hs⟩
  · rintro ⟨s, hs⟩
    rw [← scalarToRn1_rn1ToScalar s] at hs
    exact ⟨scalarToRn1 (μ (rn1ToScalar s)), fin_append_mem_fiberImage.mpr ⟨_, hs, rfl⟩⟩

theorem OMinStructure.definableFiberImage {S : OMinStructure} {m : ℕ}
    {A : Set (Rn (m + 1))} {μ : ℝ → ℝ} (hA : S.Definable A)
    (hμ : S.DefinableMap (Set.univ : Set ℝ) μ) : S.Definable (fiberImage A μ) := by
  have hbase : S.DefinableMap A (fun z => (splitAtEquiv m 1 z).1) :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb 1) hA
  have hlast : S.DefinableMap A (fun z => rn1ToScalar (splitAtEquiv m 1 z).2) :=
    S.definable_restrict (Set.subset_univ A) hA (S.definableCoordinateEval (Fin.last m))
  have hcomp := S.definable_comp hlast hμ fun _ _ => Set.mem_univ _
  exact S.definable_image (S.definableMap_prodMk hbase hcomp)

/-- Injectivity on the last coordinate identifies each old fiber with its image fiber. -/
noncomputable def fiberImageEquiv {m : ℕ} {A : Set (Rn (m + 1))} {μ : ℝ → ℝ}
    (hμ : Injective μ) (x : Rn m) :
    {s : ℝ // Fin.append x (scalarToRn1 s) ∈ A} ≃
      {t : ℝ // Fin.append x (scalarToRn1 t) ∈ fiberImage A μ} := by
  apply Equiv.ofBijective (fun s => ⟨μ s, fin_append_mem_fiberImage.mpr ⟨s, s.property, rfl⟩⟩)
  constructor
  · intro s t h
    exact Subtype.ext (hμ (congrArg Subtype.val h))
  · rintro ⟨t, ht⟩
    obtain ⟨s, hs, heq⟩ := fin_append_mem_fiberImage.mp ht
    exact ⟨⟨s, hs⟩, Subtype.ext heq⟩

theorem fiberImage_card {m : ℕ} {A : Set (Rn (m + 1))} {μ : ℝ → ℝ}
    (hμ : Injective μ) (x : Rn m) :
    Nat.card {t : ℝ // Fin.append x (scalarToRn1 t) ∈ fiberImage A μ} =
      Nat.card {s : ℝ // Fin.append x (scalarToRn1 s) ∈ A} :=
  Nat.card_congr (fiberImageEquiv hμ x).symm

theorem fiberImage_finite_iff {m : ℕ} {A : Set (Rn (m + 1))} {μ : ℝ → ℝ}
    (hμ : Injective μ) (x : Rn m) :
    Finite {t : ℝ // Fin.append x (scalarToRn1 t) ∈ fiberImage A μ} ↔
      Finite {s : ℝ // Fin.append x (scalarToRn1 s) ∈ A} :=
  (fiberImageEquiv hμ x).symm.finite_iff

end LeanOMIN
