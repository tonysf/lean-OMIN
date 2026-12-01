import LeanOMIN.Chapter4.ReparameterizedTriangulation
import LeanOMIN.Chapter5.FunctionFamilyTriviality
import LeanOMIN.Chapter5.ProjectedFamilyMap
import LeanOMIN.Chapter5.ProjectedFamilyPolyhedra

/-!
# Polyhedral models for trivializations preserving a scalar coordinate

A real reparameterized triangulation of the compact model converts its first
coordinate into the first coordinate of the complex. Composing with the
fixed inverse reparameterization gives the range chart for the new model.
-/

open Set Function Geometry

namespace LeanOMIN

theorem firstBlock_eq_scalarToRn1 {n : ℕ} (u : Rn (1 + n)) :
    (splitAtEquiv 1 n u).1 = scalarToRn1 (u 0) := by
  ext i
  rw [Fin.eq_zero i]
  rfl

private def lineOrderIsoHomeomorph (S : OMinStructure) (τ : ℝ ≃o ℝ)
    (hτ : S.DefinableMap (univ : Set ℝ) τ)
    (hInv : S.DefinableMap (univ : Set ℝ) τ.symm) :
    DefinableHomeomorph S (univ : Set (Rn 1)) (univ : Set (Rn 1)) := by
  have hEncode : Continuous (RnEncoding.equiv (α := ℝ)) := by
    change Continuous (fun x : ℝ => fun _ : Fin 1 => x)
    exact continuous_pi fun _ => continuous_id
  have hDecode : Continuous (RnEncoding.equiv (α := ℝ)).symm := by
    change Continuous (fun x : Rn 1 => x 0)
    exact continuous_apply 0
  let e := DefinableHomeomorph.ofEncoding S ℝ hEncode hDecode
  let a : DefinableHomeomorph S (univ : Set ℝ) (univ : Set ℝ) :=
    ⟨τ, τ.symm, mapsTo_univ _ _, mapsTo_univ _ _,
      ⟨fun x _ => τ.symm_apply_apply x, fun x _ => τ.apply_symm_apply x⟩,
      hτ, hInv, τ.continuous.continuousOn, τ.symm.continuous.continuousOn⟩
  exact e.symm.trans (a.trans e)

private theorem lineOrderIsoHomeomorph_forward (S : OMinStructure) (τ : ℝ ≃o ℝ)
    (hτ : S.DefinableMap (univ : Set ℝ) τ) (hInv : S.DefinableMap (univ : Set ℝ) τ.symm)
    (r : ℝ) : (lineOrderIsoHomeomorph S τ hτ hInv).forward (scalarToRn1 r) = scalarToRn1 (τ r) :=
  rfl

namespace DefinableFunctionTrivialization

variable {S : OMinStructure} {m n : ℕ} {ι : Type*} [Finite ι]
  {X : Set (Rn m × Rn (1 + n))} {Y : ι → Set (Rn m × Rn (1 + n))}
  {hX : DefinableSetOf S.Definable X} {C : Set (Rn m)}

theorem exists_projectedTriangulatedModel
    (T : DefinableFunctionTrivialization S (S.firstCoordinateFamilyMap hX) Y C)
    (hC : S.Definable C) (hCompact : IsCompact T.domain.model)
    (hModel : EqOn T.modelFunction (fun z => (splitAtEquiv 1 n z).1) T.domain.model) :
    ∃ (K : SimplicialComplex ℝ (Rn (1 + n))) (I : ι → Finset (SimplexFace K)), K.faces.Finite ∧
      ∃ V : DefinableFunctionTrivialization S (S.firstCoordinateFamilyMap hX) Y C,
        V.domain.model = K.space ∧ (∀ i, V.domain.modelParts i = ⋃ s ∈ I i, s.interior) ∧
        EqOn V.modelFunction (fun z => (splitAtEquiv 1 n z).1) V.domain.model := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let eι := Fintype.equivFin ι
  let parts := List.ofFn (fun j => T.domain.modelParts (eι.symm j))
  have hParts : ∀ B ∈ parts, S.Definable B ∧ B ⊆ T.domain.model := by
    intro B hB
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hB
    exact ⟨T.domain.definable_modelParts (eι.symm j), T.domain.modelParts_subset (eι.symm j)⟩
  have hPartMem (i : ι) : T.domain.modelParts i ∈ parts :=
    List.mem_ofFn.mpr ⟨eι i, by simp only [Equiv.symm_apply_apply]⟩
  obtain ⟨τ, ⟨hτ, hInv⟩, R, hFirst⟩ :=
    S.hasReparameterizedTriangulation n T.domain.definable_model hCompact parts hParts
  obtain ⟨I, E, hSpace, hModelParts, hForward⟩ :=
    T.domain.exists_trivialization_of_triangulated_model hC R hPartMem
  let σ := lineOrderIsoHomeomorph S τ.symm hInv hτ
  let A : DefinableHomeomorph S (restrictFamily (FullLineFamily m) C)
      (restrictFamily (FullLineFamily m) C) :=
    (DefinableHomeomorph.refl (show DefinableSetOf S.Definable C from hC)).prod σ
  have hFirstEq (z : Rn (1 + n)) (hz : z ∈ R.complex.space) :
      T.modelFunction (R.map z) = σ.forward ((splitAtEquiv 1 n z).1) := by
    rw [hModel (R.map_bijective.mapsTo hz)]
    simp only [firstBlock_eq_scalarToRn1]
    dsimp only [σ]
    have hτz : τ (R.map z 0) = z 0 := hFirst hz
    rw [lineOrderIsoHomeomorph_forward, ← hτz, τ.symm_apply_apply]
  let V : DefinableFunctionTrivialization S (S.firstCoordinateFamilyMap hX) Y C := {
    domain := E
    modelFunction := fun z => (splitAtEquiv 1 n z).1
    definable_modelFunction := S.definableMap_coordinateEmbedding (Fin.castAddEmb n) E.definable_model
    rangeHomeomorph := A.trans T.rangeHomeomorph
    range_preserves_base := fun q hq => T.range_preserves_base _ (A.maps_forward hq)
    commutes := fun q hq => by
      have hz : q.2 ∈ R.complex.space := hSpace ▸ hq.2
      have hR : (q.1, R.map q.2) ∈ C ×ˢ T.domain.model := ⟨hq.1, R.map_bijective.mapsTo hz⟩
      change (splitAtEquiv 1 n (E.homeomorph.forward (q.1, q.2)).2).1 =
        (T.rangeHomeomorph.forward (q.1, σ.forward ((splitAtEquiv 1 n q.2).1))).2
      rw [hForward, ← hFirstEq q.2 hz]
      exact T.commutes (q.1, R.map q.2) hR }
  exact ⟨R.complex, I, R.finite_faces, V, hSpace, hModelParts, fun _ _ => rfl⟩

end DefinableFunctionTrivialization

end LeanOMIN
