import LeanOMIN.Chapter6.DefinableSmoothManifold

open Set Function

namespace LeanOMIN

theorem encodeSet_prod_eq_append_image {m n : ℕ} (A : Set (Rn m × Rn n)) :
    encodeSet (Rn m × Rn n) A = Fin.appendHomeomorph (X := ℝ) m n '' A := by
  have h : (Fin.appendHomeomorph (X := ℝ) m n : Rn m × Rn n → Rn (m + n)) =
      RnEncoding.equiv (α := Rn m × Rn n) := by
    funext p
    exact (splitAtEquiv_symm_apply p.1 p.2).symm
  rw [h, Equiv.image_eq_preimage_symm]
  rfl

private theorem contDiff_append {m n r : ℕ} :
    ContDiff ℝ r (fun p : Rn m × Rn n => Fin.append p.1 p.2) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa only [Fin.append_left] using
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).contDiff.comp contDiff_fst)
  · intro j
    simpa only [Fin.append_right] using
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).contDiff.comp contDiff_snd)

private theorem contDiff_splitAtEquiv {m n r : ℕ} :
    ContDiff ℝ r (splitAtEquiv m n : Rn (m + n) → Rn m × Rn n) :=
  (contDiff_pi.mpr fun i : Fin m =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + n) => ℝ) (Fin.castAdd n i)).contDiff).prodMk
    (contDiff_pi.mpr fun i : Fin n =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + n) => ℝ) (Fin.natAdd m i)).contDiff)

private def sumCoordinates {d e m n : ℕ} (p : Fin d ↪ Fin m) (q : Fin e ↪ Fin n) :
    Fin (d + e) ↪ Fin (m + n) :=
  finSumFinEquiv.symm.toEmbedding.trans ((p.sumMap q).trans finSumFinEquiv.toEmbedding)

private theorem append_comp_sumCoordinates {d e m n : ℕ}
    (p : Fin d ↪ Fin m) (q : Fin e ↪ Fin n) (x : Rn m) (y : Rn n) :
    Fin.append x y ∘ sumCoordinates p q = Fin.append (x ∘ p) (y ∘ q) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    change (Fin.append x y) (finSumFinEquiv (p.sumMap q (finSumFinEquiv.symm (Fin.castAdd e j)))) = _
    simp
  · intro j
    change (Fin.append x y) (finSumFinEquiv (p.sumMap q (finSumFinEquiv.symm (Fin.natAdd d j)))) = _
    simp

namespace SmoothCellChart

/-- Encode a smooth parametrization of a product with coordinate-projection inverse. -/
noncomputable def ofEncodedPair {S : OMinStructure} {r d e m n : ℕ}
    {U : Set (Rn d × Rn e)} {B : Set (Rn m × Rn n)}
    (p : Fin d ↪ Fin m) (q : Fin e ↪ Fin n)
    {F : Rn d × Rn e → Rn m × Rn n}
    (hU : DefinableSetOf S.Definable U) (hOpen : IsOpen U)
    (hDef : S.DefinableMap U F) (hDiff : ContDiffOn ℝ r F U) (hBij : BijOn F U B)
    (hLeft : LeftInvOn (fun a : Rn m × Rn n => (a.1 ∘ p, a.2 ∘ q)) F U) :
    SmoothCellChart S r (d + e) (encodeSet (Rn m × Rn n) B) := by
  let D := encodeSet (Rn d × Rn e) U
  let dec := splitAtEquiv d e
  let enc : Rn m × Rn n → Rn (m + n) := fun a => Fin.append a.1 a.2
  let param := enc ∘ F ∘ dec
  have hD : S.Definable D := hU
  have hDOpen : IsOpen D := by
    change IsOpen (encodeSet (Rn d × Rn e) U)
    rw [encodeSet_prod_eq_append_image]
    exact (Fin.appendHomeomorph (X := ℝ) d e).isOpenMap U hOpen
  have hDecMap : MapsTo dec D U := fun _ hz => hz
  have hDecDef : S.DefinableMap D dec :=
    S.definableMap_prodMk (S.definableMap_coordinateEmbedding (Fin.castAddEmb e) hD)
      (S.definableMap_coordinateEmbedding (Fin.natAddEmb d) hD)
  have hEncDef : S.DefinableMap (univ : Set (Rn m × Rn n)) enc := definableMap_append
    (S.definableMap_coordinateEmbedding (Fin.castAddEmb n) S.definable_univ)
    (S.definableMap_coordinateEmbedding (Fin.natAddEmb m) S.definable_univ)
  have hPar := S.definable_comp hDecDef hDef hDecMap
  have hDecBij : BijOn dec D U := by
    refine ⟨hDecMap, dec.injective.injOn, ?_⟩
    intro a ha
    exact ⟨dec.symm a, by change dec (dec.symm a) ∈ U; rwa [dec.apply_symm_apply], dec.apply_symm_apply a⟩
  have hEncBij : BijOn enc B (encodeSet (Rn m × Rn n) B) := by
    have he : enc = ((splitAtEquiv m n).symm : Rn m × Rn n → Rn (m + n)) := by
      funext a
      exact (splitAtEquiv_symm_apply a.1 a.2).symm
    have hImage : (splitAtEquiv m n).symm '' B = splitAtEquiv m n ⁻¹' B := by
      simpa only [Equiv.symm_symm] using Equiv.image_eq_preimage_symm (splitAtEquiv m n).symm B
    change BijOn enc B (splitAtEquiv m n ⁻¹' B)
    rw [he, ← hImage]
    exact (splitAtEquiv m n).symm.injective.injOn.bijOn_image
  refine
    { coordinates := sumCoordinates p q
      domain := D
      definable_domain := hD
      isOpen_domain := hDOpen
      param := param
      definable_param := S.definable_comp hPar hEncDef (mapsTo_univ _ _)
      contDiffOn_param := contDiff_append.comp_contDiffOn (hDiff.comp contDiff_splitAtEquiv.contDiffOn hDecMap)
      bijOn_param := hEncBij.comp (hBij.comp hDecBij)
      leftInvOn_coord := ?_ }
  intro z hz
  change Fin.append (F (dec z)).1 (F (dec z)).2 ∘ sumCoordinates p q = z
  rw [append_comp_sumCoordinates]
  have he : ((F (dec z)).1 ∘ p, (F (dec z)).2 ∘ q) = dec z := hLeft (hDecMap hz)
  rw [← splitAtEquiv_symm_apply, he, dec.symm_apply_apply]

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

/-- In the tangent bundle, the base and tangent vector use the same free coordinates. -/
noncomputable def tangentBundleChart (T : SmoothCellChart S k d A) {r : ℕ} (hr : r + 1 ≤ k) :
    SmoothCellChart S r (d + d) (encodeSet (Rn n × Rn n) T.tangentBundle) :=
  ofEncodedPair (S := S) (U := T.domain ×ˢ (univ : Set (Rn d))) T.coordinates T.coordinates
    (S.definable_prod T.definable_domain S.definable_univ)
    (T.isOpen_domain.prod isOpen_univ) (T.definableMap_tangentParam (by omega))
    (T.contDiffOn_tangentParam hr) (T.bijOn_tangentParam (by omega)) (T.leftInvOn_tangentCoord (by omega))

theorem manifoldTangentBundle_inter_eq {U : Set (Rn n)}
    (T : SmoothCellChart S k d (A ∩ U)) (hk : 0 < k) (hU : IsOpen U) :
    manifoldTangentBundle A ∩ (U ×ˢ (univ : Set (Rn n))) = T.tangentBundle := by
  ext p
  constructor
  · rintro ⟨hA, hU', _⟩
    have hp : p.1 ∈ A ∩ U := ⟨hA.1, hU'⟩
    exact ⟨hp, (T.mem_manifoldTangentBundle_iff hk hU hp).1 hA⟩
  · rintro ⟨hp, hv⟩
    exact ⟨(T.mem_manifoldTangentBundle_iff hk hU hp).2 hv, hp.2, mem_univ _⟩

end SmoothCellChart

/-- Coste 6.9. The tangent bundle of a definable smooth manifold is itself
a definable smooth manifold of twice the intrinsic dimension. -/
theorem IsDefinableSmoothManifold.isDefinableSmoothManifold_tangentBundle
    {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}
    (hM : IsDefinableSmoothManifold S k d A) {r : ℕ} (hr : r + 1 ≤ k) :
    IsDefinableSmoothManifold S r (d + d) (encodeSet (Rn n × Rn n) (manifoldTangentBundle A)) := by
  refine ⟨S.definable_manifoldTangentBundle hM.definable_carrier, ?_⟩
  intro y hy
  let dec := splitAtEquiv n n
  have hp : dec y ∈ manifoldTangentBundle A := hy
  obtain ⟨U, hU, hOpen, ⟨T⟩⟩ := hM.local_chart (dec y).1 hp.1
  let V := encodeSet (Rn n × Rn n) (U ×ˢ (univ : Set (Rn n)))
  have hV : y ∈ V := ⟨hU, mem_univ _⟩
  have hVOpen : IsOpen V := by
    change IsOpen (encodeSet (Rn n × Rn n) (U ×ˢ (univ : Set (Rn n))))
    rw [encodeSet_prod_eq_append_image]
    exact (Fin.appendHomeomorph (X := ℝ) n n).isOpenMap _ (hOpen.prod isOpen_univ)
  refine ⟨V, hV, hVOpen, ?_⟩
  have he : encodeSet (Rn n × Rn n) (manifoldTangentBundle A) ∩ V =
      encodeSet (Rn n × Rn n) T.tangentBundle := by
    change dec ⁻¹' manifoldTangentBundle A ∩ dec ⁻¹' (U ×ˢ (univ : Set (Rn n))) =
      dec ⁻¹' T.tangentBundle
    rw [← preimage_inter, T.manifoldTangentBundle_inter_eq (by omega) hOpen]
  rw [he]
  exact ⟨T.tangentBundleChart hr⟩

end LeanOMIN
