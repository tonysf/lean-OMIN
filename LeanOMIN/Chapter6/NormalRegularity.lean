import LeanOMIN.Chapter6.NormalAddition

open Set Function

namespace LeanOMIN

noncomputable section

private theorem definableMap_fixedLinear {S : OMinStructure} {m n : ℕ} {U : Set (Rn m)}
    (hU : S.Definable U) (L : Rn m →L[ℝ] Rn n) : S.DefinableMap U L :=
  OMinStructure.definableMap_continuousLinearMap_comp (S := S) (U := U) hU
    (S.definableMap_coordinateEmbedding (Embedding.refl (Fin m)) hU) L

private theorem definableMap_linearPair (S : OMinStructure) {d e n : ℕ}
    (L : (Rn d × Rn e) →L[ℝ] Rn n) : S.DefinableMap (univ : Set (Rn d × Rn e)) L := by
  let U := (univ : Set (Rn d × Rn e))
  have hU : DefinableSetOf S.Definable U := S.definable_univ
  have hf : S.DefinableMap U Prod.fst := S.definableMap_coordinateEmbedding (Fin.castAddEmb e) hU
  have hg : S.DefinableMap U Prod.snd := S.definableMap_coordinateEmbedding (Fin.natAddEmb d) hU
  have hL := OMinStructure.definableMap_continuousLinearMap_comp hU hf
    (L.comp (ContinuousLinearMap.inl ℝ (Rn d) (Rn e)))
  have hR := OMinStructure.definableMap_continuousLinearMap_comp hU hg
    (L.comp (ContinuousLinearMap.inr ℝ (Rn d) (Rn e)))
  have hSum : S.DefinableMap U (fun p => L (p.1, 0) + L (0, p.2)) := by
    apply OMinStructure.definableMap_of_coordinateRn hU
    intro i
    exact OMinStructure.definableMap_add (S.definableMap_coordinate hL i) (S.definableMap_coordinate hR i)
  have he : (fun p : Rn d × Rn e => L (p.1, 0) + L (0, p.2)) = (L : Rn d × Rn e → Rn n) := by
    funext p
    rw [← map_add, show (p.1, 0) + (0, p.2) = p by ext <;> simp]
  rw [← he]
  exact hSum

namespace SmoothCellChart

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

/-- Euclidean coordinates on the product of the model and its complementary
normal subspace. -/
def normalModelEquiv (T : SmoothCellChart S k d A) : Rn n ≃L[ℝ] Rn d × T.normalModel :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, T.finrank_free_add_normal])

private def normalFlatAmbient (T : SmoothCellChart S k d A) : Rn n →L[ℝ] (Rn d × Rn n) :=
  ((ContinuousLinearMap.fst ℝ (Rn d) T.normalModel).prod
    (T.normalModel.subtypeL.comp (ContinuousLinearMap.snd ℝ (Rn d) T.normalModel))).comp
      T.normalModelEquiv.toContinuousLinearMap

def normalFlatDomain (T : SmoothCellChart S k d A) : Set (Rn n) :=
  {p | (T.normalModelEquiv p).1 ∈ T.domain}

def normalFlatParam (T : SmoothCellChart S k d A) : Rn n → Rn n × Rn n :=
  T.normalParam ∘ T.normalFlatAmbient

def normalFlatCoord (T : SmoothCellChart S k d A) : (Rn n × Rn n) →L[ℝ] Rn n :=
  T.normalModelEquiv.symm.toContinuousLinearMap.comp T.normalCoordModel

/-- Normal addition as a map between ordinary Euclidean coordinate spaces. -/
def normalFlatAdd (T : SmoothCellChart S k d A) (p : Rn n) : Rn n :=
  (T.normalFlatParam p).1 + (T.normalFlatParam p).2

theorem normalFlatAdd_eq (T : SmoothCellChart S k d A) :
    T.normalFlatAdd = T.normalAddition ∘ T.normalModelEquiv := rfl

theorem isOpen_normalFlatDomain (T : SmoothCellChart S k d A) : IsOpen T.normalFlatDomain :=
  T.isOpen_domain.preimage (continuous_fst.comp T.normalModelEquiv.continuous)

theorem definable_normalFlatDomain (T : SmoothCellChart S k d A) : S.Definable T.normalFlatDomain := by
  have hBase := definableMap_fixedLinear S.definable_univ
    ((ContinuousLinearMap.fst ℝ (Rn d) T.normalModel).comp T.normalModelEquiv.toContinuousLinearMap)
  simpa only [normalFlatDomain, mem_univ, true_and] using S.definable_preimageOn hBase T.definable_domain

private theorem normalFlatAmbient_mapsTo (T : SmoothCellChart S k d A) :
    MapsTo T.normalFlatAmbient T.normalFlatDomain T.normalDomain :=
  fun z hz => ⟨hz, (T.normalModelEquiv z).2.property⟩

theorem normalFlatParam_mapsTo (T : SmoothCellChart S k d A) (hk : 0 < k) :
    MapsTo T.normalFlatParam T.normalFlatDomain T.normalBundle :=
  (T.normalParam_mapsTo hk).comp T.normalFlatAmbient_mapsTo

theorem normalFlatCoord_mapsTo (T : SmoothCellChart S k d A) :
    MapsTo T.normalFlatCoord T.normalBundle T.normalFlatDomain := by
  intro p hp
  change (T.normalModelEquiv (T.normalModelEquiv.symm (T.normalCoordModel p))).1 ∈ T.domain
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact T.coord_mapsTo hp.1

theorem leftInvOn_normalFlatCoord (T : SmoothCellChart S k d A) :
    LeftInvOn T.normalFlatCoord T.normalFlatParam T.normalFlatDomain := by
  intro z hz
  apply T.normalModelEquiv.injective
  change T.normalModelEquiv (T.normalModelEquiv.symm (T.normalCoordModel (T.normalFlatParam z))) =
    T.normalModelEquiv z
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have h := T.leftInvOn_normalCoord (T.normalFlatAmbient_mapsTo hz)
  exact Prod.ext (congrArg (fun p : Rn d × Rn n => p.1) h)
    (Subtype.ext (congrArg (fun p : Rn d × Rn n => p.2) h))

theorem rightInvOn_normalFlatCoord (T : SmoothCellChart S k d A) (hk : 0 < k) :
    RightInvOn T.normalFlatCoord T.normalFlatParam T.normalBundle := by
  intro p hp
  change T.normalParam
    ((T.normalModelEquiv (T.normalModelEquiv.symm (T.normalCoordModel p))).1,
      (T.normalModelEquiv (T.normalModelEquiv.symm (T.normalCoordModel p))).2.val) = p
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact T.rightInvOn_normalCoord hk hp

theorem definableMap_normalFlatCoord (T : SmoothCellChart S k d A) :
    S.DefinableMap (univ : Set (Rn n × Rn n)) T.normalFlatCoord :=
  definableMap_linearPair S T.normalFlatCoord

theorem definableMap_normalFlatParam (T : SmoothCellChart S k d A) (hk : 0 < k) :
    S.DefinableMap T.normalFlatDomain T.normalFlatParam := by
  have hFirst := definableMap_fixedLinear T.definable_normalFlatDomain
    ((ContinuousLinearMap.fst ℝ (Rn d) (Rn n)).comp T.normalFlatAmbient)
  have hSecond := definableMap_fixedLinear T.definable_normalFlatDomain
    ((ContinuousLinearMap.snd ℝ (Rn d) (Rn n)).comp T.normalFlatAmbient)
  exact S.definable_comp (S.definableMap_prodMk hFirst hSecond)
    (T.definableMap_normalParam hk) T.normalFlatAmbient_mapsTo

theorem definableMap_normalFlatAdd (T : SmoothCellChart S k d A) (hk : 0 < k) :
    S.DefinableMap T.normalFlatDomain T.normalFlatAdd :=
  S.definable_comp (T.definableMap_normalFlatParam hk)
    (definableMap_linearPair S (ContinuousLinearMap.fst ℝ (Rn n) (Rn n) +
      ContinuousLinearMap.snd ℝ (Rn n) (Rn n))) (mapsTo_univ _ _)

theorem contDiffOn_normalFlatParam (T : SmoothCellChart S k d A) {r : ℕ} (hr : r + 1 ≤ k) :
    ContDiffOn ℝ r T.normalFlatParam T.normalFlatDomain :=
  (T.contDiffOn_normalParam hr).comp T.normalFlatAmbient.contDiff.contDiffOn
    (fun _ hz => ⟨hz, mem_univ _⟩)

theorem contDiffOn_normalFlatAdd (T : SmoothCellChart S k d A) {r : ℕ} (hr : r + 1 ≤ k) :
    ContDiffOn ℝ r T.normalFlatAdd T.normalFlatDomain :=
  (T.contDiffOn_normalFlatParam hr).fst.add (T.contDiffOn_normalFlatParam hr).snd

/-- Normal model points at which the differential of addition is invertible. -/
def normalFlatRegular (T : SmoothCellChart S k d A) : Set (Rn n) :=
  {p ∈ T.normalFlatDomain | Injective (fderiv ℝ T.normalFlatAdd p)}

private theorem isOpen_injective_linearMap (n : ℕ) :
    IsOpen {L : Rn n →L[ℝ] Rn n | Injective L} := by
  have he : {L : Rn n →L[ℝ] Rn n | Injective L} =
      range ((↑) : (Rn n ≃L[ℝ] Rn n) → Rn n →L[ℝ] Rn n) := by
    ext L
    constructor
    · intro hi
      have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) rfl).mp hi
      exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv, rfl⟩
    · rintro ⟨e, rfl⟩
      exact e.injective
  rw [he]
  exact ContinuousLinearEquiv.isOpen

theorem isOpen_normalFlatRegular (T : SmoothCellChart S k d A) (hk : 1 < k) :
    IsOpen T.normalFlatRegular := by
  change IsOpen (T.normalFlatDomain ∩
    (fun p => fderiv ℝ T.normalFlatAdd p) ⁻¹' {L : Rn n →L[ℝ] Rn n | Injective L})
  have hc := (T.contDiffOn_normalFlatAdd (r := 1) hk).continuousOn_fderiv_of_isOpen
    T.isOpen_normalFlatDomain (by decide)
  exact hc.isOpen_inter_preimage T.isOpen_normalFlatDomain (isOpen_injective_linearMap n)

theorem definable_normalFlatRegular (T : SmoothCellChart S k d A) (hk : 1 < k) :
    S.Definable T.normalFlatRegular := by
  let U := T.normalFlatDomain
  let D := U ×ˢ (univ : Set (Rn n))
  let f := T.normalFlatAdd
  have hU := T.definable_normalFlatDomain
  have hD : DefinableSetOf S.Definable D := S.definable_prod hU S.definable_univ
  have hf := T.definableMap_normalFlatAdd (by omega : 0 < k)
  have hc := T.contDiffOn_normalFlatAdd (r := 1) hk
  have hEval := S.definableMap_fderiv_apply_of_isOpen hU T.isOpen_normalFlatDomain hf
    (fun z hz => (hc.contDiffAt (T.isOpen_normalFlatDomain.mem_nhds hz)).differentiableAt_one)
  have hW : S.DefinableMap D Prod.snd := S.definableMap_coordinateEmbedding (Fin.natAddEmb n) hD
  have hZero := S.definable_singleton (0 : Rn n)
  let Bad (z w : Rn n) := z ∈ U ∧ fderiv ℝ f z w = 0 ∧ w ≠ 0
  have hBad : DefinableSetOf S.Definable {p : Rn n × Rn n | Bad p.1 p.2} := by
    change S.Definable (encodeSet (Rn n × Rn n) _)
    convert S.definable_inter (S.definable_preimageOn hEval hZero)
      (S.definable_compl (S.definable_preimageOn hW hZero)) using 1
    ext p
    simp only [encodeSet, Bad, D, mem_preimage, mem_setOf_eq, mem_inter_iff, mem_compl_iff,
      mem_prod, mem_univ, and_true]
    tauto
  have he : T.normalFlatRegular = U ∩ {z | ∃ w, Bad z w}ᶜ := by
    ext z
    change (z ∈ U ∧ Injective (fderiv ℝ f z)) ↔ z ∈ U ∧ ¬ ∃ w, Bad z w
    refine and_congr_right fun hz => ?_
    constructor
    · intro hi
      rintro ⟨w, _, hFw, hn⟩
      exact hn (hi (hFw.trans (map_zero (fderiv ℝ f z)).symm))
    · intro h
      apply (injective_iff_map_eq_zero (fderiv ℝ f z)).mpr
      intro w hw
      by_contra hn
      exact h ⟨w, hz, hw, hn⟩
  rw [he]
  exact S.definable_inter hU (S.definable_compl (S.definable_existsLast (P := Bad) hBad))

theorem normalFlatCoord_zero_mem_regular (T : SmoothCellChart S k d A) (hk : 1 < k)
    {x : Rn n} (hx : x ∈ A) : T.normalFlatCoord (x, 0) ∈ T.normalFlatRegular := by
  have hNormal : (x, 0) ∈ T.normalBundle := ⟨hx, fun w _ => by simp⟩
  refine ⟨T.normalFlatCoord_mapsTo hNormal, ?_⟩
  let z := T.normalFlatCoord (x, 0)
  have he : T.normalModelEquiv z = (T.coord x, 0) := by
    change T.normalModelEquiv (T.normalModelEquiv.symm (T.normalCoordModel (x, 0))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, T.normalCoordModel_zero]
  have hD : HasFDerivAt T.normalAddition (T.normalSumLinearMap (T.coord x)) (T.normalModelEquiv z) := by
    rw [he]
    exact T.hasFDerivAt_normalAddition_zero hk (T.coord_mapsTo hx)
  have hF := hD.comp z T.normalModelEquiv.toContinuousLinearMap.hasFDerivAt
  change Injective (fderiv ℝ T.normalFlatAdd z)
  rw [T.normalFlatAdd_eq, hF.fderiv]
  exact (T.normalSumLinearMap_injective (by omega) (T.coord_mapsTo hx)).comp T.normalModelEquiv.injective

/-- Each regular point of the flat normal model has a local `C^r` inverse. -/
theorem exists_localNormalFlatAddHomeomorph (T : SmoothCellChart S k d A) {r : ℕ}
    (hrPos : 0 < r) (hr : r + 1 ≤ k) {p : Rn n} (hp : p ∈ T.normalFlatRegular) :
    ∃ e : OpenPartialHomeomorph (Rn n) (Rn n), (e : Rn n → Rn n) = T.normalFlatAdd ∧
      p ∈ e.source ∧ T.normalFlatAdd p ∈ e.target ∧ ContDiffAt ℝ r e.symm (T.normalFlatAdd p) := by
  let L := fderiv ℝ T.normalFlatAdd p
  have hi : Injective L.toLinearMap := hp.2
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) rfl).mp hi
  let E := (LinearEquiv.ofBijective L.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv
  have hr' : (r : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hrPos)
  have hSmooth : ContDiffAt ℝ r T.normalFlatAdd p :=
    (T.contDiffOn_normalFlatAdd hr).contDiffAt (T.isOpen_normalFlatDomain.mem_nhds hp.1)
  have hF : HasFDerivAt T.normalFlatAdd (E : Rn n →L[ℝ] Rn n) p :=
    (hSmooth.differentiableAt hr').hasFDerivAt
  exact ⟨hSmooth.toOpenPartialHomeomorph T.normalFlatAdd hF hr', rfl,
    hSmooth.mem_toOpenPartialHomeomorph_source hF hr',
    hSmooth.image_mem_toOpenPartialHomeomorph_target hF hr', hSmooth.to_localInverse hF hr'⟩

end SmoothCellChart

end

end LeanOMIN
