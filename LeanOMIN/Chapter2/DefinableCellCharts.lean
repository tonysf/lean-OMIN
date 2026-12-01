import LeanOMIN.Chapter2.CylindricalCells
import LeanOMIN.Chapter2.NormalizeFibers

open Set Function

namespace LeanOMIN

private theorem definableMap_encode {S : OMinStructure} {α β : Type}
    [RnEncoding α] [RnEncoding β] {A : Set α} {f : α → β}
    (hf : S.DefinableMap A f) :
    S.DefinableMap A (fun x => RnEncoding.equiv (α := β) (f x)) := by
  let e := RnEncoding.equiv (α := β)
  change S.Definable (encodeSet (α × Rn (RnEncoding.dim β)) (rawGraph A (fun x => e (f x))))
  change S.Definable (encodeSet (α × β) (rawGraph A f)) at hf
  convert hf using 1
  ext z
  let p := splitAtEquiv (RnEncoding.dim α) (RnEncoding.dim β) z
  let x := (RnEncoding.equiv (α := α)).symm p.1
  change (x ∈ A ∧ p.2 = e (f x)) ↔ x ∈ A ∧ e.symm p.2 = f x
  exact and_congr_right fun _ => e.symm_apply_eq.symm

private theorem definableMap_appendScalar {S : OMinStructure} {d m : ℕ}
    {D : Set (Rn d)} {f : Rn d → Rn m} {g : Rn d → ℝ}
    (hf : S.DefinableMap D f) (hg : S.DefinableMap D g) :
    S.DefinableMap D (fun z => Fin.append (f z) (scalarToRn1 (g z))) := by
  have he : (fun z => RnEncoding.equiv (α := Rn m × ℝ) (f z, g z)) =
      (fun z => Fin.append (f z) (scalarToRn1 (g z))) := by
    funext z
    exact splitAtEquiv_symm_apply _ _
  rw [← he]
  exact definableMap_encode (S.definableMap_prodMk hf hg)

private noncomputable def realToUnitBand (t : ℝ) : ℝ :=
  (realToOpenUnitInterval t + 1) / 2

private theorem realToUnitBand_mem (t : ℝ) : realToUnitBand t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hl, hr⟩ := realToOpenUnitInterval_mem t
  exact ⟨by dsimp [realToUnitBand]; linarith, by dsimp [realToUnitBand]; linarith⟩

private theorem realToUnitBand_surj : SurjOn realToUnitBand univ (Ioo (0 : ℝ) 1) := by
  intro u hu
  let v : Ioo (-1 : ℝ) 1 := ⟨2 * u - 1, ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
  obtain ⟨t, ht⟩ := realOpenUnitIntervalOrderIso.surjective v
  have he : realToOpenUnitInterval t = 2 * u - 1 :=
    congrArg Subtype.val ht
  refine ⟨t, mem_univ _, ?_⟩
  rw [realToUnitBand, he]
  ring

private theorem realToUnitBand_strictMono : StrictMono realToUnitBand := by
  intro x y hxy
  have h := strictMono_realToOpenUnitInterval hxy
  dsimp only [realToUnitBand]
  linarith

private theorem definableRealToUnitBand (S : OMinStructure) [DefinableRealField S] :
    S.DefinableMap (univ : Set ℝ) realToUnitBand := by
  have h := S.definable_comp S.definable_realToOpenUnitInterval
    (S.definableRealAffine (1 / 2) (1 / 2)) (mapsTo_univ _ _)
  convert h using 1
  funext t
  dsimp [realToUnitBand, Function.comp_def]
  ring

private noncomputable def realToPositiveRay (t : ℝ) : ℝ :=
  realToUnitBand t / (1 - realToUnitBand t)

private theorem realToPositiveRay_mem (t : ℝ) : realToPositiveRay t ∈ Ioi (0 : ℝ) := by
  have h := realToUnitBand_mem t
  exact div_pos h.1 (sub_pos.mpr h.2)

private theorem realToPositiveRay_surj : SurjOn realToPositiveRay univ (Ioi (0 : ℝ)) := by
  intro v hv
  have hv0 : 0 < v := hv
  have hden : 0 < 1 + v := add_pos zero_lt_one hv0
  have hu : v / (1 + v) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hv0 hden, (div_lt_one hden).mpr (by linarith)⟩
  obtain ⟨t, _, ht⟩ := realToUnitBand_surj hu
  refine ⟨t, mem_univ _, ?_⟩
  rw [realToPositiveRay, ht]
  have hsub : 0 < 1 - v / (1 + v) := sub_pos.mpr hu.2
  field_simp [hden.ne', hsub.ne']
  ring

private theorem realToPositiveRay_strictMono : StrictMono realToPositiveRay := by
  intro x y hxy
  have hx : 0 < 1 - realToUnitBand x := sub_pos.mpr (realToUnitBand_mem x).2
  have hy : 0 < 1 - realToUnitBand y := sub_pos.mpr (realToUnitBand_mem y).2
  apply (div_lt_div_iff₀ hx hy).mpr
  nlinarith [realToUnitBand_strictMono hxy]

private theorem definableRealToPositiveRay (S : OMinStructure) [DefinableRealField S] :
    S.DefinableMap (univ : Set ℝ) realToPositiveRay := by
  have hu := definableRealToUnitBand S
  have h1 : S.DefinableMap (univ : Set ℝ) (fun _ => (1 : ℝ)) :=
    S.definable_const _ 1 S.definable_univ
  exact OMinStructure.definableMap_div hu (OMinStructure.definableMap_sub h1 hu)
    (fun t _ => (sub_pos.mpr (realToUnitBand_mem t).2).ne')

/-- Split the last coordinate from the base as a scalar. -/
private def splitLast (d : ℕ) : Rn (d + 1) ≃ₜ Rn d × ℝ where
  toEquiv := (RnEncoding.equiv (α := Rn d × ℝ)).symm
  continuous_toFun := by
    change Continuous (fun z => ((splitAtEquiv d 1 z).1, z (Fin.last d)))
    have hfst : Continuous (fun z : Rn (d + 1) => (splitAtEquiv d 1 z).1) :=
      continuous_pi fun i => by
        change Continuous (fun z : Rn (d + 1) => z (Fin.castAdd 1 i))
        exact continuous_apply _
    exact hfst.prodMk (continuous_apply _)
  continuous_invFun := by
    change Continuous (fun p : Rn d × ℝ => (splitAtEquiv d 1).symm (p.1, scalarToRn1 p.2))
    simp only [splitAtEquiv_symm_apply]
    have hscalar : Continuous scalarToRn1 := continuous_pi fun _ => continuous_id
    exact (Fin.continuous_append d 1).comp (continuous_fst.prodMk (hscalar.comp continuous_snd))

private noncomputable def intervalChart {J : Set ℝ} [OrderTopology J]
    {ν : ℝ → ℝ} (hν : StrictMono ν) (hmem : ∀ t, ν t ∈ J)
    (hs : SurjOn ν univ J) : ℝ ≃ₜ J := by
  let ν' : ℝ → J := fun t => ⟨ν t, hmem t⟩
  have hs' : Surjective ν' := by
    intro y
    obtain ⟨x, _, hx⟩ := hs y.property
    exact ⟨x, Subtype.ext hx⟩
  exact (StrictMono.orderIsoOfSurjective ν' (hν.codRestrict _) hs').toHomeomorph

/-- The product of a base chart and a height chart has a definable affine band parameterization. -/
private theorem affineBand_definableHomeomorph (S : OMinStructure) [DefinableRealField S]
    {m d : ℕ} {A : Set (Rn m)} {B : Set (Rn (m + 1))} {J : Type} [TopologicalSpace J]
    (φ : Rn d ≃ₜ A) (hφ : S.DefinableMap univ (fun z => (φ z).val))
    (ν : ℝ ≃ₜ J) {heightValue : J → ℝ}
    (hν : S.DefinableMap univ (fun t => heightValue (ν t)))
    (band : B ≃ₜ A × J) {a b : Rn m → ℝ}
    (ha : S.DefinableMap A a) (hb : S.DefinableMap A b)
    (hband : ∀ (x : A) (t : J), (band.symm (x, t)).val =
      Fin.append x.val (scalarToRn1 (a x + b x * heightValue t))) :
    ∃ e : Rn (d + 1) ≃ₜ B, S.DefinableMap univ (fun z => (e z).val) := by
  let e := (splitLast d).trans ((φ.prodCongr ν).trans band.symm)
  let base : Rn (d + 1) → Rn m := fun z => (φ ((splitAtEquiv d 1 z).1)).val
  let height : Rn (d + 1) → ℝ := fun z => heightValue (ν (z (Fin.last d)))
  have hfst : S.DefinableMap (univ : Set (Rn (d + 1))) (fun z => (splitAtEquiv d 1 z).1) :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb 1) S.definable_univ
  have hbase : S.DefinableMap univ base :=
    S.definable_comp (g := fun w => (φ w).val) hfst hφ (mapsTo_univ _ _)
  have hbaseMem (z : Rn (d + 1)) : base z ∈ A := (φ ((splitAtEquiv d 1 z).1)).property
  have hheight : S.DefinableMap univ height :=
    S.definable_comp (g := fun t => heightValue (ν t))
      (S.definableCoordinateEval (Fin.last d)) hν (mapsTo_univ _ _)
  have ha' := S.definable_comp hbase ha (fun z _ => hbaseMem z)
  have hb' := S.definable_comp hbase hb (fun z _ => hbaseMem z)
  have he (z : Rn (d + 1)) : (e z).val =
      Fin.append (base z) (scalarToRn1 (a (base z) + b (base z) * height z)) :=
    hband (φ ((splitAtEquiv d 1 z).1)) (ν (z (Fin.last d)))
  refine ⟨e, ?_⟩
  rw [funext he]
  exact definableMap_appendScalar hbase
    (OMinStructure.definableMap_add ha' (OMinStructure.definableMap_mul hb' hheight))

/-- Every recursive cylindrical cell has a homeomorphism from its Euclidean model
whose forward map is definable. -/
theorem IsCylindricalCell.exists_definableHomeomorph {S : OMinStructure} [DefinableRealField S]
    {m : ℕ} {c : CellOf S.Definable m} (hc : IsCylindricalCell S c) :
    ∃ e : Rn c.shape.dim ≃ₜ c.carrier, S.DefinableMap univ (fun z => (e z).val) := by
  induction hc with
  | zero =>
    refine ⟨(Homeomorph.Set.univ (Rn 0)).symm, ?_⟩
    change S.DefinableMap (univ : Set (Rn 0)) (fun z => z)
    exact S.definableMap_coordinateEmbedding (Function.Embedding.refl (Fin 0)) S.definable_univ
  | @graph m base _ f hf hcont ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨e.trans (graphCellHomeomorph hcont).symm, ?_⟩
    change S.DefinableMap (univ : Set (Rn base.shape.dim))
      (fun z => Fin.append (e z).val (f (e z).val))
    exact S.definable_comp (f := fun z => (e z).val) he
      (S.definableMap_graphCell_section hf) (fun z _ => (e z).property)
  | @boundedBand m base _ f g hf hg hfcont hgcont hlt ih =>
    obtain ⟨e, he⟩ := ih
    let ν := intervalChart realToUnitBand_strictMono realToUnitBand_mem realToUnitBand_surj
    exact affineBand_definableHomeomorph S e he ν (heightValue := Subtype.val)
      (definableRealToUnitBand S) (boundedBandHomeomorph hfcont hgcont hlt)
      hf (OMinStructure.definableMap_sub hg hf) (by
        intro x t
        change (splitAtEquiv m 1).symm (x.val, scalarToRn1 (f x + (g x - f x) * t)) = _
        exact splitAtEquiv_symm_apply _ _)
  | @halfInfiniteBand m base _ f hf hcont ih =>
    obtain ⟨e, he⟩ := ih
    let ν := intervalChart realToPositiveRay_strictMono realToPositiveRay_mem realToPositiveRay_surj
    have h1 : S.DefinableMap base.carrier (fun _ => (1 : ℝ)) :=
      S.definable_const _ 1 base.definable
    exact affineBand_definableHomeomorph S e he ν (heightValue := Subtype.val)
      (definableRealToPositiveRay S) (halfInfiniteBandHomeomorph hcont) hf h1 (by
        intro x t
        change (splitAtEquiv m 1).symm (x.val, scalarToRn1 (f x + 1 * t)) = _
        exact splitAtEquiv_symm_apply _ _)
  | @belowBand m base _ g hg hcont ih =>
    obtain ⟨e, he⟩ := ih
    let ν := intervalChart realToPositiveRay_strictMono realToPositiveRay_mem realToPositiveRay_surj
    have hneg : S.DefinableMap base.carrier (fun _ => (-1 : ℝ)) :=
      S.definable_const _ (-1) base.definable
    exact affineBand_definableHomeomorph S e he ν (heightValue := Subtype.val)
      (definableRealToPositiveRay S) (belowBandHomeomorph hcont) hg hneg (by
        intro x t
        change (splitAtEquiv m 1).symm (x.val, scalarToRn1 (g x + -1 * t)) = _
        exact splitAtEquiv_symm_apply _ _)
  | @fullBand m base _ ih =>
    obtain ⟨e, he⟩ := ih
    have hzero : S.DefinableMap base.carrier (fun _ => (0 : ℝ)) :=
      S.definable_const _ 0 base.definable
    have h1 : S.DefinableMap base.carrier (fun _ => (1 : ℝ)) :=
      S.definable_const _ 1 base.definable
    have hid : S.DefinableMap (univ : Set ℝ) id := by
      simpa only [one_mul, add_zero, id] using S.definableRealAffine 1 0
    exact affineBand_definableHomeomorph S e he (Homeomorph.refl ℝ) (heightValue := id)
      hid (fullBandHomeomorph base.carrier) hzero h1 (by
        intro x t
        change (splitAtEquiv m 1).symm (x.val, scalarToRn1 t) =
          Fin.append x.val (scalarToRn1 (0 + 1 * t))
        simp)

private theorem homeomorph_bijOn {d m : ℕ} {A : Set (Rn m)} (e : Rn d ≃ₜ A) :
    BijOn (fun z => (e z).val) univ A := by
  refine BijOn.mk ?_ ?_ ?_
  · intro z _
    exact (e z).property
  · intro x _ y _ h
    exact e.injective (Subtype.ext h)
  · intro y hy
    exact ⟨e.symm ⟨y, hy⟩, mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩

/-- Every cylindrical cell has a definable bijection from its Euclidean model. -/
theorem IsCylindricalCell.exists_definableBijection {S : OMinStructure} [DefinableRealField S]
    {m : ℕ} {c : CellOf S.Definable m} (hc : IsCylindricalCell S c) :
    ∃ φ : Rn c.shape.dim → Rn m, S.DefinableMap univ φ ∧ BijOn φ univ c.carrier := by
  obtain ⟨e, he⟩ := hc.exists_definableHomeomorph
  exact ⟨fun z => (e z).val, he, homeomorph_bijOn e⟩

/-- Every cylindrical cell is the definable image of its Euclidean model. -/
theorem IsCylindricalCell.exists_definableSurjection {S : OMinStructure} [DefinableRealField S]
    {m : ℕ} {c : CellOf S.Definable m} (hc : IsCylindricalCell S c) :
    ∃ φ : Rn c.shape.dim → Rn m, S.DefinableMap univ φ ∧
      MapsTo φ univ c.carrier ∧ SurjOn φ univ c.carrier := by
  obtain ⟨φ, hφ, hbij⟩ := hc.exists_definableBijection
  exact ⟨φ, hφ, hbij.mapsTo, hbij.surjOn⟩

/-- The parameterization of a cylindrical cell and its inverse are continuous
and definable on their respective domains. -/
theorem IsCylindricalCell.exists_definableContinuousBijectionWithInverse
    {S : OMinStructure} [DefinableRealField S]
    {m : ℕ} {c : CellOf S.Definable m} (hc : IsCylindricalCell S c) :
    ∃ (φ : Rn c.shape.dim → Rn m) (ψ : Rn m → Rn c.shape.dim),
      S.DefinableMap univ φ ∧ Continuous φ ∧
        S.DefinableMap c.carrier ψ ∧ ContinuousOn ψ c.carrier ∧
        BijOn φ univ c.carrier ∧ InvOn ψ φ univ c.carrier := by
  obtain ⟨e, he⟩ := hc.exists_definableHomeomorph
  let φ : Rn c.shape.dim → Rn m := fun z => (e z).val
  let ψ := Function.invFunOn φ univ
  have hbij : BijOn φ univ c.carrier := homeomorph_bijOn e
  have hInv : InvOn ψ φ univ c.carrier := hbij.invOn_invFunOn
  have hψ : ContinuousOn ψ c.carrier := by
    rw [continuousOn_iff_continuous_restrict]
    have h : c.carrier.restrict ψ = (fun x => e.symm x) := by
      funext x
      have hleft := hInv.1 (mem_univ (e.symm x))
      have hright : φ (e.symm x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
      simpa only [Set.restrict_apply, hright] using hleft
    rw [h]
    exact e.symm.continuous
  exact ⟨φ, ψ, he, continuous_subtype_val.comp e.continuous, S.definableMap_invFunOn he hbij,
    hψ, hbij, hInv⟩

/-- The parameterization of a cylindrical cell and its inverse are both definable. -/
theorem IsCylindricalCell.exists_definableBijectionWithInverse
    {S : OMinStructure} [DefinableRealField S]
    {m : ℕ} {c : CellOf S.Definable m} (hc : IsCylindricalCell S c) :
    ∃ (φ : Rn c.shape.dim → Rn m) (ψ : Rn m → Rn c.shape.dim),
      S.DefinableMap univ φ ∧ S.DefinableMap c.carrier ψ ∧
        BijOn φ univ c.carrier ∧ InvOn ψ φ univ c.carrier := by
  obtain ⟨φ, ψ, hφ, -, hψ, -, hbij, hInv⟩ := hc.exists_definableContinuousBijectionWithInverse
  exact ⟨φ, ψ, hφ, hψ, hbij, hInv⟩

end LeanOMIN
