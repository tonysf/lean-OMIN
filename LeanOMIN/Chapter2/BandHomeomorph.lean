import LeanOMIN.Chapter2.BandCell
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.Linarith

open Set

namespace LeanOMIN

private def splitScalar (m : ℕ) : Rn (m + 1) ≃ₜ Rn m × ℝ where
  toEquiv := (RnEncoding.equiv (α := Rn m × ℝ)).symm
  continuous_toFun := by
    change Continuous (fun z => ((splitAtEquiv m 1 z).1, rn1ToScalar (splitAtEquiv m 1 z).2))
    have hbase : Continuous (fun z => (splitAtEquiv m 1 z).1) := continuous_pi fun i => by
      change Continuous (fun z : Rn (m + 1) => z (Fin.castAdd 1 i))
      exact continuous_apply _
    have hheight : Continuous (fun z => rn1ToScalar (splitAtEquiv m 1 z).2) := by
      change Continuous (fun z : Rn (m + 1) => z (Fin.natAdd m (0 : Fin 1)))
      exact continuous_apply _
    exact hbase.prodMk hheight
  continuous_invFun := by
    change Continuous (fun p : Rn m × ℝ => (splitAtEquiv m 1).symm (p.1, scalarToRn1 p.2))
    simp only [splitAtEquiv_symm_apply]
    have hscalar : Continuous scalarToRn1 := continuous_pi fun _ => continuous_id
    exact (Fin.continuous_append m 1).comp (continuous_fst.prodMk (hscalar.comp continuous_snd))

private theorem isOpen_prefixProjection_one {m : ℕ} {B : Set (Rn (m + 1))}
    (hB : IsOpen B) : IsOpen (prefixProjection m 1 B) := by
  let e := splitScalar m
  have he (x : Rn m) (t : ℝ) : e.symm (x, t) = Fin.append x (scalarToRn1 t) :=
    splitAtEquiv_symm_apply x (scalarToRn1 t)
  have hproj : Prod.fst '' (e.symm ⁻¹' B) = prefixProjection m 1 B := by
    ext x
    constructor
    · rintro ⟨⟨y, t⟩, hyt, rfl⟩
      change e.symm (y, t) ∈ B at hyt
      rw [he] at hyt
      exact ⟨scalarToRn1 t, hyt⟩
    · rintro ⟨y, hy⟩
      refine ⟨(x, rn1ToScalar y), ?_, rfl⟩
      change e.symm (x, rn1ToScalar y) ∈ B
      rwa [he, scalarToRn1_rn1ToScalar]
  rw [← hproj]
  exact isOpenMap_fst _ (e.symm.isOpen_preimage.mpr hB)

private theorem isOpen_sectionBand {m : ℕ} {A : Set (Rn m)} {f : Rn m → ℝ}
    (hA : IsOpen A) (hf : ContinuousOn f A) {T : Set ℝ} (hT : IsOpen T) :
    IsOpen {p : Rn m × ℝ | p.1 ∈ A ∧ p.2 - f p.1 ∈ T} := by
  let B : Set (Rn m × ℝ) := A ×ˢ Set.univ
  have hbase : ContinuousOn (fun p : Rn m × ℝ => f p.1) B :=
    hf.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hdiff : ContinuousOn (fun p : Rn m × ℝ => p.2 - f p.1) B :=
    continuous_snd.continuousOn.sub hbase
  convert hdiff.isOpen_inter_preimage (hA.prod isOpen_univ) hT using 1
  ext p
  simp [B]

/-- A band above a continuous lower section is open exactly when its base is open. -/
theorem isOpen_halfInfiniteBand_iff {m : ℕ} {A : Set (Rn m)} {f : Rn m → ℝ}
    (hf : ContinuousOn f A) : IsOpen (halfInfiniteBand A f) ↔ IsOpen A := by
  constructor
  · intro h
    simpa only [prefixProjection_halfInfiniteBand] using isOpen_prefixProjection_one h
  · intro h
    apply (splitScalar m).isOpen_preimage.mpr
    simpa only [mem_Ioi, sub_pos] using isOpen_sectionBand h hf (isOpen_Ioi (a := 0))

/-- A band below a continuous upper section is open exactly when its base is open. -/
theorem isOpen_belowBand_iff {m : ℕ} {A : Set (Rn m)} {g : Rn m → ℝ}
    (hg : ContinuousOn g A) : IsOpen (belowBand A g) ↔ IsOpen A := by
  constructor
  · intro h
    simpa only [prefixProjection_belowBand] using isOpen_prefixProjection_one h
  · intro h
    apply (splitScalar m).isOpen_preimage.mpr
    simpa only [mem_Iio, sub_neg] using isOpen_sectionBand h hg (isOpen_Iio (a := 0))

/-- A bounded band with ordered continuous sections is open exactly when its base is open. -/
theorem isOpen_boundedBand_iff {m : ℕ} {A : Set (Rn m)} {f g : Rn m → ℝ}
    (hf : ContinuousOn f A) (hg : ContinuousOn g A) (hlt : ∀ x ∈ A, f x < g x) :
    IsOpen (boundedBand A f g) ↔ IsOpen A := by
  constructor
  · intro h
    simpa only [prefixProjection_boundedBand_of_lt hlt] using isOpen_prefixProjection_one h
  · intro h
    have habove := (isOpen_halfInfiniteBand_iff hf).mpr h
    have hbelow := (isOpen_belowBand_iff hg).mpr h
    convert habove.inter hbelow using 1
    ext z
    simp only [boundedBand, halfInfiniteBand, belowBand, encodeSet, mem_inter_iff, mem_preimage,
      mem_setOf_eq]
    exact ⟨fun ⟨hA, hl, hu⟩ => ⟨⟨hA, hl⟩, ⟨hA, hu⟩⟩,
      fun ⟨⟨hA, hl⟩, ⟨_, hu⟩⟩ => ⟨hA, hl, hu⟩⟩

/-- A band with full fibers is open exactly when its base is open. -/
theorem isOpen_fullBand_iff {m : ℕ} {A : Set (Rn m)} : IsOpen (fullBand A) ↔ IsOpen A := by
  constructor
  · intro h
    simpa only [prefixProjection_fullBand] using isOpen_prefixProjection_one h
  · intro h
    change IsOpen ((splitScalar m) ⁻¹' (A ×ˢ (Set.univ : Set ℝ)))
    exact (splitScalar m).isOpen_preimage.mpr (h.prod isOpen_univ)

/-- Decode a band and view its first coordinate as a point of the base. -/
private def bandOverBaseHomeomorph {m : ℕ} (A : Set (Rn m)) (I : Rn m → Set ℝ) :
    (encodeSet (Rn m × ℝ) {p : Rn m × ℝ | p.1 ∈ A ∧ p.2 ∈ I p.1}) ≃ₜ
      {p : A × ℝ // p.2 ∈ I p.1} := by
  let B : Set (Rn m × ℝ) := {p | p.1 ∈ A ∧ p.2 ∈ I p.1}
  have hsplit : (encodeSet (Rn m × ℝ) B) ≃ₜ B :=
    (splitScalar m).subtype fun _ => Iff.rfl
  exact hsplit.trans {
    toFun := fun p => ⟨(⟨p.val.1, p.property.1⟩, p.val.2), p.property.2⟩
    invFun := fun p => ⟨(p.val.1.val, p.val.2), ⟨p.val.1.property, p.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by
      have hbase : Continuous (fun p : B => (⟨p.val.1, p.property.1⟩ : A)) :=
        continuous_subtype_val.fst.subtype_mk _
      exact (hbase.prodMk continuous_subtype_val.snd).subtype_mk _
    continuous_invFun := by
      have hbase : Continuous (fun p : {p : A × ℝ // p.2 ∈ I p.1} => p.val.1.val) :=
        continuous_subtype_val.comp continuous_subtype_val.fst
      exact (hbase.prodMk continuous_subtype_val.snd).subtype_mk _ }

/-- A fixed fiber interval gives a product of the base and the interval subtype. -/
private def cylinderHomeomorph {X : Type*} [TopologicalSpace X] (J : Set ℝ) :
    {p : X × ℝ // p.2 ∈ J} ≃ₜ X × J where
  toFun p := (p.val.1, ⟨p.val.2, p.property⟩)
  invFun p := ⟨(p.1, p.2.val), p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)
  continuous_invFun :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- Apply an affine real homeomorphism in each fiber, with continuous coefficients. -/
private noncomputable def affineFiberHomeomorph {X : Type*} [TopologicalSpace X] (a b : X → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hb0 : ∀ x, b x ≠ 0) :
    X × ℝ ≃ₜ X × ℝ where
  toFun p := (p.1, a p.1 + b p.1 * p.2)
  invFun p := (p.1, (p.2 - a p.1) / b p.1)
  left_inv p := by
    refine Prod.ext rfl ?_
    change (a p.1 + b p.1 * p.2 - a p.1) / b p.1 = p.2
    rw [show a p.1 + b p.1 * p.2 - a p.1 = b p.1 * p.2 by linarith]
    exact mul_div_cancel_left₀ _ (hb0 p.1)
  right_inv p := by
    refine Prod.ext rfl ?_
    change a p.1 + b p.1 * ((p.2 - a p.1) / b p.1) = p.2
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (hb0 p.1)]
    linarith
  continuous_toFun :=
    continuous_fst.prodMk ((ha.comp continuous_fst).add ((hb.comp continuous_fst).mul continuous_snd))
  continuous_invFun :=
    continuous_fst.prodMk ((continuous_snd.sub (ha.comp continuous_fst)).div
      (hb.comp continuous_fst) fun p => hb0 p.1)

private noncomputable def affineBandHomeomorph {m : ℕ} {A : Set (Rn m)}
    {I : Rn m → Set ℝ} {J : Set ℝ} (a b : A → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hb0 : ∀ x, b x ≠ 0) (hI : ∀ p : A × ℝ, p.2 ∈ J ↔ a p.1 + b p.1 * p.2 ∈ I p.1) :
    (encodeSet (Rn m × ℝ) {p : Rn m × ℝ | p.1 ∈ A ∧ p.2 ∈ I p.1}) ≃ₜ A × J :=
  (bandOverBaseHomeomorph A I).trans
    (((affineFiberHomeomorph a b ha hb hb0).subtype hI).symm.trans (cylinderHomeomorph J))

/-- Normalize a bounded band using the affine maps from `(0,1)` to its fibers. -/
noncomputable def boundedBandHomeomorph {m : ℕ} {A : Set (Rn m)} {f g : Rn m → ℝ}
    (hf : ContinuousOn f A) (hg : ContinuousOn g A) (hlt : ∀ x ∈ A, f x < g x) :
    boundedBand A f g ≃ₜ A × Ioo (0 : ℝ) 1 := by
  refine affineBandHomeomorph (I := fun x => Ioo (f x) (g x))
    (fun x => f x) (fun x => g x - f x) hf.restrict (hg.restrict.sub hf.restrict) ?_ ?_
  · intro x
    exact (sub_pos.mpr (hlt x x.property)).ne'
  · rintro ⟨x, t⟩
    have hgap := sub_pos.mpr (hlt x x.property)
    change 0 < t ∧ t < 1 ↔ f x < f x + (g x - f x) * t ∧ f x + (g x - f x) * t < g x
    have hleft : 0 < t ↔ f x < f x + (g x - f x) * t := by
      rw [lt_add_iff_pos_right]
      simpa using (mul_lt_mul_iff_right₀ hgap (b := 0) (c := t)).symm
    have hright : t < 1 ↔ f x + (g x - f x) * t < g x := by
      have h := mul_lt_mul_iff_right₀ hgap (b := t) (c := 1)
      rw [mul_one] at h
      exact h.symm.trans ⟨fun h' => by linarith, fun h' => by linarith⟩
    exact and_congr hleft hright

/-- Translation normalizes the band above a continuous lower section. -/
noncomputable def halfInfiniteBandHomeomorph {m : ℕ} {A : Set (Rn m)} {f : Rn m → ℝ}
    (hf : ContinuousOn f A) : halfInfiniteBand A f ≃ₜ A × Ioi (0 : ℝ) := by
  refine affineBandHomeomorph (I := fun x => Ioi (f x))
    (fun x => f x) (fun _ => 1) hf.restrict continuous_const (fun _ => one_ne_zero) ?_
  rintro ⟨x, t⟩
  simp

/-- Reflection and translation normalize the band below a continuous upper section. -/
noncomputable def belowBandHomeomorph {m : ℕ} {A : Set (Rn m)} {g : Rn m → ℝ}
    (hg : ContinuousOn g A) : belowBand A g ≃ₜ A × Ioi (0 : ℝ) := by
  refine affineBandHomeomorph (I := fun x => Iio (g x))
    (fun x => g x) (fun _ => -1) hg.restrict continuous_const (fun _ => neg_ne_zero.mpr one_ne_zero) ?_
  rintro ⟨x, t⟩
  change 0 < t ↔ g x + -1 * t < g x
  constructor <;> intro ht <;> linarith

/-- A band with full fibers is the product of its base and the real line. -/
def fullBandHomeomorph {m : ℕ} (A : Set (Rn m)) : fullBand A ≃ₜ A × ℝ :=
  (bandOverBaseHomeomorph A fun _ => univ).trans <|
    (cylinderHomeomorph univ).trans ((Homeomorph.refl A).prodCongr (Homeomorph.Set.univ ℝ))

private noncomputable def centeredOpenUnitHomeomorph : Ioo (0 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 where
  toFun t := ⟨2 * (t : ℝ) - 1, by
    obtain ⟨hl, hu⟩ := t.property
    exact ⟨by linarith, by linarith⟩⟩
  invFun u := ⟨((u : ℝ) + 1) / 2, by
    obtain ⟨hl, hu⟩ := u.property
    exact ⟨by linarith, by linarith⟩⟩
  left_inv t := by
    apply Subtype.ext
    change (2 * (t : ℝ) - 1 + 1) / 2 = (t : ℝ)
    linarith
  right_inv u := by
    apply Subtype.ext
    change 2 * (((u : ℝ) + 1) / 2) - 1 = (u : ℝ)
    linarith
  continuous_toFun := by
    have h : Continuous (fun t : Ioo (0 : ℝ) 1 => 2 * (t : ℝ) - 1) :=
      (continuous_const.mul continuous_subtype_val).sub continuous_const
    exact h.subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun u : Ioo (-1 : ℝ) 1 => ((u : ℝ) + 1) / 2) :=
      (continuous_subtype_val.add continuous_const).div_const _
    exact h.subtype_mk _

private noncomputable def openUnitHomeomorphReal : Ioo (0 : ℝ) 1 ≃ₜ ℝ :=
  centeredOpenUnitHomeomorph.trans (orderIsoIooNegOneOne ℝ).symm.toHomeomorph

private theorem one_add_pos_of_pos (t : Ioi (0 : ℝ)) : 0 < 1 + (t : ℝ) :=
  add_pos zero_lt_one t.property

private theorem one_sub_pos_of_openUnit (u : Ioo (0 : ℝ) 1) : 0 < 1 - (u : ℝ) :=
  sub_pos.mpr u.property.2

/-- The increasing rational map `t ↦ t / (1 + t)` sends the positive ray to the open unit interval. -/
private noncomputable def positiveRayHomeomorphOpenUnit : Ioi (0 : ℝ) ≃ₜ Ioo (0 : ℝ) 1 where
  toFun t := ⟨(t : ℝ) / (1 + (t : ℝ)),
    ⟨div_pos t.property (one_add_pos_of_pos t),
      (div_lt_one (one_add_pos_of_pos t)).2 (by linarith)⟩⟩
  invFun u := ⟨(u : ℝ) / (1 - (u : ℝ)), div_pos u.property.1 (one_sub_pos_of_openUnit u)⟩
  left_inv t := by
    apply Subtype.ext
    change ((t : ℝ) / (1 + (t : ℝ))) / (1 - (t : ℝ) / (1 + (t : ℝ))) = (t : ℝ)
    have hpos := one_add_pos_of_pos t
    have hden := sub_pos.mpr ((div_lt_one hpos).2 (by linarith : (t : ℝ) < 1 + (t : ℝ)))
    field_simp [hpos.ne', hden.ne']
    ring
  right_inv u := by
    apply Subtype.ext
    change ((u : ℝ) / (1 - (u : ℝ))) / (1 + (u : ℝ) / (1 - (u : ℝ))) = (u : ℝ)
    have hpos := one_sub_pos_of_openUnit u
    have hden := add_pos zero_lt_one (div_pos u.property.1 hpos)
    field_simp [hpos.ne', hden.ne']
    ring
  continuous_toFun := by
    have h : Continuous (fun t : Ioi (0 : ℝ) => (t : ℝ) / (1 + (t : ℝ))) :=
      continuous_subtype_val.div (continuous_const.add continuous_subtype_val)
        fun t => (one_add_pos_of_pos t).ne'
    exact h.subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun u : Ioo (0 : ℝ) 1 => (u : ℝ) / (1 - (u : ℝ))) :=
      continuous_subtype_val.div (continuous_const.sub continuous_subtype_val)
        fun u => (one_sub_pos_of_openUnit u).ne'
    exact h.subtype_mk _

private noncomputable def positiveRayHomeomorphReal : Ioi (0 : ℝ) ≃ₜ ℝ :=
  positiveRayHomeomorphOpenUnit.trans openUnitHomeomorphReal

private def bandModelHomeomorph {Def : ∀ {n : ℕ}, Set (Rn n) → Prop} {m : ℕ}
    (base : CellOf Def m) {J : Type*} [TopologicalSpace J] (e : J ≃ₜ ℝ) :
    base.carrier × J ≃ₜ Rn (base.shape.dim + 1) :=
  (base.homeomorph.prodCongr e).trans (splitScalar base.shape.dim).symm

namespace CellOf

/-- The bounded band between two ordered continuous definable sections of a cell. -/
noncomputable def boundedBand {S : OMinStructure} {m : ℕ} (base : CellOf S.Definable m)
    {f g : Rn m → ℝ} (hf : S.DefinableScalarMap base.carrier f)
    (hg : S.DefinableScalarMap base.carrier g) (hfcont : ContinuousOn f base.carrier)
    (hgcont : ContinuousOn g base.carrier) (hlt : ∀ x ∈ base.carrier, f x < g x) :
    CellOf S.Definable (m + 1) where
  carrier := LeanOMIN.boundedBand base.carrier f g
  definable := S.definableBoundedBand hf hg
  shape := .band base.shape
  homeomorph := (boundedBandHomeomorph hfcont hgcont hlt).trans
    (bandModelHomeomorph base openUnitHomeomorphReal)

/-- The band above a continuous definable lower section of a cell. -/
noncomputable def halfInfiniteBand {S : OMinStructure} {m : ℕ} (base : CellOf S.Definable m)
    {f : Rn m → ℝ} (hf : S.DefinableScalarMap base.carrier f)
    (hfcont : ContinuousOn f base.carrier) : CellOf S.Definable (m + 1) where
  carrier := LeanOMIN.halfInfiniteBand base.carrier f
  definable := S.definableHalfInfiniteBand hf
  shape := .band base.shape
  homeomorph := (halfInfiniteBandHomeomorph hfcont).trans
    (bandModelHomeomorph base positiveRayHomeomorphReal)

/-- The band below a continuous definable upper section of a cell. -/
noncomputable def belowBand {S : OMinStructure} {m : ℕ} (base : CellOf S.Definable m)
    {g : Rn m → ℝ} (hg : S.DefinableScalarMap base.carrier g)
    (hgcont : ContinuousOn g base.carrier) : CellOf S.Definable (m + 1) where
  carrier := LeanOMIN.belowBand base.carrier g
  definable := S.definableBelowBand hg
  shape := .band base.shape
  homeomorph := (belowBandHomeomorph hgcont).trans (bandModelHomeomorph base positiveRayHomeomorphReal)

/-- The band over a cell with every fiber equal to the real line. -/
def fullBand {S : OMinStructure} {m : ℕ} (base : CellOf S.Definable m) :
    CellOf S.Definable (m + 1) where
  carrier := LeanOMIN.fullBand base.carrier
  definable := S.definableFullBand base.definable
  shape := .band base.shape
  homeomorph := (fullBandHomeomorph base.carrier).trans (bandModelHomeomorph base (.refl ℝ))

end CellOf

end LeanOMIN
