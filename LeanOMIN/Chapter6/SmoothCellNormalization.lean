import LeanOMIN.Chapter6.SmoothCells
import LeanOMIN.Chapter6.SmoothIntervalCharts

open Set Function

namespace LeanOMIN

/-- A definable smooth parametrization of a carrier by a full Euclidean
space, with a definable inverse smooth within the carrier. -/
structure DefinableSmoothDiffeomorphRn (S : OMinStructure) (k d : ℕ) {n : ℕ}
    (A : Set (Rn n)) where
  param : Rn d → Rn n
  coord : Rn n → Rn d
  definable_carrier : S.Definable A
  definable_param : S.DefinableMap univ param
  definable_coord : S.DefinableMap A coord
  contDiff_param : ContDiff ℝ k param
  contDiffOn_coord : ContDiffOn ℝ k coord A
  param_mem : ∀ x, param x ∈ A
  leftInverse_coord : LeftInverse coord param
  rightInvOn_coord : RightInvOn coord param A

namespace DefinableSmoothDiffeomorphRn

open OMinStructure

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)} {U : Set (Rn d)}

theorem bijOn_param (D : DefinableSmoothDiffeomorphRn S k d A) :
    BijOn D.param univ A :=
  ⟨fun x _ => D.param_mem x, D.leftInverse_coord.injective.injOn,
    fun x hx => ⟨D.coord x, mem_univ _, D.rightInvOn_coord hx⟩⟩

/-- The whole Euclidean space has its identity parametrization. -/
def full (S : OMinStructure) (k d : ℕ) :
    DefinableSmoothDiffeomorphRn S k d (univ : Set (Rn d)) where
  param := id
  coord := id
  definable_carrier := S.definable_univ
  definable_param := S.definableMap_coordinateEmbedding (Embedding.refl (Fin d)) S.definable_univ
  definable_coord := S.definableMap_coordinateEmbedding (Embedding.refl (Fin d)) S.definable_univ
  contDiff_param := contDiff_id
  contDiffOn_coord := contDiff_id.contDiffOn
  param_mem := mem_univ
  leftInverse_coord := fun _ => rfl
  rightInvOn_coord := fun _ _ => rfl

/-- A parametrization of a free-coordinate chart's domain gives a
parametrization of its carrier. -/
def throughChart (T : SmoothCellChart S k d A)
    (D : DefinableSmoothDiffeomorphRn S k d T.domain) :
    DefinableSmoothDiffeomorphRn S k d A := by
  have hD : MapsTo D.param univ T.domain := D.bijOn_param.mapsTo
  have hA := (T.bijOn_param.image_eq) ▸ S.definable_image T.definable_param
  refine ⟨T.param ∘ D.param, D.coord ∘ T.coord, hA,
    S.definable_comp D.definable_param T.definable_param hD,
    S.definable_comp (T.definable_coord hA) D.definable_coord T.coord_mapsTo,
    contDiffOn_univ.mp (T.contDiffOn_param.comp D.contDiff_param.contDiffOn hD),
    D.contDiffOn_coord.comp T.contDiff_coord.contDiffOn T.coord_mapsTo,
    fun x => T.bijOn_param.mapsTo (D.param_mem x), ?_, ?_⟩
  · intro x
    change D.coord (T.coord (T.param (D.param x))) = x
    rw [show T.coord (T.param (D.param x)) = D.param x from T.leftInvOn_coord (D.param_mem x)]
    exact D.leftInverse_coord x
  · intro x hx
    change T.param (D.param (D.coord (T.coord x))) = x
    rw [show D.param (D.coord (T.coord x)) = T.coord x from D.rightInvOn_coord (T.coord_mapsTo hx)]
    exact T.rightInvOn_coord hx

private def baseCoord (z : Rn (d + 1)) : Rn d := (splitAtEquiv d 1 z).1

private def height (z : Rn (d + 1)) : ℝ := rn1ToScalar (splitAtEquiv d 1 z).2

@[simp] private theorem prefix_append (x : Rn d) (t : ℝ) :
    baseCoord (Fin.append x (scalarToRn1 t)) = x := by
  simp only [baseCoord, splitAtEquiv_fin_append]

@[simp] private theorem height_append (x : Rn d) (t : ℝ) :
    height (Fin.append x (scalarToRn1 t)) = t := by
  simp only [height, splitAtEquiv_fin_append, rn1ToScalar_scalarToRn1]

private theorem append_prefix_height (z : Rn (d + 1)) :
    Fin.append (baseCoord z) (scalarToRn1 (height z)) = z := by
  simp only [baseCoord, height, scalarToRn1_rn1ToScalar, ← splitAtEquiv_symm_apply]
  exact (splitAtEquiv d 1).symm_apply_apply z

private theorem definableMap_prefix {X : Set (Rn (d + 1))} (hX : S.Definable X) :
    S.DefinableMap X baseCoord :=
  S.definableMap_coordinateEmbedding (Fin.castAddEmb 1) hX

private theorem definableMap_height {X : Set (Rn (d + 1))} (hX : S.Definable X) :
    S.DefinableMap X height :=
  S.definable_restrict (subset_univ X) hX (S.definableCoordinateEval (Fin.natAdd d 0))

private theorem contDiff_prefix : ContDiff ℝ k (baseCoord (d := d)) :=
  contDiff_pi.mpr fun i => (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (d + 1) => ℝ) (Fin.castAdd 1 i)).contDiff

private theorem contDiff_height : ContDiff ℝ k (height (d := d)) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) (Fin.natAdd d 0)).contDiff

private theorem contDiffOn_appendScalar {X : Set (Rn (d + 1))}
    {f : Rn (d + 1) → Rn d} {g : Rn (d + 1) → ℝ}
    (hf : ContDiffOn ℝ k f X) (hg : ContDiffOn ℝ k g X) :
    ContDiffOn ℝ k (fun x => Fin.append (f x) (scalarToRn1 (g x))) X := by
  apply contDiffOn_pi.mpr
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa only [Fin.append_left] using contDiffOn_pi.mp hf j
  · intro j
    simpa only [Fin.append_right, scalarToRn1] using hg

/-- Extend a Euclidean parametrization across a band represented by a
nondegenerate affine change of a fixed height interval. -/
noncomputable def affineBand (D : DefinableSmoothDiffeomorphRn S k d U)
    {I : Set ℝ} (J : SmoothIntervalChart S k I) {a b : Rn d → ℝ}
    (ha : S.DefinableMap U a) (hb : S.DefinableMap U b)
    (has : ContDiffOn ℝ k a U) (hbs : ContDiffOn ℝ k b U) (hb0 : ∀ x ∈ U, b x ≠ 0)
    {V : Set (Rn (d + 1))} (hV : S.Definable V)
    (hBand : ∀ x t, Fin.append x (scalarToRn1 t) ∈ V ↔ x ∈ U ∧ (t - a x) / b x ∈ I) :
    DefinableSmoothDiffeomorphRn S k (d + 1) V := by
  let base : Rn (d + 1) → Rn d := D.param ∘ baseCoord
  let level : Rn (d + 1) → ℝ := J.param ∘ height
  let lift (z : Rn (d + 1)) := a (base z) + b (base z) * level z
  let scale (z : Rn (d + 1)) := (height z - a (baseCoord z)) / b (baseCoord z)
  let F (z : Rn (d + 1)) := Fin.append (base z) (scalarToRn1 (lift z))
  let G (z : Rn (d + 1)) := Fin.append (D.coord (baseCoord z)) (scalarToRn1 (J.coord (scale z)))
  have hBase : MapsTo base univ U := fun z _ => D.param_mem (baseCoord z)
  have hFst : MapsTo baseCoord V U := fun z hz =>
    ((hBand (baseCoord z) (height z)).mp ((append_prefix_height z).symm ▸ hz)).1
  have hScale : MapsTo scale V I := fun z hz =>
    ((hBand (baseCoord z) (height z)).mp ((append_prefix_height z).symm ▸ hz)).2
  have hScaleF (z : Rn (d + 1)) : scale (F z) = level z := by
    simp only [scale, F, height_append, prefix_append, lift, add_sub_cancel_left]
    exact mul_div_cancel_left₀ (level z) (hb0 _ (hBase (mem_univ z)))
  refine ⟨F, G, hV, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hbDef := S.definable_comp (definableMap_prefix S.definable_univ) D.definable_param
      (mapsTo_univ _ _)
    have hl : S.DefinableMap univ level :=
      S.definable_comp (definableMap_height S.definable_univ) J.definable_param
      (mapsTo_univ _ _)
    have hLift := definableMap_add (S.definable_comp hbDef ha hBase)
      (definableMap_mul (S.definable_comp hbDef hb hBase) hl)
    exact definableMap_append hbDef (S.definableMap_scalarToRn1_iff.mpr hLift)
  · have hp := definableMap_prefix hV
    have hs := definableMap_div (definableMap_sub (definableMap_height hV) (S.definable_comp hp ha hFst))
      (S.definable_comp hp hb hFst) (fun _ hz => hb0 _ (hFst hz))
    exact definableMap_append (S.definable_comp hp D.definable_coord hFst)
      (S.definableMap_scalarToRn1_iff.mpr (S.definable_comp hs J.definable_coord hScale))
  · have hbSmooth : ContDiffOn ℝ k base univ :=
      (D.contDiff_param.comp contDiff_prefix).contDiffOn
    have hl : ContDiffOn ℝ k level univ := (J.contDiff_param.comp contDiff_height).contDiffOn
    have hLift := (has.comp hbSmooth hBase).add ((hbs.comp hbSmooth hBase).mul hl)
    exact contDiffOn_univ.mp (contDiffOn_appendScalar hbSmooth hLift)
  · have hp : ContDiffOn ℝ k baseCoord V := contDiff_prefix.contDiffOn
    have ht : ContDiffOn ℝ k height V := contDiff_height.contDiffOn
    have hs := (ht.sub (has.comp hp hFst)).div (hbs.comp hp hFst)
      (fun _ hz => hb0 _ (hFst hz))
    exact contDiffOn_appendScalar (D.contDiffOn_coord.comp hp hFst)
      (J.contDiffOn_coord.comp hs hScale)
  · intro z
    apply (hBand (base z) (lift z)).mpr
    refine ⟨hBase (mem_univ z), ?_⟩
    have he := hScaleF z
    simp only [scale, F, height_append, prefix_append] at he
    rw [he]
    exact J.param_mem (height z)
  · intro z
    change Fin.append (D.coord (baseCoord (F z))) (scalarToRn1 (J.coord (scale (F z)))) = z
    have hBaseF : baseCoord (F z) = D.param (baseCoord z) := prefix_append _ _
    rw [hScaleF z, hBaseF, D.leftInverse_coord (baseCoord z)]
    change Fin.append (baseCoord z) (scalarToRn1 (J.coord (J.param (height z)))) = z
    rw [J.leftInverse_coord (height z), append_prefix_height]
  · intro z hz
    have hBaseEq : base (G z) = baseCoord z := by
      simp only [base, comp_apply, G, prefix_append]
      exact D.rightInvOn_coord (hFst hz)
    have hLevelEq : level (G z) = scale z := by
      simp only [level, comp_apply, G, height_append]
      exact J.rightInvOn_coord (hScale hz)
    unfold F lift
    rw [hBaseEq, hLevelEq]
    have hLift : a (baseCoord z) + b (baseCoord z) * scale z = height z := by
      change a (baseCoord z) + b (baseCoord z) *
        ((height z - a (baseCoord z)) / b (baseCoord z)) = height z
      rw [mul_comm, div_mul_cancel₀ _ (hb0 _ (hFst hz))]
      ring
    rw [hLift, append_prefix_height]

/-- Add an unconstrained height coordinate. -/
noncomputable def fullBand (D : DefinableSmoothDiffeomorphRn S k d U) :
    DefinableSmoothDiffeomorphRn S k (d + 1) (LeanOMIN.fullBand U) :=
  D.affineBand (SmoothIntervalChart.full S k)
    (S.definable_const U 0 D.definable_carrier) (S.definable_const U 1 D.definable_carrier)
    contDiffOn_const contDiffOn_const (fun _ _ => one_ne_zero)
    (S.definableFullBand D.definable_carrier) (fun _ _ => by simp)

/-- Add a height above a definable smooth lower endpoint. -/
noncomputable def halfInfiniteBand (D : DefinableSmoothDiffeomorphRn S k d U) {f : Rn d → ℝ}
    (hf : S.DefinableMap U f) (hfs : ContDiffOn ℝ k f U) :
    DefinableSmoothDiffeomorphRn S k (d + 1) (LeanOMIN.halfInfiniteBand U f) :=
  D.affineBand (SmoothIntervalChart.positive S k) hf (S.definable_const U 1 D.definable_carrier)
    hfs contDiffOn_const (fun _ _ => one_ne_zero) (S.definableHalfInfiniteBand hf)
    (fun _ _ => by simp only [fin_append_mem_halfInfiniteBand, div_one, mem_Ioi, sub_pos])

/-- Add a height below a definable smooth upper endpoint. -/
noncomputable def belowBand (D : DefinableSmoothDiffeomorphRn S k d U) {g : Rn d → ℝ}
    (hg : S.DefinableMap U g) (hgs : ContDiffOn ℝ k g U) :
    DefinableSmoothDiffeomorphRn S k (d + 1) (LeanOMIN.belowBand U g) :=
  D.affineBand (SmoothIntervalChart.positive S k) hg (S.definable_const U (-1) D.definable_carrier)
    hgs contDiffOn_const (fun _ _ => neg_ne_zero.mpr one_ne_zero) (S.definableBelowBand hg)
    (fun _ _ => by simp only [fin_append_mem_belowBand, div_neg, div_one, neg_sub, mem_Ioi, sub_pos])

/-- Add a height between two ordered definable smooth endpoints. -/
noncomputable def boundedBand (D : DefinableSmoothDiffeomorphRn S k d U) {f g : Rn d → ℝ}
    (hf : S.DefinableMap U f) (hg : S.DefinableMap U g)
    (hfs : ContDiffOn ℝ k f U) (hgs : ContDiffOn ℝ k g U) (hlt : ∀ x ∈ U, f x < g x) :
    DefinableSmoothDiffeomorphRn S k (d + 1) (LeanOMIN.boundedBand U f g) := by
  refine D.affineBand (SmoothIntervalChart.unit S k) hf (definableMap_sub hg hf)
    hfs (hgs.sub hfs) (fun x hx => (sub_pos.mpr (hlt x hx)).ne') (S.definableBoundedBand hf hg) ?_
  intro x t
  rw [fin_append_mem_boundedBand]
  refine and_congr_right fun hx => ?_
  have hden := sub_pos.mpr (hlt x hx)
  rw [mem_Ioo, div_pos_iff_of_pos_right hden, sub_pos, div_lt_one hden, sub_lt_sub_iff_right]

end DefinableSmoothDiffeomorphRn

namespace IsSmoothCylindricalCell

/-- A recursive free-coordinate chart domain of a smooth cylindrical cell
is definably smoothly diffeomorphic to its entire Euclidean space. -/
theorem exists_chart_with_normalization {S : OMinStructure} {k n : ℕ} {C : CellOf S.Definable n}
    (h : IsSmoothCylindricalCell S k C) :
    ∃ T : SmoothCellChart S k C.shape.dim C.carrier,
      Nonempty (DefinableSmoothDiffeomorphRn S k C.shape.dim T.domain) := by
  induction h with
  | zero =>
    exact ⟨SmoothCellChart.ofIsOpen S k S.definable_univ isOpen_univ,
      ⟨DefinableSmoothDiffeomorphRn.full S k 0⟩⟩
  | graph _ hf hs ih =>
    obtain ⟨T, E⟩ := ih
    exact ⟨T.graph hf (hs.inChart T), E⟩
  | boundedBand _ hf hg hfs hgs hlt ih =>
    obtain ⟨T, ⟨E⟩⟩ := ih
    refine ⟨T.boundedBand hf hg (hfs.inChart T) (hgs.inChart T) hlt, ?_⟩
    exact ⟨E.boundedBand (S.definable_comp T.definable_param hf T.bijOn_param.mapsTo)
      (S.definable_comp T.definable_param hg T.bijOn_param.mapsTo)
      (hfs.inChart T) (hgs.inChart T) (fun _ hx => hlt _ (T.bijOn_param.mapsTo hx))⟩
  | halfInfiniteBand _ hf hs ih =>
    obtain ⟨T, ⟨E⟩⟩ := ih
    exact ⟨T.halfInfiniteBand hf (hs.inChart T),
      ⟨E.halfInfiniteBand (S.definable_comp T.definable_param hf T.bijOn_param.mapsTo) (hs.inChart T)⟩⟩
  | belowBand _ hg hs ih =>
    obtain ⟨T, ⟨E⟩⟩ := ih
    exact ⟨T.belowBand hg (hs.inChart T),
      ⟨E.belowBand (S.definable_comp T.definable_param hg T.bijOn_param.mapsTo) (hs.inChart T)⟩⟩
  | fullBand _ ih =>
    obtain ⟨T, ⟨E⟩⟩ := ih
    exact ⟨T.fullBand, ⟨E.fullBand⟩⟩

/-- Every smooth cylindrical cell is definably smoothly diffeomorphic to
the whole Euclidean space of its intrinsic dimension. -/
theorem exists_definableSmoothDiffeomorphRn {S : OMinStructure} {k n : ℕ} {C : CellOf S.Definable n}
    (h : IsSmoothCylindricalCell S k C) :
    Nonempty (DefinableSmoothDiffeomorphRn S k C.shape.dim C.carrier) := by
  obtain ⟨T, ⟨E⟩⟩ := h.exists_chart_with_normalization
  exact ⟨E.throughChart T⟩

end IsSmoothCylindricalCell

end LeanOMIN
