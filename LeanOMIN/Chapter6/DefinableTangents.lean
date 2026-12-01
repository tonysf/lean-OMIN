import LeanOMIN.Chapter3.DefinablePaths
import LeanOMIN.Chapter6.DefinableFDeriv
import LeanOMIN.Chapter6.IntrinsicDifferential

open Set Function

namespace LeanOMIN

private theorem definableMap_of_eqOn {S : OMinStructure} {α β : Type}
    [RnEncoding α] [RnEncoding β] {U : Set α} {f g : α → β}
    (hf : S.DefinableMap U f) (he : EqOn f g U) : S.DefinableMap U g := by
  have hg : rawGraph U f = rawGraph U g := by
    ext p
    change (p.1 ∈ U ∧ p.2 = f p.1) ↔ (p.1 ∈ U ∧ p.2 = g p.1)
    exact and_congr_right (fun hp => by rw [he hp])
  change S.Definable (encodeSet (α × β) (rawGraph U f)) at hf
  change S.Definable (encodeSet (α × β) (rawGraph U g))
  rwa [← hg]

/-- Joint evaluation of a definable scalar map's differential is definable on
an open definable domain where the map is differentiable. -/
theorem OMinStructure.definableMap_fderiv_scalar_apply_of_isOpen (S : OMinStructure) {d : ℕ}
    {U : Set (Rn d)} {f : Rn d → ℝ} (hU : S.Definable U) (hOpen : IsOpen U)
    (hf : S.DefinableMap U f) (hDiff : ∀ x ∈ U, DifferentiableAt ℝ f x) :
    S.DefinableMap (U ×ˢ (univ : Set (Rn d))) (fun p => fderiv ℝ f p.1 p.2) := by
  let D := U ×ˢ (univ : Set (Rn d))
  have hD : DefinableSetOf S.Definable D := S.definable_prod hU S.definable_univ
  have hfst : S.DefinableMap D Prod.fst :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb d) hD
  have hsnd : S.DefinableMap D Prod.snd :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb d) hD
  have hGrad : S.DefinableMap U (coordinateGradient f) :=
    S.definable_restrict (A := {x ∈ U | DifferentiableAt ℝ f x}) (fun x hx => ⟨hx, hDiff x hx⟩) hU
      (S.definableCoordinateGradient hU hOpen hf)
  have hDot := definableMap_dotProduct hD (S.definable_comp hfst hGrad (fun _ hp => hp.1)) hsnd
  simpa only [Function.comp_apply, ← coordinateLinearMap_eq_dotProduct, coordinateLinearMap_coordinateGradient]
    using hDot

/-- Joint evaluation of the Fréchet differential of a definable vector map is
definable on any open definable domain where the map is differentiable. -/
theorem OMinStructure.definableMap_fderiv_apply_of_isOpen (S : OMinStructure) {d n : ℕ}
    {U : Set (Rn d)} {f : Rn d → Rn n} (hU : S.Definable U) (hOpen : IsOpen U)
    (hf : S.DefinableMap U f) (hDiff : ∀ x ∈ U, DifferentiableAt ℝ f x) :
    S.DefinableMap (U ×ˢ (univ : Set (Rn d))) (fun p => fderiv ℝ f p.1 p.2) := by
  have hD : DefinableSetOf S.Definable (U ×ˢ (univ : Set (Rn d))) := S.definable_prod hU S.definable_univ
  apply OMinStructure.definableMap_of_coordinateRn hD
  intro i
  let proj : Rn n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let fi : Rn d → ℝ := fun x => f x i
  have hfi : S.DefinableMap U fi := S.definableMap_coordinate hf i
  have hHas (x : Rn d) (hx : x ∈ U) : HasFDerivAt fi (proj.comp (fderiv ℝ f x)) x :=
    proj.hasFDerivAt.comp x (hDiff x hx).hasFDerivAt
  have hDf := S.definableMap_fderiv_scalar_apply_of_isOpen hU hOpen hfi
    (fun x hx => (hHas x hx).differentiableAt)
  refine definableMap_of_eqOn hDf ?_
  intro p hp
  change fderiv ℝ fi p.1 p.2 = (fderiv ℝ f p.1 p.2) i
  rw [(hHas p.1 hp.1).fderiv]
  rfl

private theorem contDiffOn_fderiv_apply_of_isOpen {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k r d : ℕ} {U : Set (Rn d)} {f : Rn d → E}
    (hOpen : IsOpen U) (hf : ContDiffOn ℝ k f U) (hr : r + 1 ≤ k) :
    ContDiffOn ℝ r (fun p : Rn d × Rn d => fderiv ℝ f p.1 p.2) (U ×ˢ univ) := by
  have hr' : (r : WithTop ℕ∞) + 1 ≤ (k : WithTop ℕ∞) := by exact_mod_cast hr
  have hDeriv := hf.fderiv_of_isOpen hOpen hr'
  have hComp : ContDiffOn ℝ r (fun p : Rn d × Rn d => fderiv ℝ f p.1) (U ×ˢ univ) :=
    hDeriv.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  exact hComp.clm_apply contDiff_snd.contDiffOn

namespace SmoothCellChart

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

theorem definable_carrier (T : SmoothCellChart S k d A) : S.Definable A := by
  rw [← T.bijOn_param.image_eq]
  exact S.definable_image T.definable_param

theorem definableMap_paramDifferential (T : SmoothCellChart S k d A) (hk : 0 < k) :
    S.DefinableMap (T.domain ×ˢ (univ : Set (Rn d))) (fun p => fderiv ℝ T.param p.1 p.2) :=
  S.definableMap_fderiv_apply_of_isOpen T.definable_domain T.isOpen_domain T.definable_param
    (fun _ hz => (T.hasFDerivAt_param hk hz).differentiableAt)

theorem definableMap_paramDifferential_column (T : SmoothCellChart S k d A) (hk : 0 < k) (i : Fin d) :
    S.DefinableMap T.domain (fun z => fderiv ℝ T.param z (Pi.single i (1 : ℝ))) := by
  have hid : S.DefinableMap T.domain (fun z : Rn d => z) :=
    S.definableMap_coordinateEmbedding (Embedding.refl (Fin d)) T.definable_domain
  have hconst := S.definable_const T.domain (Pi.single i (1 : ℝ) : Rn d) T.definable_domain
  exact S.definable_comp (S.definableMap_prodMk hid hconst) (T.definableMap_paramDifferential hk)
    (fun _ hz => ⟨hz, mem_univ _⟩)

/-- Each column of the chart differential, evaluated at the coordinate of an
ambient point on the carrier, is a definable map. -/
theorem definableMap_differential_column (T : SmoothCellChart S k d A) (hk : 0 < k) (i : Fin d) :
    S.DefinableMap A (fun x => fderiv ℝ T.param (T.coord x) (Pi.single i (1 : ℝ))) :=
  S.definable_comp (T.definable_coord T.definable_carrier)
    (T.definableMap_paramDifferential_column hk i) T.coord_mapsTo

/-- The tangent bundle records the tangent vectors over every carrier point. -/
def tangentBundle (T : SmoothCellChart S k d A) : Set (Rn n × Rn n) :=
  {p | p.1 ∈ A ∧ p.2 ∈ T.tangentSpace p.1}

/-- The normal bundle records the vectors orthogonal to the tangent spaces. -/
def normalBundle (T : SmoothCellChart S k d A) : Set (Rn n × Rn n) :=
  {p | p.1 ∈ A ∧ ∀ w ∈ T.tangentSpace p.1, dotProduct p.2 w = 0}

/-- The tangent bundle parametrization sends a model point and a model vector
to the corresponding carrier point and tangent vector. -/
noncomputable def tangentParam (T : SmoothCellChart S k d A) (p : Rn d × Rn d) : Rn n × Rn n :=
  (T.param p.1, fderiv ℝ T.param p.1 p.2)

theorem tangentBundle_eq_image (T : SmoothCellChart S k d A) :
    T.tangentBundle = T.tangentParam '' (T.domain ×ˢ (univ : Set (Rn d))) := by
  ext p
  constructor
  · rintro ⟨hx, u, hu⟩
    exact ⟨(T.coord p.1, u), ⟨T.coord_mapsTo hx, mem_univ _⟩, Prod.ext (T.rightInvOn_coord hx) hu⟩
  · rintro ⟨⟨z, u⟩, hz, rfl⟩
    refine ⟨T.bijOn_param.mapsTo hz.1, u, ?_⟩
    change fderiv ℝ T.param (T.coord (T.param z)) u = fderiv ℝ T.param z u
    rw [show T.coord (T.param z) = z from T.leftInvOn_coord hz.1]

theorem definableMap_tangentParam (T : SmoothCellChart S k d A) (hk : 0 < k) :
    S.DefinableMap (T.domain ×ˢ (univ : Set (Rn d))) T.tangentParam := by
  let D := T.domain ×ˢ (univ : Set (Rn d))
  have hD : DefinableSetOf S.Definable D := S.definable_prod T.definable_domain S.definable_univ
  have hfst : S.DefinableMap D Prod.fst :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb d) hD
  exact S.definableMap_prodMk (S.definable_comp hfst T.definable_param (fun _ hz => hz.1))
    (T.definableMap_paramDifferential hk)

/-- The tangent bundle parametrization of a `C^k` chart is `C^r` for `r+1 ≤ k`. -/
theorem contDiffOn_tangentParam (T : SmoothCellChart S k d A) {r : ℕ} (hr : r + 1 ≤ k) :
    ContDiffOn ℝ r T.tangentParam (T.domain ×ˢ (univ : Set (Rn d))) := by
  have hr' : (r : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast Nat.le_of_succ_le hr
  have hBase : ContDiffOn ℝ r (fun p : Rn d × Rn d => T.param p.1) (T.domain ×ˢ univ) :=
    (T.contDiffOn_param.of_le hr').comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  exact hBase.prodMk (contDiffOn_fderiv_apply_of_isOpen T.isOpen_domain T.contDiffOn_param hr)

/-- The inverse coordinates of a tangent vector use the chart's free-coordinate
projection on both the base point and the vector. -/
def tangentCoord (T : SmoothCellChart S k d A) (p : Rn n × Rn n) : Rn d × Rn d :=
  (T.coord p.1, T.coord p.2)

theorem contDiff_tangentCoord (T : SmoothCellChart S k d A) (r : ℕ) : ContDiff ℝ r T.tangentCoord :=
  (T.coordLinearMap.contDiff.comp contDiff_fst).prodMk (T.coordLinearMap.contDiff.comp contDiff_snd)

theorem leftInvOn_tangentCoord (T : SmoothCellChart S k d A) (hk : 0 < k) :
    LeftInvOn T.tangentCoord T.tangentParam (T.domain ×ˢ (univ : Set (Rn d))) := by
  intro p hp
  exact Prod.ext (T.leftInvOn_coord hp.1) (T.coordLinearMap_leftInverse_fderiv_param hk hp.1 p.2)

theorem bijOn_tangentParam (T : SmoothCellChart S k d A) (hk : 0 < k) :
    BijOn T.tangentParam (T.domain ×ˢ (univ : Set (Rn d))) T.tangentBundle := by
  rw [T.tangentBundle_eq_image]
  exact (T.leftInvOn_tangentCoord hk).injOn.bijOn_image

theorem rightInvOn_tangentCoord (T : SmoothCellChart S k d A) (hk : 0 < k) :
    RightInvOn T.tangentCoord T.tangentParam T.tangentBundle := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := (T.bijOn_tangentParam hk).surjOn hp
  rw [T.leftInvOn_tangentCoord hk hq]

/-- The tangent bundle parametrization and its free-coordinate inverse give
a homeomorphism with the open model domain times its tangent space. -/
noncomputable def tangentHomeomorph (T : SmoothCellChart S k d A) (hk : 0 < k) :
    (T.domain ×ˢ (univ : Set (Rn d))) ≃ₜ T.tangentBundle where
  toFun p := ⟨T.tangentParam p, (T.bijOn_tangentParam hk).mapsTo p.property⟩
  invFun p := ⟨T.tangentCoord p, ⟨T.coord_mapsTo p.property.1, mem_univ _⟩⟩
  left_inv p := Subtype.ext (T.leftInvOn_tangentCoord hk p.property)
  right_inv p := Subtype.ext (T.rightInvOn_tangentCoord hk p.property)
  continuous_toFun :=
    (continuousOn_iff_continuous_restrict.mp (T.contDiffOn_tangentParam (r := 0) hk).continuousOn).subtype_mk _
  continuous_invFun := ((T.contDiff_tangentCoord 0).continuous.comp continuous_subtype_val).subtype_mk _

/-- The tangent bundle of a definably charted smooth carrier is definable. -/
theorem definable_tangentBundle (T : SmoothCellChart S k d A) (hk : 0 < k) :
    DefinableSetOf S.Definable T.tangentBundle := by
  rw [T.tangentBundle_eq_image]
  exact S.definable_image (T.definableMap_tangentParam hk)

theorem definableMap_tangentCoord (T : SmoothCellChart S k d A) (hk : 0 < k) :
    S.DefinableMap T.tangentBundle T.tangentCoord := by
  have hB := T.definable_tangentBundle hk
  have hx : S.DefinableMap T.tangentBundle (fun p => T.coord p.1) :=
    S.definableMap_coordinateEmbedding (T.coordinates.trans (Fin.castAddEmb n)) hB
  have hw : S.DefinableMap T.tangentBundle (fun p => T.coord p.2) :=
    S.definableMap_coordinateEmbedding (T.coordinates.trans (Fin.natAddEmb n)) hB
  exact S.definableMap_prodMk hx hw

/-- An intrinsic differential evaluated on a tangent vector, in free coordinates. -/
noncomputable def tangentDifferential (T : SmoothCellChart S k d A) (f : Rn n → ℝ)
    (p : Rn n × Rn n) : ℝ :=
  fderiv ℝ (f ∘ T.param) (T.coord p.1) (T.coord p.2)

/-- The differential is definable as a scalar map on the tangent bundle. -/
theorem definableMap_tangentDifferential (T : SmoothCellChart S k d A) (hk : 0 < k)
    {f : Rn n → ℝ} (hf : S.DefinableMap A f) (hs : ContDiffOn ℝ k (f ∘ T.param) T.domain) :
    S.DefinableMap T.tangentBundle (T.tangentDifferential f) := by
  have hDef := S.definable_comp T.definable_param hf T.bijOn_param.mapsTo
  have hk' : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hk)
  have hDiff (z : Rn d) (hz : z ∈ T.domain) : DifferentiableAt ℝ (f ∘ T.param) z :=
    (hs.contDiffAt (T.isOpen_domain.mem_nhds hz)).differentiableAt hk'
  exact S.definable_comp (T.definableMap_tangentCoord hk)
    (S.definableMap_fderiv_scalar_apply_of_isOpen T.definable_domain T.isOpen_domain hDef hDiff)
    (fun _ hp => ⟨T.coord_mapsTo hp.1, mem_univ _⟩)

/-- The bundle differential is `C^r` in the tangent bundle chart whenever
the function is `C^k` on the carrier and `r+1 ≤ k`. -/
theorem contDiffOn_tangentDifferential_comp_tangentParam (T : SmoothCellChart S k d A)
    {r : ℕ} (hr : r + 1 ≤ k) {f : Rn n → ℝ}
    (hs : ContDiffOn ℝ k (f ∘ T.param) T.domain) :
    ContDiffOn ℝ r (T.tangentDifferential f ∘ T.tangentParam)
      (T.domain ×ˢ (univ : Set (Rn d))) := by
  refine (contDiffOn_fderiv_apply_of_isOpen T.isOpen_domain hs hr).congr ?_
  intro q hq
  have hk : 0 < k := by omega
  have he := T.leftInvOn_tangentCoord hk hq
  exact congrArg (fun p : Rn d × Rn d => fderiv ℝ (f ∘ T.param) p.1 p.2) he

/-- The normal bundle is definable by absence of a tangent vector with a
nonzero coordinate pairing. -/
theorem definable_normalBundle (T : SmoothCellChart S k d A) (hk : 0 < k) :
    DefinableSetOf S.Definable T.normalBundle := by
  let P := Rn n × Rn n
  let Bad (p : P) (w : Rn n) := (p.1, w) ∈ T.tangentBundle ∧ dotProduct p.2 w ≠ (0 : ℝ)
  have hX : S.DefinableMap (univ : Set (P × Rn n)) (fun p => p.1.1) :=
    S.definableMap_coordinateEmbedding ((Fin.castAddEmb n).trans (Fin.castAddEmb n)) S.definable_univ
  have hV : S.DefinableMap (univ : Set (P × Rn n)) (fun p => p.1.2) :=
    S.definableMap_coordinateEmbedding ((Fin.natAddEmb n).trans (Fin.castAddEmb n)) S.definable_univ
  have hW : S.DefinableMap (univ : Set (P × Rn n)) Prod.snd :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb (n + n)) S.definable_univ
  have hT := S.definable_preimageOn (S.definableMap_prodMk hX hW) (T.definable_tangentBundle hk)
  have hDot := OMinStructure.definableMap_dotProduct (A := (univ : Set (P × Rn n))) S.definable_univ hV hW
  have hZero := S.definable_const (univ : Set (P × Rn n)) (0 : ℝ) S.definable_univ
  have hBad : DefinableSetOf S.Definable {p : P × Rn n | Bad p.1 p.2} := by
    simpa only [Bad, mem_univ, true_and, mem_inter_iff, mem_setOf_eq, mem_compl_iff] using
      S.definable_inter hT (S.definable_compl (S.definable_eq_of_definableMaps hDot hZero))
  have hExists := S.definable_existsLast (P := Bad) hBad
  have hCarrier : DefinableSetOf S.Definable (A ×ˢ (univ : Set (Rn n))) :=
    S.definable_prod T.definable_carrier S.definable_univ
  have he : T.normalBundle = (A ×ˢ (univ : Set (Rn n))) ∩ {p | ∃ w, Bad p w}ᶜ := by
    ext p
    change (p.1 ∈ A ∧ ∀ w ∈ T.tangentSpace p.1, dotProduct p.2 w = 0) ↔
      (p.1 ∈ A ∧ True) ∧ ¬ ∃ w, (p.1 ∈ A ∧ w ∈ T.tangentSpace p.1) ∧ dotProduct p.2 w ≠ 0
    simp only [and_true, not_exists, not_and, not_not]
    exact and_congr_right (fun hp => by simp [hp])
  rw [he]
  exact S.definable_inter hCarrier (S.definable_compl hExists)

theorem tangentBundle_eq (T : SmoothCellChart S k d A) {l e : ℕ}
    (V : SmoothCellChart S l e A) (hk : 0 < k) (hl : 0 < l) : T.tangentBundle = V.tangentBundle := by
  ext p
  change (p.1 ∈ A ∧ p.2 ∈ T.tangentSpace p.1) ↔ (p.1 ∈ A ∧ p.2 ∈ V.tangentSpace p.1)
  exact and_congr_right (fun hp => by rw [T.tangentSpace_eq V hk hl hp])

theorem normalBundle_eq (T : SmoothCellChart S k d A) {l e : ℕ}
    (V : SmoothCellChart S l e A) (hk : 0 < k) (hl : 0 < l) : T.normalBundle = V.normalBundle := by
  ext p
  change (p.1 ∈ A ∧ ∀ w ∈ T.tangentSpace p.1, dotProduct p.2 w = 0) ↔
    (p.1 ∈ A ∧ ∀ w ∈ V.tangentSpace p.1, dotProduct p.2 w = 0)
  exact and_congr_right (fun hp => by rw [T.tangentSpace_eq V hk hl hp])

/-- Every intrinsic differential at a carrier point admits an ambient vector
representative, obtained by composing with the free-coordinate projection. -/
theorem exists_representsDifferential (T : SmoothCellChart S k d A) (hk : 0 < k)
    {f : Rn n → ℝ} {x : Rn n} (hx : x ∈ A)
    (hf : DifferentiableAt ℝ (f ∘ T.param) (T.coord x)) : ∃ v, T.RepresentsDifferential f x v := by
  let Df := fderiv ℝ (f ∘ T.param) (T.coord x)
  let Dp := fderiv ℝ T.param (T.coord x)
  let L := Df.comp T.coordLinearMap
  let v : Rn n := fun i => L (Pi.single i (1 : ℝ))
  refine ⟨v, ?_⟩
  have hL : coordinateLinearMap v = L := coordinateLinearMap_reconstruct L
  have he : (coordinateLinearMap v).comp Dp = Df := by
    rw [hL]
    ext w
    exact congrArg Df (T.coordLinearMap_leftInverse_fderiv_param hk (T.coord_mapsTo hx) w)
  change HasFDerivAt (f ∘ T.param) ((coordinateLinearMap v).comp Dp) (T.coord x)
  rw [he]
  exact hf.hasFDerivAt

theorem tangentDifferential_eq_dotProduct (T : SmoothCellChart S k d A) (hk : 0 < k)
    {f : Rn n → ℝ} {p : Rn n × Rn n} (hp : p ∈ T.tangentBundle) {v : Rn n}
    (hRep : T.RepresentsDifferential f p.1 v) : T.tangentDifferential f p = dotProduct v p.2 := by
  rcases p with ⟨x, y⟩
  change T.RepresentsDifferential f x v at hRep
  change x ∈ A ∧ y ∈ T.tangentSpace x at hp
  rcases hp with ⟨hx, w, rfl⟩
  have hw : T.coord (fderiv ℝ T.param (T.coord x) w) = w :=
    T.coordLinearMap_leftInverse_fderiv_param hk (T.coord_mapsTo hx) w
  change fderiv ℝ (f ∘ T.param) (T.coord x) (T.coord (fderiv ℝ T.param (T.coord x) w)) =
    dotProduct v (fderiv ℝ T.param (T.coord x) w)
  rw [hw]
  exact ((T.representsDifferential_iff_dotProduct).mp hRep).2 w

/-- The bundle differential is independent of the chart on the carrier. -/
theorem tangentDifferential_eq (T : SmoothCellChart S k d A) {l e : ℕ}
    (V : SmoothCellChart S l e A) (hk : 0 < k) (hl : 0 < l) {f : Rn n → ℝ}
    {p : Rn n × Rn n} (hp : p ∈ T.tangentBundle)
    (hf : DifferentiableAt ℝ (f ∘ T.param) (T.coord p.1)) :
    T.tangentDifferential f p = V.tangentDifferential f p := by
  obtain ⟨v, hRep⟩ := T.exists_representsDifferential hk hp.1 hf
  have hp' : p ∈ V.tangentBundle := T.tangentBundle_eq V hk hl ▸ hp
  exact (T.tangentDifferential_eq_dotProduct hk hp hRep).trans
    (V.tangentDifferential_eq_dotProduct hl hp' (hRep.restrict V hk hl Subset.rfl hp.1)).symm

end SmoothCellChart

namespace IsSmoothCylindricalCell

variable {S : OMinStructure} {k n : ℕ} {C : CellOf S.Definable n}

/-- The tangent bundle of a smooth cylindrical cell is definable. -/
theorem definable_tangentBundle (hC : IsSmoothCylindricalCell S k C) (hk : 0 < k) :
    DefinableSetOf S.Definable {p : Rn n × Rn n | p.1 ∈ C.carrier ∧ p.2 ∈ hC.tangentSpace p.1} :=
  (Classical.choice hC.exists_chart).definable_tangentBundle hk

/-- The normal bundle of a smooth cylindrical cell is definable. -/
theorem definable_normalBundle (hC : IsSmoothCylindricalCell S k C) (hk : 0 < k) :
    DefinableSetOf S.Definable
      {p : Rn n × Rn n | p.1 ∈ C.carrier ∧ ∀ w ∈ hC.tangentSpace p.1, dotProduct p.2 w = 0} :=
  (Classical.choice hC.exists_chart).definable_normalBundle hk

end IsSmoothCylindricalCell

end LeanOMIN
