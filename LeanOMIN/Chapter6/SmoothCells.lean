import LeanOMIN.Chapter2.MultiCoordinateSplit
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Function

namespace LeanOMIN

private theorem contDiff_coordinateEmbedding {d n k : ℕ} (e : Fin d ↪ Fin n) :
    ContDiff ℝ k (fun x : Rn n => x ∘ e) :=
  contDiff_pi.mpr fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) (e i)).contDiff

private theorem contDiffOn_append {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m n : ℕ} {U : Set X} {f : X → Rn m} {g : X → Rn n}
    (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g U) :
    ContDiffOn ℝ k (fun x => Fin.append (f x) (g x)) U := by
  apply contDiffOn_pi.mpr
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa only [Fin.append_left] using contDiffOn_pi.mp hf j
  · intro j
    simpa only [Fin.append_right] using contDiffOn_pi.mp hg j

/-- A definable smooth chart whose inverse is the projection onto its free
coordinates. The domain is open in the Euclidean space of the intrinsic dimension. -/
structure SmoothCellChart (S : OMinStructure) (k d : ℕ) {n : ℕ} (A : Set (Rn n)) where
  coordinates : Fin d ↪ Fin n
  domain : Set (Rn d)
  definable_domain : S.Definable domain
  isOpen_domain : IsOpen domain
  param : Rn d → Rn n
  definable_param : S.DefinableMap domain param
  contDiffOn_param : ContDiffOn ℝ k param domain
  bijOn_param : BijOn param domain A
  leftInvOn_coord : LeftInvOn (fun x => x ∘ coordinates) param domain

namespace SmoothCellChart

variable {S : OMinStructure} {k d e m n : ℕ}
  {A : Set (Rn n)} {B : Set (Rn m)}

/-- The chart's inverse on its carrier extends to a coordinate projection on
the entire ambient space. -/
def coord (T : SmoothCellChart S k d A) (x : Rn n) : Rn d :=
  x ∘ T.coordinates

theorem contDiff_coord (T : SmoothCellChart S k d A) : ContDiff ℝ k T.coord :=
  contDiff_coordinateEmbedding T.coordinates

theorem definable_coord (T : SmoothCellChart S k d A) {U : Set (Rn n)} (hU : S.Definable U) :
    S.DefinableMap U T.coord :=
  S.definableMap_coordinateEmbedding T.coordinates hU

theorem coord_mapsTo (T : SmoothCellChart S k d A) : MapsTo T.coord A T.domain := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := T.bijOn_param.surjOn hx
  rw [show T.coord (T.param z) = z from T.leftInvOn_coord hz]
  exact hz

theorem rightInvOn_coord (T : SmoothCellChart S k d A) : RightInvOn T.coord T.param A := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := T.bijOn_param.surjOn hx
  rw [show T.coord (T.param z) = z from T.leftInvOn_coord hz]

/-- The parametrization and coordinate projection give the underlying homeomorphism. -/
def homeomorph (T : SmoothCellChart S k d A) : T.domain ≃ₜ A where
  toFun x := ⟨T.param x, T.bijOn_param.mapsTo x.property⟩
  invFun x := ⟨T.coord x, T.coord_mapsTo x.property⟩
  left_inv x := Subtype.ext (T.leftInvOn_coord x.property)
  right_inv x := Subtype.ext (T.rightInvOn_coord x.property)
  continuous_toFun :=
    (continuousOn_iff_continuous_restrict.mp T.contDiffOn_param.continuousOn).subtype_mk _
  continuous_invFun := (T.contDiff_coord.continuous.comp continuous_subtype_val).subtype_mk _

/-- The composition of charts whose inner carrier lies in the outer chart's
domain is a chart of the corresponding image. -/
def comp (T : SmoothCellChart S k d A) {U : Set (Rn d)}
    (V : SmoothCellChart S k e U) (hU : U ⊆ T.domain) :
    SmoothCellChart S k e (T.param '' U) where
  coordinates := V.coordinates.trans T.coordinates
  domain := V.domain
  definable_domain := V.definable_domain
  isOpen_domain := V.isOpen_domain
  param := T.param ∘ V.param
  definable_param := S.definable_comp V.definable_param T.definable_param
    (V.bijOn_param.mapsTo.mono_right hU)
  contDiffOn_param := T.contDiffOn_param.comp V.contDiffOn_param (V.bijOn_param.mapsTo.mono_right hU)
  bijOn_param := by
    refine ⟨fun x hx => ⟨V.param x, V.bijOn_param.mapsTo hx, rfl⟩, ?_, ?_⟩
    · exact (T.bijOn_param.injOn.mono hU).comp V.bijOn_param.injOn V.bijOn_param.mapsTo
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := V.bijOn_param.surjOn hy
      exact ⟨x, hx, rfl⟩
  leftInvOn_coord := by
    intro x hx
    change V.coord (T.coord (T.param (V.param x))) = x
    rw [show T.coord (T.param (V.param x)) = V.param x from
      T.leftInvOn_coord (hU (V.bijOn_param.mapsTo hx))]
    exact V.leftInvOn_coord hx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smoothness in a chart restricts to any smoothly charted subset of its
carrier, even when the intrinsic dimensions differ. -/
theorem contDiffOn_comp_of_subset (T : SmoothCellChart S k d A)
    {U : Set (Rn n)} (V : SmoothCellChart S k e U) (hU : U ⊆ A) {f : Rn n → E}
    (hf : ContDiffOn ℝ k (f ∘ T.param) T.domain) : ContDiffOn ℝ k (f ∘ V.param) V.domain := by
  have hMap : MapsTo V.param V.domain A := V.bijOn_param.mapsTo.mono_right hU
  refine (hf.comp (T.contDiff_coord.comp_contDiffOn V.contDiffOn_param)
    (T.coord_mapsTo.comp hMap)).congr ?_
  intro z hz
  change f (V.param z) = f (T.param (T.coord (V.param z)))
  rw [T.rightInvOn_coord (hMap hz)]

theorem contDiffOn_comp_iff (T : SmoothCellChart S k d A) (V : SmoothCellChart S k e A)
    {f : Rn n → E} :
    ContDiffOn ℝ k (f ∘ T.param) T.domain ↔ ContDiffOn ℝ k (f ∘ V.param) V.domain :=
  ⟨T.contDiffOn_comp_of_subset V Subset.rfl, V.contDiffOn_comp_of_subset T Subset.rfl⟩

/-- The identity is a smooth chart of an open definable set in its ambient dimension. -/
def ofIsOpen (S : OMinStructure) (k : ℕ) (hA : S.Definable A) (ho : IsOpen A) :
    SmoothCellChart S k n A where
  coordinates := Embedding.refl _
  domain := A
  definable_domain := hA
  isOpen_domain := ho
  param := id
  definable_param := S.definableMap_coordinateEmbedding (Embedding.refl (Fin n)) hA
  contDiffOn_param := contDiffOn_id
  bijOn_param := bijOn_id A
  leftInvOn_coord := fun _ _ => rfl

/-- A smooth graph keeps the free coordinates of its base cell. -/
def graph (T : SmoothCellChart S k d A) {f : Rn n → Rn 1} (hf : S.DefinableMap A f)
    (hs : ContDiffOn ℝ k (f ∘ T.param) T.domain) : SmoothCellChart S k d (graphCell A f) where
  coordinates := T.coordinates.trans (Fin.castAddEmb 1)
  domain := T.domain
  definable_domain := T.definable_domain
  isOpen_domain := T.isOpen_domain
  param := fun x => Fin.append (T.param x) (f (T.param x))
  definable_param := definableMap_append T.definable_param
    (S.definable_comp T.definable_param hf T.bijOn_param.mapsTo)
  contDiffOn_param := contDiffOn_append T.contDiffOn_param hs
  bijOn_param := by
    refine ⟨fun x hx => fin_append_mem_graphCell.mpr ⟨T.bijOn_param.mapsTo hx, rfl⟩, ?_, ?_⟩
    · intro x hx y hy he
      apply T.bijOn_param.injOn hx hy
      simpa only [splitAtEquiv_fin_append] using congrArg (fun z => (splitAtEquiv n 1 z).1) he
    · intro z hz
      obtain ⟨⟨y, t⟩, rfl⟩ := (splitAtEquiv n 1).symm.surjective z
      rw [splitAtEquiv_symm_apply, fin_append_mem_graphCell] at hz
      obtain ⟨x, hx, he⟩ := T.bijOn_param.surjOn hz.1
      exact ⟨x, hx, by simp only [splitAtEquiv_symm_apply, he, hz.2]⟩
  leftInvOn_coord := by
    intro x hx
    have he : Fin.append (T.param x) (f (T.param x)) ∘ T.coordinates.trans (Fin.castAddEmb 1) =
        T.coord (T.param x) := by
      funext i
      exact Fin.append_left _ _ (T.coordinates i)
    exact he.trans (T.leftInvOn_coord hx)

private def bandCoordinates (p : Fin d ↪ Fin n) : Fin (d + 1) ↪ Fin (n + 1) :=
  finSumFinEquiv.symm.toEmbedding.trans ((p.sumMap (Embedding.refl (Fin 1))).trans finSumFinEquiv.toEmbedding)

private theorem append_comp_bandCoordinates (p : Fin d ↪ Fin n) (x : Rn n) (t : Rn 1) :
    Fin.append x t ∘ bandCoordinates p = Fin.append (x ∘ p) t := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    change (Fin.append x t) (finSumFinEquiv (p.sumMap (Embedding.refl (Fin 1))
      (finSumFinEquiv.symm (Fin.castAdd 1 j)))) = _
    simp
  · intro j
    change (Fin.append x t) (finSumFinEquiv (p.sumMap (Embedding.refl (Fin 1))
      (finSumFinEquiv.symm (Fin.natAdd d j)))) = _
    simp

private theorem append_split {m n : ℕ} (z : Rn (m + n)) :
    Fin.append (splitAtEquiv m n z).1 (splitAtEquiv m n z).2 = z := by
  rw [← splitAtEquiv_symm_apply]
  exact (splitAtEquiv m n).symm_apply_apply z

/-- A band adds its height to the free coordinates of the base. -/
private def liftBand (T : SmoothCellChart S k d A) {U : Set (Rn (d + 1))} {V : Set (Rn (n + 1))}
    (P : Rn n → Rn 1 → Prop) (hUdef : S.Definable U) (hUopen : IsOpen U)
    (hU : ∀ x t, Fin.append x t ∈ U ↔ x ∈ T.domain ∧ P (T.param x) t)
    (hV : ∀ x t, Fin.append x t ∈ V ↔ x ∈ A ∧ P x t) : SmoothCellChart S k (d + 1) V := by
  let base : Rn (d + 1) → Rn d := fun z => (splitAtEquiv d 1 z).1
  let height : Rn (d + 1) → Rn 1 := fun z => (splitAtEquiv d 1 z).2
  let param := fun z => Fin.append (T.param (base z)) (height z)
  have hBase (z : Rn (d + 1)) (hz : z ∈ U) : base z ∈ T.domain ∧ P (T.param (base z)) (height z) :=
    (hU _ _).mp ((append_split z).symm ▸ hz)
  have hMap : MapsTo base U T.domain := fun z hz => (hBase z hz).1
  have hLeft : LeftInvOn (fun z => z ∘ bandCoordinates T.coordinates) param U := by
    intro z hz
    change Fin.append (T.param (base z)) (height z) ∘ bandCoordinates T.coordinates = z
    rw [append_comp_bandCoordinates, show T.param (base z) ∘ T.coordinates = base z from
      T.leftInvOn_coord (hMap hz)]
    exact append_split z
  refine
    { coordinates := bandCoordinates T.coordinates
      domain := U
      definable_domain := hUdef
      isOpen_domain := hUopen
      param := param
      definable_param := ?_
      contDiffOn_param := ?_
      bijOn_param := ⟨?_, hLeft.injOn, ?_⟩
      leftInvOn_coord := hLeft }
  · have hbase : S.DefinableMap U base := S.definableMap_coordinateEmbedding (Fin.castAddEmb 1) hUdef
    have hheight : S.DefinableMap U height := S.definableMap_coordinateEmbedding (Fin.natAddEmb d) hUdef
    exact definableMap_append (S.definable_comp hbase T.definable_param hMap) hheight
  · have hbase : ContDiff ℝ k base := contDiff_coordinateEmbedding (Fin.castAddEmb 1)
    have hheight : ContDiff ℝ k height := contDiff_coordinateEmbedding (Fin.natAddEmb d)
    exact contDiffOn_append (T.contDiffOn_param.comp hbase.contDiffOn hMap) hheight.contDiffOn
  · intro z hz
    exact (hV _ _).mpr ⟨T.bijOn_param.mapsTo (hMap hz), (hBase z hz).2⟩
  · intro z hz
    obtain ⟨⟨x, t⟩, rfl⟩ := (splitAtEquiv n 1).symm.surjective z
    rw [splitAtEquiv_symm_apply, hV] at hz
    obtain ⟨u, hu, he⟩ := T.bijOn_param.surjOn hz.1
    exact ⟨Fin.append u t, (hU _ _).mpr ⟨hu, he.symm ▸ hz.2⟩,
      by simp only [param, base, height, splitAtEquiv_fin_append, splitAtEquiv_symm_apply, he]⟩

/-- A smooth chart on the base induces a smooth chart on a bounded band. -/
def boundedBand (T : SmoothCellChart S k d A) {f g : Rn n → ℝ}
    (hf : S.DefinableMap A f) (hg : S.DefinableMap A g)
    (hfs : ContDiffOn ℝ k (f ∘ T.param) T.domain) (hgs : ContDiffOn ℝ k (g ∘ T.param) T.domain)
    (hlt : ∀ x ∈ A, f x < g x) : SmoothCellChart S k (d + 1) (LeanOMIN.boundedBand A f g) := by
  have hf' := S.definable_comp T.definable_param hf T.bijOn_param.mapsTo
  have hg' := S.definable_comp T.definable_param hg T.bijOn_param.mapsTo
  have hlt' (x : Rn d) (hx : x ∈ T.domain) : (f ∘ T.param) x < (g ∘ T.param) x :=
    hlt _ (T.bijOn_param.mapsTo hx)
  refine T.liftBand (fun x t => f x < rn1ToScalar t ∧ rn1ToScalar t < g x)
    (S.definableBoundedBand hf' hg')
    ((isOpen_boundedBand_iff hfs.continuousOn hgs.continuousOn hlt').mpr T.isOpen_domain) ?_ ?_
  · intro x t
    simpa only [scalarToRn1_rn1ToScalar, Function.comp_apply] using
      fin_append_mem_boundedBand (A := T.domain) (f := f ∘ T.param) (g := g ∘ T.param) (x := x) (t := rn1ToScalar t)
  · intro x t
    simpa only [scalarToRn1_rn1ToScalar] using
      fin_append_mem_boundedBand (A := A) (f := f) (g := g) (x := x) (t := rn1ToScalar t)

/-- A smooth chart on the base induces a smooth chart on a band above a section. -/
def halfInfiniteBand (T : SmoothCellChart S k d A) {f : Rn n → ℝ}
    (hf : S.DefinableMap A f) (hfs : ContDiffOn ℝ k (f ∘ T.param) T.domain) :
    SmoothCellChart S k (d + 1) (LeanOMIN.halfInfiniteBand A f) := by
  have hf' := S.definable_comp T.definable_param hf T.bijOn_param.mapsTo
  refine T.liftBand (fun x t => f x < rn1ToScalar t) (S.definableHalfInfiniteBand hf')
    ((isOpen_halfInfiniteBand_iff hfs.continuousOn).mpr T.isOpen_domain) ?_ ?_
  · intro x t
    simpa only [scalarToRn1_rn1ToScalar, Function.comp_apply] using
      fin_append_mem_halfInfiniteBand (A := T.domain) (f := f ∘ T.param) (x := x) (t := rn1ToScalar t)
  · intro x t
    simpa only [scalarToRn1_rn1ToScalar] using
      fin_append_mem_halfInfiniteBand (A := A) (f := f) (x := x) (t := rn1ToScalar t)

/-- A smooth chart on the base induces a smooth chart on a band below a section. -/
def belowBand (T : SmoothCellChart S k d A) {g : Rn n → ℝ}
    (hg : S.DefinableMap A g) (hgs : ContDiffOn ℝ k (g ∘ T.param) T.domain) :
    SmoothCellChart S k (d + 1) (LeanOMIN.belowBand A g) := by
  have hg' := S.definable_comp T.definable_param hg T.bijOn_param.mapsTo
  refine T.liftBand (fun x t => rn1ToScalar t < g x) (S.definableBelowBand hg')
    ((isOpen_belowBand_iff hgs.continuousOn).mpr T.isOpen_domain) ?_ ?_
  · intro x t
    simpa only [scalarToRn1_rn1ToScalar, Function.comp_apply] using
      fin_append_mem_belowBand (A := T.domain) (g := g ∘ T.param) (x := x) (t := rn1ToScalar t)
  · intro x t
    simpa only [scalarToRn1_rn1ToScalar] using
      fin_append_mem_belowBand (A := A) (g := g) (x := x) (t := rn1ToScalar t)

/-- A smooth chart on the base induces a smooth chart on its product with the line. -/
def fullBand (T : SmoothCellChart S k d A) : SmoothCellChart S k (d + 1) (LeanOMIN.fullBand A) :=
  T.liftBand (fun _ _ => True) (S.definableFullBand T.definable_domain)
    (isOpen_fullBand_iff.mpr T.isOpen_domain) (by intro x t; simp) (by intro x t; simp)

end SmoothCellChart

/-- Smoothness measured in intrinsic coordinates of a cell. -/
def ContDiffOnCell (S : OMinStructure) (k : ℕ) {n : ℕ} (C : CellOf S.Definable n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Rn n → E) : Prop :=
  ∃ T : SmoothCellChart S k C.shape.dim C.carrier, ContDiffOn ℝ k (f ∘ T.param) T.domain

namespace ContDiffOnCell

variable {S : OMinStructure} {k m n : ℕ} {C : CellOf S.Definable n}
  {D : CellOf S.Definable m} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : Rn n → E}

theorem inChart (hf : ContDiffOnCell S k C f) {d : ℕ} (T : SmoothCellChart S k d C.carrier) :
    ContDiffOn ℝ k (f ∘ T.param) T.domain := by
  obtain ⟨V, hV⟩ := hf
  exact (V.contDiffOn_comp_iff T).mp hV

theorem of_contDiffOn (T : SmoothCellChart S k C.shape.dim C.carrier)
    (hf : ContDiffOn ℝ k f C.carrier) : ContDiffOnCell S k C f :=
  ⟨T, hf.comp T.contDiffOn_param T.bijOn_param.mapsTo⟩

theorem continuousOn (hf : ContDiffOnCell S k C f) : ContinuousOn f C.carrier := by
  obtain ⟨T, hT⟩ := hf
  refine (hT.continuousOn.comp T.contDiff_coord.continuous.continuousOn T.coord_mapsTo).congr ?_
  intro x hx
  change f x = f (T.param (T.coord x))
  rw [T.rightInvOn_coord hx]

theorem congr (hf : ContDiffOnCell S k C f) (h : EqOn g f C.carrier) : ContDiffOnCell S k C g := by
  obtain ⟨T, hT⟩ := hf
  exact ⟨T, hT.congr fun x hx => h (T.bijOn_param.mapsTo hx)⟩

theorem mono {D : CellOf S.Definable n} (hf : ContDiffOnCell S k C f)
    (T : SmoothCellChart S k D.shape.dim D.carrier) (hDC : D.carrier ⊆ C.carrier) :
    ContDiffOnCell S k D f := by
  obtain ⟨V, hV⟩ := hf
  exact ⟨T, V.contDiffOn_comp_of_subset T hDC hV⟩

theorem comp {φ : Rn m → Rn n} (hf : ContDiffOnCell S k C f)
    (hφ : ContDiffOnCell S k D φ) (hMap : MapsTo φ D.carrier C.carrier) :
    ContDiffOnCell S k D (f ∘ φ) := by
  obtain ⟨T, hT⟩ := hf
  obtain ⟨V, hV⟩ := hφ
  have h' := hMap.comp V.bijOn_param.mapsTo
  refine ⟨V, (hT.comp (T.contDiff_coord.comp_contDiffOn hV) (T.coord_mapsTo.comp h')).congr ?_⟩
  intro z hz
  exact congrArg f (T.rightInvOn_coord (hMap (V.bijOn_param.mapsTo hz))).symm

/-- A function smooth in an intrinsic coordinate chart extends smoothly to
an open ambient neighborhood of the charted carrier. -/
theorem exists_contDiffOn_extension (hf : ContDiffOnCell S k C f) :
    ∃ U : Set (Rn n), C.carrier ⊆ U ∧ IsOpen U ∧ S.Definable U ∧
      ∃ g : Rn n → E, ContDiffOn ℝ k g U ∧ EqOn g f C.carrier := by
  obtain ⟨T, hT⟩ := hf
  let U := T.coord ⁻¹' T.domain
  refine ⟨U, T.coord_mapsTo, T.isOpen_domain.preimage T.contDiff_coord.continuous,
    S.definable_preimage_coordinateEmbedding T.coordinates T.definable_domain,
    (f ∘ T.param) ∘ T.coord, hT.comp T.contDiff_coord.contDiffOn (fun _ hx => hx), ?_⟩
  intro x hx
  change f (T.param (T.coord x)) = f x
  rw [T.rightInvOn_coord hx]

theorem scalarToRn1 {f : Rn n → ℝ} (hf : ContDiffOnCell S k C f) :
    ContDiffOnCell S k C (LeanOMIN.scalarToRn1 ∘ f) := by
  obtain ⟨T, hT⟩ := hf
  exact ⟨T, contDiffOn_pi.mpr fun _ => hT⟩

theorem rn1ToScalar {f : Rn n → Rn 1} (hf : ContDiffOnCell S k C f) :
    ContDiffOnCell S k C (LeanOMIN.rn1ToScalar ∘ f) := by
  obtain ⟨T, hT⟩ := hf
  exact ⟨T, contDiffOn_pi.mp hT 0⟩

theorem of_isOpen (hC : IsCylindricalCell S C) (hOpen : IsOpen C.carrier)
    (hf : ContDiffOn ℝ k f C.carrier) : ContDiffOnCell S k C f := by
  unfold ContDiffOnCell
  rw [hC.isOpen_iff_dimension_eq.mp hOpen]
  exact ⟨SmoothCellChart.ofIsOpen S k C.definable hOpen, hf⟩

end ContDiffOnCell

/-- A recursive cylindrical cell whose defining sections are smooth in the
intrinsic coordinates of the preceding cell. -/
inductive IsSmoothCylindricalCell (S : OMinStructure) (k : ℕ) :
    {n : ℕ} → CellOf S.Definable n → Prop
  | zero : IsSmoothCylindricalCell S k (CellOf.zero S)
  | graph {m : ℕ} {base : CellOf S.Definable m} (hbase : IsSmoothCylindricalCell S k base)
      {f : Rn m → Rn 1} (hf : S.DefinableMap base.carrier f) (hs : ContDiffOnCell S k base f) :
      IsSmoothCylindricalCell S k (base.graph hf hs.continuousOn)
  | boundedBand {m : ℕ} {base : CellOf S.Definable m} (hbase : IsSmoothCylindricalCell S k base)
      {f g : Rn m → ℝ} (hf : S.DefinableMap base.carrier f) (hg : S.DefinableMap base.carrier g)
      (hfs : ContDiffOnCell S k base f) (hgs : ContDiffOnCell S k base g)
      (hlt : ∀ x ∈ base.carrier, f x < g x) :
      IsSmoothCylindricalCell S k (base.boundedBand hf hg hfs.continuousOn hgs.continuousOn hlt)
  | halfInfiniteBand {m : ℕ} {base : CellOf S.Definable m} (hbase : IsSmoothCylindricalCell S k base)
      {f : Rn m → ℝ} (hf : S.DefinableMap base.carrier f) (hs : ContDiffOnCell S k base f) :
      IsSmoothCylindricalCell S k (base.halfInfiniteBand hf hs.continuousOn)
  | belowBand {m : ℕ} {base : CellOf S.Definable m} (hbase : IsSmoothCylindricalCell S k base)
      {g : Rn m → ℝ} (hg : S.DefinableMap base.carrier g) (hs : ContDiffOnCell S k base g) :
      IsSmoothCylindricalCell S k (base.belowBand hg hs.continuousOn)
  | fullBand {m : ℕ} {base : CellOf S.Definable m} (hbase : IsSmoothCylindricalCell S k base) :
      IsSmoothCylindricalCell S k base.fullBand

namespace IsSmoothCylindricalCell

variable {S : OMinStructure} {k n : ℕ} {C : CellOf S.Definable n}

theorem toCylindrical (h : IsSmoothCylindricalCell S k C) : IsCylindricalCell S C := by
  induction h with
  | zero => exact .zero
  | graph _ hf hs ih => exact .graph ih hf hs.continuousOn
  | boundedBand _ hf hg hfs hgs hlt ih => exact .boundedBand ih hf hg hfs.continuousOn hgs.continuousOn hlt
  | halfInfiniteBand _ hf hs ih => exact .halfInfiniteBand ih hf hs.continuousOn
  | belowBand _ hg hs ih => exact .belowBand ih hg hs.continuousOn
  | fullBand _ ih => exact .fullBand ih

/-- Every smooth cylindrical cell has a definable smooth chart in its
intrinsic dimension. -/
theorem exists_chart (h : IsSmoothCylindricalCell S k C) :
    Nonempty (SmoothCellChart S k C.shape.dim C.carrier) := by
  induction h with
  | zero => exact ⟨SmoothCellChart.ofIsOpen S k S.definable_univ isOpen_univ⟩
  | graph _ hf hs ih =>
    obtain ⟨T⟩ := ih
    exact ⟨T.graph hf (hs.inChart T)⟩
  | boundedBand _ hf hg hfs hgs hlt ih =>
    obtain ⟨T⟩ := ih
    exact ⟨T.boundedBand hf hg (hfs.inChart T) (hgs.inChart T) hlt⟩
  | halfInfiniteBand _ hf hs ih =>
    obtain ⟨T⟩ := ih
    exact ⟨T.halfInfiniteBand hf (hs.inChart T)⟩
  | belowBand _ hg hs ih =>
    obtain ⟨T⟩ := ih
    exact ⟨T.belowBand hg (hs.inChart T)⟩
  | fullBand _ ih =>
    obtain ⟨T⟩ := ih
    exact ⟨T.fullBand⟩

/-- Every function on a zero-dimensional smooth cell is smooth there. -/
theorem contDiffOnCell_of_dim_zero (h : IsSmoothCylindricalCell S k C) (hdim : C.shape.dim = 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Rn n → E) :
    ContDiffOnCell S k C f := by
  obtain ⟨T⟩ := h.exists_chart
  let z : Rn C.shape.dim := 0
  refine ⟨T, (contDiffOn_const (c := f (T.param z))).congr ?_⟩
  intro x _
  have hxz : x = z := funext fun i => (Fin.cast hdim i).elim0
  exact congrArg (f ∘ T.param) hxz

end IsSmoothCylindricalCell

end LeanOMIN
