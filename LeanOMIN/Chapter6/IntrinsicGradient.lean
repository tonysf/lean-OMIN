import LeanOMIN.Chapter6.NormalAddition

open Set Function

namespace LeanOMIN.SmoothCellChart

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

/-- The tangent projection is characterized by its tangent value and normal residual. -/
def IsTangentProjection (T : SmoothCellChart S k d A) (x v w : Rn n) : Prop :=
  w ∈ T.tangentSpace x ∧ (x, v - w) ∈ T.normalBundle

theorem isTangentProjection_unique (T : SmoothCellChart S k d A) {x v u w : Rn n}
    (hu : T.IsTangentProjection x v u) (hw : T.IsTangentProjection x v w) : u = w := by
  have hMem := (T.tangentSpace x).sub_mem hu.1 hw.1
  have hOrthU := hu.2.2 (u - w) hMem
  have hOrthW := hw.2.2 (u - w) hMem
  have hZero : dotProduct (u - w) (u - w) = 0 := by
    calc
      dotProduct (u - w) (u - w) = dotProduct ((v - w) - (v - u)) (u - w) := by
        congr 1
        abel
      _ = 0 := by rw [sub_dotProduct, hOrthW, hOrthU, sub_zero]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hZero)

private theorem isTangentProjection_normalSumInverse (T : SmoothCellChart S k d A) (hk : 0 < k)
    {x : Rn n} (hx : x ∈ A) (v : Rn n) :
    T.IsTangentProjection x v
      (fderiv ℝ T.param (T.coord x) (((T.normalSumLinearMap (T.coord x)).inverse v).1)) := by
  let z := T.coord x
  have hz : z ∈ T.domain := T.coord_mapsTo hx
  let e := T.normalSumLinearEquiv hk hz
  let p := e.symm v
  let w := fderiv ℝ T.param z p.1
  have hInv : (T.normalSumLinearMap z).inverse = (e.symm : Rn n →L[ℝ] (Rn d × T.normalModel)) :=
    ContinuousLinearMap.inverse_equiv e
  have h : w + T.normalFrame z p.2 = v := e.apply_symm_apply v
  have hDiff : v - w = T.normalFrame z p.2 := by rw [← h, add_sub_cancel_left]
  change T.IsTangentProjection x v (fderiv ℝ T.param z (((T.normalSumLinearMap z).inverse v).1))
  rw [hInv]
  refine ⟨⟨p.1, rfl⟩, hx, ?_⟩
  rintro _ ⟨u, rfl⟩
  change dotProduct (v - w) (fderiv ℝ T.param z u) = 0
  rw [hDiff]
  exact T.dotProduct_normalFrame_fderiv hk hz p.2 u

theorem exists_isTangentProjection (T : SmoothCellChart S k d A) (hk : 0 < k)
    {x : Rn n} (hx : x ∈ A) (v : Rn n) : ∃ w, T.IsTangentProjection x v w :=
  ⟨_, T.isTangentProjection_normalSumInverse hk hx v⟩

/-- Euclidean orthogonal projection onto the tangent space at a carrier point. -/
noncomputable def tangentProjection (T : SmoothCellChart S k d A) (x v : Rn n) : Rn n := by
  classical
  exact if h : ∃ w, T.IsTangentProjection x v w then h.choose else 0

theorem isTangentProjection_tangentProjection (T : SmoothCellChart S k d A) (hk : 0 < k)
    {x : Rn n} (hx : x ∈ A) (v : Rn n) : T.IsTangentProjection x v (T.tangentProjection x v) := by
  classical
  simpa only [tangentProjection, dif_pos (T.exists_isTangentProjection hk hx v)] using
    (T.exists_isTangentProjection hk hx v).choose_spec

theorem eq_tangentProjection_of_isTangentProjection (T : SmoothCellChart S k d A) (hk : 0 < k)
    {x v w : Rn n} (hx : x ∈ A) (hw : T.IsTangentProjection x v w) :
    w = T.tangentProjection x v :=
  T.isTangentProjection_unique hw (T.isTangentProjection_tangentProjection hk hx v)

theorem tangentProjection_mem_tangentSpace (T : SmoothCellChart S k d A) (hk : 0 < k)
    {x : Rn n} (hx : x ∈ A) (v : Rn n) : T.tangentProjection x v ∈ T.tangentSpace x :=
  (T.isTangentProjection_tangentProjection hk hx v).1

theorem dotProduct_tangentProjection (T : SmoothCellChart S k d A) (hk : 0 < k)
    {x : Rn n} (hx : x ∈ A) (v : Rn n) {w : Rn n} (hw : w ∈ T.tangentSpace x) :
    dotProduct (T.tangentProjection x v) w = dotProduct v w := by
  have h := (T.isTangentProjection_tangentProjection hk hx v).2.2 w hw
  rwa [sub_dotProduct, sub_eq_zero, eq_comm] at h

theorem tangentProjection_eq (T : SmoothCellChart S k d A) {l e : ℕ}
    (V : SmoothCellChart S l e A) (hk : 0 < k) (hl : 0 < l)
    {x : Rn n} (hx : x ∈ A) (v : Rn n) : T.tangentProjection x v = V.tangentProjection x v := by
  apply V.eq_tangentProjection_of_isTangentProjection hl hx
  unfold IsTangentProjection
  rw [← T.tangentSpace_eq V hk hl hx, ← T.normalBundle_eq V hk hl]
  exact T.isTangentProjection_tangentProjection hk hx v

theorem definableMap_tangentProjection (T : SmoothCellChart S k d A) (hk : 0 < k) :
    S.DefinableMap (A ×ˢ (univ : Set (Rn n))) (fun p => T.tangentProjection p.1 p.2) := by
  let X := (Rn n × Rn n) × Rn n
  have hX : DefinableSetOf S.Definable (univ : Set X) := S.definable_univ
  have hx : S.DefinableMap (univ : Set X) (fun p => p.1.1) :=
    S.definableMap_coordinateEmbedding ((Fin.castAddEmb n).trans (Fin.castAddEmb n)) hX
  have hv : S.DefinableMap (univ : Set X) (fun p => p.1.2) :=
    S.definableMap_coordinateEmbedding ((Fin.natAddEmb n).trans (Fin.castAddEmb n)) hX
  have hw : S.DefinableMap (univ : Set X) (fun p => p.2) :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb (n + n)) hX
  have hDiff : S.DefinableMap (univ : Set X) (fun p => p.1.2 - p.2) := by
    apply OMinStructure.definableMap_of_coordinateRn hX
    exact fun i => OMinStructure.definableMap_sub (S.definableMap_coordinate hv i)
      (S.definableMap_coordinate hw i)
  have hTan := S.definable_preimageOn (S.definableMap_prodMk hx hw) (T.definable_tangentBundle hk)
  have hNor := S.definable_preimageOn (S.definableMap_prodMk hx hDiff) (T.definable_normalBundle hk)
  change S.Definable (encodeSet X (rawGraph (A ×ˢ univ) _))
  convert S.definable_inter hTan hNor using 1
  ext z
  let p := (RnEncoding.equiv (α := X)).symm z
  change (p.1 ∈ A ×ˢ univ ∧ p.2 = T.tangentProjection p.1.1 p.1.2) ↔
    (p ∈ univ ∧ (p.1.1, p.2) ∈ T.tangentBundle) ∧ (p ∈ univ ∧ (p.1.1, p.1.2 - p.2) ∈ T.normalBundle)
  simp only [mem_prod, mem_univ, and_true, true_and]
  constructor
  · rintro ⟨hp, he⟩
    have h := T.isTangentProjection_tangentProjection hk hp p.1.2
    rw [← he] at h
    exact ⟨⟨hp, h.1⟩, h.2⟩
  · rintro ⟨⟨hp, hTan⟩, hNor⟩
    exact ⟨hp, T.eq_tangentProjection_of_isTangentProjection hk hp ⟨hTan, hNor⟩⟩

private def differentialExtension (T : SmoothCellChart S k d A) (f : Rn n → ℝ) : Rn n → ℝ :=
  (f ∘ T.param) ∘ T.coord

private theorem representsDifferential_coordinateGradient_extension (T : SmoothCellChart S k d A)
    (hk : 0 < k) {f : Rn n → ℝ} {x : Rn n} (hx : x ∈ A)
    (hf : DifferentiableAt ℝ (f ∘ T.param) (T.coord x)) :
    T.RepresentsDifferential f x (coordinateGradient (T.differentialExtension f) x) := by
  have hF := hf.hasFDerivAt.comp x (T.hasFDerivAt_coord x)
  change HasFDerivAt (T.differentialExtension f)
    ((fderiv ℝ (f ∘ T.param) (T.coord x)).comp T.coordLinearMap) x at hF
  unfold RepresentsDifferential
  rw [coordinateLinearMap_coordinateGradient, hF.fderiv]
  refine hf.hasFDerivAt.congr_fderiv ?_
  ext w
  exact congrArg (fderiv ℝ (f ∘ T.param) (T.coord x))
    (T.coordLinearMap_leftInverse_fderiv_param hk (T.coord_mapsTo hx) w).symm

/-- The intrinsic gradient is the tangent vector that represents the differential. -/
noncomputable def intrinsicGradient (T : SmoothCellChart S k d A) (f : Rn n → ℝ) (x : Rn n) : Rn n :=
  T.tangentProjection x (coordinateGradient (T.differentialExtension f) x)

theorem representsDifferential_tangentProjection_iff (T : SmoothCellChart S k d A) (hk : 0 < k)
    {f : Rn n → ℝ} {x : Rn n} (hx : x ∈ A) (v : Rn n) :
    T.RepresentsDifferential f x (T.tangentProjection x v) ↔ T.RepresentsDifferential f x v := by
  rw [T.representsDifferential_iff_dotProduct, T.representsDifferential_iff_dotProduct]
  refine and_congr_right (fun _ => forall_congr' fun u => ?_)
  rw [T.dotProduct_tangentProjection hk hx v (show fderiv ℝ T.param (T.coord x) u ∈
    T.tangentSpace x from ⟨u, rfl⟩)]

theorem intrinsicGradient_mem_tangentSpace (T : SmoothCellChart S k d A) (hk : 0 < k)
    {f : Rn n → ℝ} {x : Rn n} (hx : x ∈ A) : T.intrinsicGradient f x ∈ T.tangentSpace x :=
  T.tangentProjection_mem_tangentSpace hk hx _

theorem representsDifferential_intrinsicGradient (T : SmoothCellChart S k d A) (hk : 0 < k)
    {f : Rn n → ℝ} {x : Rn n} (hx : x ∈ A) (hf : DifferentiableAt ℝ (f ∘ T.param) (T.coord x)) :
    T.RepresentsDifferential f x (T.intrinsicGradient f x) :=
  (T.representsDifferential_tangentProjection_iff hk hx _).2
    (T.representsDifferential_coordinateGradient_extension hk hx hf)

theorem eq_of_tangent_representsDifferential (T : SmoothCellChart S k d A)
    {f : Rn n → ℝ} {x v w : Rn n} (hvTan : v ∈ T.tangentSpace x) (hwTan : w ∈ T.tangentSpace x)
    (hv : T.RepresentsDifferential f x v) (hw : T.RepresentsDifferential f x w) : v = w := by
  obtain ⟨u, hu⟩ := (T.tangentSpace x).sub_mem hvTan hwTan
  have he : fderiv ℝ T.param (T.coord x) u = v - w := hu
  have hPair := ((T.representsDifferential_iff_dotProduct).1 hv).2 u
  have hPair' := ((T.representsDifferential_iff_dotProduct).1 hw).2 u
  rw [he] at hPair hPair'
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  rw [sub_dotProduct, ← hPair, ← hPair', sub_self]

/-- The intrinsic gradient is the unique tangent representative of the differential. -/
theorem existsUnique_tangent_representsDifferential (T : SmoothCellChart S k d A) (hk : 0 < k)
    {f : Rn n → ℝ} {x : Rn n} (hx : x ∈ A) (hf : DifferentiableAt ℝ (f ∘ T.param) (T.coord x)) :
    ∃! v, v ∈ T.tangentSpace x ∧ T.RepresentsDifferential f x v :=
  ⟨T.intrinsicGradient f x, ⟨T.intrinsicGradient_mem_tangentSpace hk hx,
    T.representsDifferential_intrinsicGradient hk hx hf⟩,
    fun _ h => T.eq_of_tangent_representsDifferential h.1 (T.intrinsicGradient_mem_tangentSpace hk hx)
      h.2 (T.representsDifferential_intrinsicGradient hk hx hf)⟩

/-- An ambient vector represents the intrinsic differential exactly when its
Euclidean tangent projection equals the intrinsic gradient. -/
theorem representsDifferential_iff_tangentProjection_eq_intrinsicGradient (T : SmoothCellChart S k d A)
    (hk : 0 < k) {f : Rn n → ℝ} {x v : Rn n} (hx : x ∈ A)
    (hf : DifferentiableAt ℝ (f ∘ T.param) (T.coord x)) :
    T.RepresentsDifferential f x v ↔ T.tangentProjection x v = T.intrinsicGradient f x := by
  rw [← T.representsDifferential_tangentProjection_iff hk hx v]
  constructor
  · intro h
    exact T.eq_of_tangent_representsDifferential (T.tangentProjection_mem_tangentSpace hk hx v)
      (T.intrinsicGradient_mem_tangentSpace hk hx) h (T.representsDifferential_intrinsicGradient hk hx hf)
  · intro h
    rw [h]
    exact T.representsDifferential_intrinsicGradient hk hx hf

theorem intrinsicGradient_eq (T : SmoothCellChart S k d A) {l e : ℕ}
    (V : SmoothCellChart S l e A) (hk : 0 < k) (hl : 0 < l)
    {f : Rn n → ℝ} {x : Rn n} (hx : x ∈ A)
    (hf : DifferentiableAt ℝ (f ∘ T.param) (T.coord x)) :
    T.intrinsicGradient f x = V.intrinsicGradient f x := by
  have hRep := (T.representsDifferential_iff V hk hl hx).1
    (T.representsDifferential_intrinsicGradient hk hx hf)
  have hTan : T.intrinsicGradient f x ∈ V.tangentSpace x :=
    T.tangentSpace_eq V hk hl hx ▸ T.intrinsicGradient_mem_tangentSpace hk hx
  have hDiff := ((V.representsDifferential_iff_dotProduct).1 hRep).1
  exact V.eq_of_tangent_representsDifferential hTan (V.intrinsicGradient_mem_tangentSpace hl hx)
    hRep (V.representsDifferential_intrinsicGradient hl hx hDiff)

theorem definableMap_intrinsicGradient (T : SmoothCellChart S k d A) (hk : 0 < k)
    {f : Rn n → ℝ} (hf : S.DefinableMap A f)
    (hDiff : ∀ z ∈ T.domain, DifferentiableAt ℝ (f ∘ T.param) z) :
    S.DefinableMap A (T.intrinsicGradient f) := by
  let U := T.coord ⁻¹' T.domain
  have hU : S.Definable U := S.definable_preimage_coordinateEmbedding T.coordinates T.definable_domain
  have hUOpen : IsOpen U := T.isOpen_domain.preimage T.contDiff_coord.continuous
  have hExt : S.DefinableMap U (T.differentialExtension f) :=
    S.definable_comp (T.definable_coord hU)
      (S.definable_comp T.definable_param hf T.bijOn_param.mapsTo) (fun _ hx => hx)
  have hExtDiff : ∀ x ∈ U, DifferentiableAt ℝ (T.differentialExtension f) x :=
    fun x hx => (hDiff _ hx).comp x (T.hasFDerivAt_coord x).differentiableAt
  have hA := T.definable_carrier
  have hG : S.DefinableMap A (coordinateGradient (T.differentialExtension f)) :=
    S.definable_restrict (A := {x ∈ U | DifferentiableAt ℝ (T.differentialExtension f) x})
      (fun x hx => ⟨T.coord_mapsTo hx, hExtDiff x (T.coord_mapsTo hx)⟩) hA
      (S.definableCoordinateGradient hU hUOpen hExt)
  have hId : S.DefinableMap A id := S.definableMap_coordinateEmbedding (Embedding.refl (Fin n)) hA
  exact S.definable_comp (S.definableMap_prodMk hId hG) (T.definableMap_tangentProjection hk)
    (fun _ hx => ⟨hx, mem_univ _⟩)

private theorem contDiffOn_normalSumLinearMap (T : SmoothCellChart S k d A) {r : ℕ}
    (hr : r + 1 ≤ k) : ContDiffOn ℝ r T.normalSumLinearMap T.domain := by
  have hr' : (r : WithTop ℕ∞) + 1 ≤ (k : WithTop ℕ∞) := by exact_mod_cast hr
  have hD := T.contDiffOn_param.fderiv_of_isOpen T.isOpen_domain hr'
  exact (hD.clm_comp contDiffOn_const).add
    ((T.contDiffOn_normalFrame hr).clm_comp contDiffOn_const)

/-- In the chart, the tangent projection depends `C^r`-smoothly on the
base point and the projected vector when `r + 1 ≤ k`. -/
theorem contDiffOn_tangentProjection_comp_param (T : SmoothCellChart S k d A) {r : ℕ}
    (hr : r + 1 ≤ k) :
    ContDiffOn ℝ r (fun p : Rn d × Rn n => T.tangentProjection (T.param p.1) p.2)
      (T.domain ×ˢ univ) := by
  have hk : 0 < k := by omega
  let E := Rn d × T.normalModel
  let L (z : Rn d) : Rn n →L[ℝ] E := (T.normalSumLinearMap z).inverse
  have hL : ContDiffOn ℝ r L T.domain := by
    intro z hz
    have h := contDiffAt_map_inverse (n := (r : WithTop ℕ∞)) (T.normalSumLinearEquiv hk hz)
    exact h.comp_contDiffWithinAt z (T.contDiffOn_normalSumLinearMap hr z hz)
  let F (z : Rn d) : Rn n →L[ℝ] Rn n :=
    (fderiv ℝ T.param z).comp ((ContinuousLinearMap.fst ℝ (Rn d) T.normalModel).comp (L z))
  have hMap : ContDiffOn ℝ r F T.domain := by
    have hr' : (r : WithTop ℕ∞) + 1 ≤ (k : WithTop ℕ∞) := by exact_mod_cast hr
    exact (T.contDiffOn_param.fderiv_of_isOpen T.isOpen_domain hr').clm_comp
      (contDiffOn_const.clm_comp hL)
  have hF : ContDiffOn ℝ r (fun p : Rn d × Rn n => F p.1 p.2) (T.domain ×ˢ univ) :=
    (hMap.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)).clm_apply contDiff_snd.contDiffOn
  refine hF.congr ?_
  rintro ⟨z, v⟩ h
  have hz : z ∈ T.domain := h.1
  have hx : T.param z ∈ A := T.bijOn_param.mapsTo hz
  have he := T.eq_tangentProjection_of_isTangentProjection hk hx
    (T.isTangentProjection_normalSumInverse hk hx v)
  change T.tangentProjection (T.param z) v = F z v
  change fderiv ℝ T.param (T.coord (T.param z)) ((L (T.coord (T.param z)) v).1) =
    T.tangentProjection (T.param z) v at he
  have hCoord : T.coord (T.param z) = z := T.leftInvOn_coord hz
  rw [hCoord] at he
  exact he.symm

/-- The intrinsic gradient of an intrinsically `C^k` scalar function is
`C^r` in the chart when `r + 1 ≤ k`. -/
theorem contDiffOn_intrinsicGradient_comp_param (T : SmoothCellChart S k d A) {r : ℕ}
    (hr : r + 1 ≤ k) {f : Rn n → ℝ} (hf : ContDiffOn ℝ k (f ∘ T.param) T.domain) :
    ContDiffOn ℝ r (T.intrinsicGradient f ∘ T.param) T.domain := by
  let U := T.coord ⁻¹' T.domain
  have hU : IsOpen U := T.isOpen_domain.preimage T.contDiff_coord.continuous
  have hF : ContDiffOn ℝ k (T.differentialExtension f) U :=
    hf.comp T.contDiff_coord.contDiffOn (fun _ hx => hx)
  have hr' : (r : WithTop ℕ∞) + 1 ≤ (k : WithTop ℕ∞) := by exact_mod_cast hr
  have hrk : (r : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast Nat.le_of_succ_le hr
  have hG : ContDiffOn ℝ r (coordinateGradient (T.differentialExtension f)) U := by
    apply contDiffOn_pi.mpr
    intro i
    exact (hF.fderiv_of_isOpen hU hr').clm_apply contDiffOn_const
  have hGP := hG.comp (T.contDiffOn_param.of_le hrk) (T.coord_mapsTo.comp T.bijOn_param.mapsTo)
  exact (T.contDiffOn_tangentProjection_comp_param hr).comp (contDiffOn_id.prodMk hGP)
    (fun _ hz => ⟨hz, mem_univ _⟩)

end LeanOMIN.SmoothCellChart
