import LeanOMIN.Chapter6.FiniteSmoothAtlas
import LeanOMIN.Chapter6.SmoothGluing
import LeanOMIN.Chapter3.FiniteDimensionUnion
import Mathlib.Data.Fintype.Option

open Set Function

namespace LeanOMIN

/-- Smoothness of a map in local free coordinates of an embedded manifold. -/
def ContDiffOnManifold (S : OMinStructure) (k d : ℕ) {n : ℕ} (A : Set (Rn n))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Rn n → E) : Prop :=
  ∀ (U : Set (Rn n)), IsOpen U → ∀ T : SmoothCellChart S k d (A ∩ U),
    ContDiffOn ℝ k (f ∘ T.param) T.domain

namespace ContDiffOnManifold

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Rn n → E}

theorem of_contDiffOn (hf : ContDiffOn ℝ k f A) : ContDiffOnManifold S k d A f :=
  fun _ _ T => hf.comp T.contDiffOn_param (T.bijOn_param.mapsTo.mono_right inter_subset_left)

/-- It suffices to check smoothness in one manifold chart at each point. -/
theorem of_locally
    (hf : ∀ x ∈ A, ∃ U : Set (Rn n), x ∈ U ∧ IsOpen U ∧
      ∃ T : SmoothCellChart S k d (A ∩ U), ContDiffOn ℝ k (f ∘ T.param) T.domain) :
    ContDiffOnManifold S k d A f := by
  intro U _ T
  apply contDiffOn_of_locally_contDiffOn
  intro z hz
  obtain ⟨V, hzV, hV, W, hW⟩ := hf (T.param z) (T.bijOn_param.mapsTo hz).1
  let O := T.domain ∩ T.param ⁻¹' V
  have hO : IsOpen O := T.contDiffOn_param.continuousOn.isOpen_inter_preimage T.isOpen_domain hV
  have hOdom : O ⊆ T.domain := inter_subset_left
  refine ⟨O, hO, ⟨hz, hzV⟩, ?_⟩
  rw [inter_eq_right.mpr hOdom]
  have hMap : MapsTo T.param O (A ∩ V) := fun y hy => ⟨(T.bijOn_param.mapsTo hy.1).1, hy.2⟩
  have hCoord := W.contDiff_coord.comp_contDiffOn (T.contDiffOn_param.mono hOdom)
  refine (hW.comp hCoord (W.coord_mapsTo.comp hMap)).congr ?_
  intro y hy
  change f (T.param y) = f (W.param (W.coord (T.param y)))
  rw [W.rightInvOn_coord (hMap hy)]

end ContDiffOnManifold

namespace IsDefinableSmoothManifold

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

/-- A definable intrinsically smooth vector map on a positive-order
manifold extends smoothly, to the same order, off its missing boundary. -/
theorem exists_definable_smooth_extension_vector (hM : IsDefinableSmoothManifold S k d A)
    (hk : 0 < k) {m : ℕ} {f : Rn n → Rn m}
    (hf : S.DefinableMap A f) (hfs : ContDiffOnManifold S k d A f) :
    ∃ g : Rn n → Rn m, S.DefinableMap univ g ∧
      ContDiffOn ℝ k g (closure A \ A)ᶜ ∧ EqOn g f A := by
  obtain ⟨ι, hFin, U, hU, hCover⟩ := hM.exists_finite_smooth_atlas hk
  letI : Fintype ι := hFin
  let T (i : ι) : SmoothCellChart S k d (A ∩ U i) := Classical.choice (hU i).2.2
  let W (i : ι) := U i ∩ (T i).coord ⁻¹' (T i).domain
  let P (i : ι) := (T i).param ∘ (T i).coord
  have hWDef (i : ι) : S.Definable (W i) := S.definable_inter (hU i).1
    (S.definable_preimage_coordinateEmbedding (T i).coordinates (T i).definable_domain)
  have hWOpen (i : ι) : IsOpen (W i) := (hU i).2.1.inter
    ((T i).isOpen_domain.preimage (T i).contDiff_coord.continuous)
  have hCoordMap (i : ι) : MapsTo (T i).coord (W i) (T i).domain := fun _ hx => hx.2
  have hP (i : ι) : MapsTo (P i) (W i) A :=
    ((T i).bijOn_param.mapsTo.mono_right inter_subset_left).comp (hCoordMap i)
  have hPDef (i : ι) : S.DefinableMap (W i) (P i) :=
    S.definable_comp ((T i).definable_coord (hWDef i)) (T i).definable_param (hCoordMap i)
  let V : Option ι → Set (Rn n) := fun i => i.elim (closure A)ᶜ W
  let g : Option ι → Rn n → Rn m := fun i => i.elim (fun _ => 0) (fun j => f ∘ P j)
  let D := (closure A \ A)ᶜ
  have hCl : S.Definable (closure A) := S.definableClosure hM.definable_carrier
  have hDDef : S.Definable D :=
    S.definable_compl (S.definable_inter hCl (S.definable_compl hM.definable_carrier))
  have hD : IsOpen D := hM.isLocallyClosed.isOpen_coborder
  have hAD : A ⊆ D := fun _ hx hy => hy.2 hx
  have hVDef (i : Option ι) : S.Definable (V i) := by
    cases i with
    | none => exact S.definable_compl hCl
    | some i => exact hWDef i
  have hV (i : Option ι) : IsOpen (V i) := by
    cases i with
    | none => exact isClosed_closure.isOpen_compl
    | some i => exact hWOpen i
  have hDUnion : D ⊆ ⋃ i, V i := by
    intro x hx
    by_cases hxA : x ∈ A
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hCover hxA)
      exact mem_iUnion.mpr ⟨some i, hxi, (T i).coord_mapsTo ⟨hxA, hxi⟩⟩
    · exact mem_iUnion.mpr ⟨none, fun hc => hx ⟨hc, hxA⟩⟩
  have hgDef (i : Option ι) : S.DefinableMap (V i) (g i) := by
    cases i with
    | none => exact S.definable_const _ 0 (hVDef none)
    | some i =>
      change S.DefinableMap (W i) (f ∘ P i)
      exact S.definable_comp (hPDef i) hf (hP i)
  have hgDiff (i : Option ι) : ContDiffOn ℝ k (g i) (V i) := by
    cases i with
    | none => exact contDiffOn_const
    | some i =>
      exact (hfs (U i) (hU i).2.1 (T i)).comp
        (T i).contDiff_coord.contDiffOn (hCoordMap i)
  have hgAgree (i : Option ι) : EqOn (g i) f (A ∩ V i) := by
    intro x hx
    cases i with
    | none => exact (hx.2 (subset_closure hx.1)).elim
    | some i =>
      change f ((T i).param ((T i).coord x)) = f x
      rw [(T i).rightInvOn_coord ⟨hx.1, hx.2.1⟩]
  obtain ⟨F, hFDef, hFDiff, hF⟩ := S.exists_definable_smooth_gluing k
    hDDef hD hAD hVDef hV hDUnion hgDef hgDiff hgAgree
  let G := piecewiseOn D F (fun _ => 0)
  have hGDef : S.DefinableMap univ G := by
    simpa only [union_compl_self] using S.definable_piecewise (A := D) (B := Dᶜ)
      disjoint_compl_right hDDef (S.definable_compl hDDef) hFDef
      (S.definable_const Dᶜ (0 : Rn m) (S.definable_compl hDDef))
  exact ⟨G, hGDef, hFDiff.congr (fun _ hx => piecewiseOn_of_mem hx),
    fun _ hx => (piecewiseOn_of_mem (hAD hx)).trans (hF hx)⟩

/-- A definable intrinsically smooth scalar map extends at full order
off the missing boundary of the manifold. -/
theorem exists_definable_smooth_extension (hM : IsDefinableSmoothManifold S k d A)
    (hk : 0 < k) {f : Rn n → ℝ} (hf : S.DefinableMap A f) (hfs : ContDiffOnManifold S k d A f) :
    ∃ g : Rn n → ℝ, S.DefinableMap univ g ∧
      ContDiffOn ℝ k g (closure A \ A)ᶜ ∧ EqOn g f A := by
  have hFs : ContDiffOnManifold S k d A (scalarToRn1 ∘ f) :=
    fun U hU T => contDiffOn_pi.mpr fun _ => hfs U hU T
  obtain ⟨g, hg, hgs, he⟩ := hM.exists_definable_smooth_extension_vector hk
    (S.definableMap_scalarToRn1_iff.mpr hf) hFs
  refine ⟨fun x => g x 0, S.definableMap_coordinate hg 0, contDiffOn_pi.mp hgs 0, ?_⟩
  exact fun x hx => congrArg (fun z : Rn 1 => z 0) (he hx)

/-- A definable intrinsically smooth scalar map on a closed manifold
has a globally definable smooth extension to the ambient space. -/
theorem exists_definable_smooth_extension_of_isClosed (hM : IsDefinableSmoothManifold S k d A)
    (hk : 0 < k) (hA : IsClosed A) {f : Rn n → ℝ}
    (hf : S.DefinableMap A f) (hfs : ContDiffOnManifold S k d A f) :
    ∃ g : Rn n → ℝ, S.DefinableMap univ g ∧ ContDiff ℝ k g ∧ EqOn g f A := by
  obtain ⟨g, hg, hgs, he⟩ := hM.exists_definable_smooth_extension hk hf hfs
  rw [hA.closure_eq, diff_self, compl_empty, contDiffOn_univ] at hgs
  exact ⟨g, hg, hgs, he⟩

end IsDefinableSmoothManifold

end LeanOMIN
