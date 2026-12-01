import LeanOMIN.Chapter6.NormalRegularity
import LeanOMIN.Chapter6.TubularInjectivity

open Filter Function Set
open scoped Topology

namespace LeanOMIN

private theorem isOpen_image_contDiffOn_invFunOn_of_local {n r : ℕ} {V : Set (Rn n)}
    {f : Rn n → Rn n} (hV : IsOpen V) (hInj : InjOn f V)
    (hLocal : ∀ p ∈ V, ∃ e : OpenPartialHomeomorph (Rn n) (Rn n), (e : Rn n → Rn n) = f ∧
      p ∈ e.source ∧ ContDiffAt ℝ r e.symm (f p)) :
    IsOpen (f '' V) ∧ ContDiffOn ℝ r (invFunOn f V) (f '' V) := by
  have hAt (p : Rn n) (hp : p ∈ V) : f '' V ∈ 𝓝 (f p) ∧ ContDiffAt ℝ r (invFunOn f V) (f p) := by
    obtain ⟨e, he, hpSource, hDiff⟩ := hLocal p hp
    let W := e '' (V ∩ e.source)
    have hW : IsOpen W := e.isOpen_image_of_subset_source (hV.inter e.open_source) inter_subset_right
    have hpW : f p ∈ W := ⟨p, ⟨hp, hpSource⟩, congrFun he p⟩
    have hSub : W ⊆ f '' V := by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨q, hq.1, (congrFun he q).symm⟩
    refine ⟨mem_of_superset (hW.mem_nhds hpW) hSub, hDiff.congr_of_eventuallyEq ?_⟩
    filter_upwards [hW.mem_nhds hpW] with y hy
    obtain ⟨q, hq, rfl⟩ := hy
    rw [e.left_inv hq.2, congrFun he q]
    exact hInj.leftInvOn_invFunOn hq.1
  refine ⟨isOpen_iff_mem_nhds.mpr ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hAt p hp).1
  · rintro _ ⟨p, hp, rfl⟩
    exact (hAt p hp).2.contDiffWithinAt

/-- Normal addition has a definable `C^r` inverse on a definable open
neighborhood of a smoothly charted carrier, for positive `r` with `r+1 ≤ k`.
The source is relatively open in the normal bundle and contains the zero section. -/
theorem SmoothCellChart.exists_definable_tubularNeighborhood {S : OMinStructure}
    {k d n : ℕ} {A : Set (Rn n)} (T : SmoothCellChart S k d A)
    {r : ℕ} (hrPos : 0 < r) (hr : r + 1 ≤ k) :
    ∃ W : Set (Rn n × Rn n), DefinableSetOf S.Definable W ∧ IsOpen W ∧
      (∀ x ∈ A, (x, 0) ∈ T.normalBundle ∩ W) ∧
      ∃ Ω : Set (Rn n), S.Definable Ω ∧ IsOpen Ω ∧ A ⊆ Ω ∧
        ∃ g : Rn n → Rn n × Rn n, S.DefinableMap Ω g ∧ ContDiffOn ℝ r g Ω ∧
          MapsTo g Ω (T.normalBundle ∩ W) ∧
          BijOn (fun p : Rn n × Rn n => p.1 + p.2) (T.normalBundle ∩ W) Ω ∧
          InvOn g (fun p : Rn n × Rn n => p.1 + p.2) (T.normalBundle ∩ W) Ω := by
  have hk : 1 < k := by omega
  have hkPos : 0 < k := by omega
  obtain ⟨W₀, hW₀Def, hW₀Open, hW₀Zero, hW₀Inj⟩ := T.exists_definable_open_normalTube_injOn hk
  let W := W₀ ∩ T.normalFlatCoord ⁻¹' T.normalFlatRegular
  let U := T.normalBundle ∩ W
  have hRegDef := T.definable_normalFlatRegular hk
  have hRegOpen := T.isOpen_normalFlatRegular hk
  have hRegSub : T.normalFlatRegular ⊆ T.normalFlatDomain := fun _ hz => hz.1
  have hWPre : DefinableSetOf S.Definable (T.normalFlatCoord ⁻¹' T.normalFlatRegular) := by
    simpa only [mem_univ, true_and] using
      S.definable_preimageOn (B := T.normalFlatRegular) T.definableMap_normalFlatCoord hRegDef
  have hWDef : DefinableSetOf S.Definable W := S.definable_inter hW₀Def hWPre
  have hWOpen : IsOpen W := hW₀Open.inter (hRegOpen.preimage T.normalFlatCoord.continuous)
  have hZero (x : Rn n) (hx : x ∈ A) : (x, 0) ∈ U :=
    ⟨(hW₀Zero x hx).1, (hW₀Zero x hx).2, T.normalFlatCoord_zero_mem_regular hk hx⟩
  let V := T.normalFlatRegular ∩ T.normalFlatParam ⁻¹' W₀
  have hVDom : V ⊆ T.normalFlatDomain := fun _ hz => hRegSub hz.1
  have hVOpen : IsOpen V :=
    ((T.contDiffOn_normalFlatParam hr).continuousOn.mono hRegSub).isOpen_inter_preimage hRegOpen hW₀Open
  have hParamReg := S.definable_restrict hRegSub hRegDef (T.definableMap_normalFlatParam hkPos)
  have hVDef : S.Definable V := S.definable_preimageOn hParamReg hW₀Def
  have hParamMap : MapsTo T.normalFlatParam V U := by
    intro p hp
    refine ⟨T.normalFlatParam_mapsTo hkPos (hVDom hp), hp.2, ?_⟩
    change T.normalFlatCoord (T.normalFlatParam p) ∈ T.normalFlatRegular
    rw [T.leftInvOn_normalFlatCoord (hVDom hp)]
    exact hp.1
  have hCoordMap : MapsTo T.normalFlatCoord U V := by
    intro p hp
    refine ⟨hp.2.2, ?_⟩
    change T.normalFlatParam (T.normalFlatCoord p) ∈ W₀
    rw [T.rightInvOn_normalFlatCoord hkPos hp.1]
    exact hp.2.1
  let F := T.normalFlatAdd
  have hInj : InjOn F V := by
    intro p hp q hq hEq
    have he := hW₀Inj ⟨(hParamMap hp).1, hp.2⟩ ⟨(hParamMap hq).1, hq.2⟩ hEq
    have hCoord := congrArg T.normalFlatCoord he
    rwa [T.leftInvOn_normalFlatCoord (hVDom hp), T.leftInvOn_normalFlatCoord (hVDom hq)] at hCoord
  let Ω := F '' V
  have hFDef : S.DefinableMap V F := S.definable_restrict hVDom hVDef (T.definableMap_normalFlatAdd hkPos)
  have hΩDef : S.Definable Ω := S.definable_image hFDef
  have hLocal (p : Rn n) (hp : p ∈ V) :
      ∃ e : OpenPartialHomeomorph (Rn n) (Rn n), (e : Rn n → Rn n) = F ∧
        p ∈ e.source ∧ ContDiffAt ℝ r e.symm (F p) := by
    obtain ⟨e, he, hSource, _, hDiff⟩ := T.exists_localNormalFlatAddHomeomorph hrPos hr hp.1
    exact ⟨e, he, hSource, hDiff⟩
  obtain ⟨hΩOpen, hGDiff⟩ := isOpen_image_contDiffOn_invFunOn_of_local hVOpen hInj hLocal
  let G := invFunOn F V
  have hBijFlat : BijOn F V Ω := hInj.bijOn_image
  have hInvFlat := hBijFlat.invOn_invFunOn
  have hGDef : S.DefinableMap Ω G := S.definableMap_invFunOn hFDef hBijFlat
  have hGMap : MapsTo G Ω V := by
    rintro _ ⟨p, hp, rfl⟩
    change invFunOn F V (F p) ∈ V
    rw [hInvFlat.1 hp]
    exact hp
  let g := T.normalFlatParam ∘ G
  have hgDef : S.DefinableMap Ω g := S.definable_comp hGDef
    (S.definable_restrict hVDom hVDef (T.definableMap_normalFlatParam hkPos)) hGMap
  have hgDiff : ContDiffOn ℝ r g Ω :=
    (T.contDiffOn_normalFlatParam hr).comp hGDiff (hGMap.mono_right hVDom)
  have hgMap : MapsTo g Ω U := hParamMap.comp hGMap
  let add := fun p : Rn n × Rn n => p.1 + p.2
  have hAdd (p : Rn n × Rn n) (hp : p ∈ U) : F (T.normalFlatCoord p) = add p :=
    congrArg add (T.rightInvOn_normalFlatCoord hkPos hp.1)
  have hInv : InvOn g add U Ω := by
    constructor
    · intro p hp
      have h := hInvFlat.1 (hCoordMap hp)
      change G (F (T.normalFlatCoord p)) = T.normalFlatCoord p at h
      change T.normalFlatParam (G (add p)) = p
      rw [← hAdd p hp, h, T.rightInvOn_normalFlatCoord hkPos hp.1]
    · intro y hy
      exact hInvFlat.2 hy
  have hBij : BijOn add U Ω := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      change add p ∈ F '' V
      exact ⟨T.normalFlatCoord p, hCoordMap hp, hAdd p hp⟩
    · have hSub : U ⊆ T.normalBundle ∩ W₀ := fun _ hp => ⟨hp.1, hp.2.1⟩
      exact hW₀Inj.mono hSub
    · exact fun y hy => ⟨g y, hgMap hy, hInv.2 hy⟩
  have hAΩ : A ⊆ Ω := by
    intro x hx
    have hh := hBij.mapsTo (hZero x hx)
    simpa only [add, add_zero] using hh
  exact ⟨W, hWDef, hWOpen, hZero, Ω, hΩDef, hΩOpen, hAΩ, g, hgDef, hgDiff, hgMap, hBij, hInv⟩

end LeanOMIN
