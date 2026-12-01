import LeanOMIN.Chapter6.CellTangents
import LeanOMIN.Chapter6.SmoothDecomposition
import LeanOMIN.Chapter3.DefinableChoice

open Set Function Filter
open scoped Topology

namespace LeanOMIN

namespace OMinStructure

/-- For a definable map with a nonempty definable source, some differential
has rank at least the dimension of the image. -/
theorem exists_dim_image_le_fderiv_finrank (S : OMinStructure) {n m : ℕ}
    {A : Set (Rn n)} {f : Rn n → Rn m} (hA : S.Definable A) (hf : S.DefinableMap A f)
    (hDiff : ∀ x ∈ A, DifferentiableAt ℝ f x) (hNe : A.Nonempty) :
    ∃ x ∈ A, S.dim (f '' A) ≤ (Module.finrank ℝ (fderiv ℝ f x).toLinearMap.range : WithBot ℕ) := by
  have hImage : (f '' A).Nonempty := hNe.image _
  have hImageDef : S.Definable (f '' A) := S.definable_image hf
  obtain ⟨D, hAdapt, hCells, _⟩ := S.hasSmoothCellDecomposition 1 m [f '' A] (by simpa using hImageDef)
  obtain ⟨C, hC, hCImage, hDim⟩ := S.exists_dim_eq_cell D hAdapt
    (fun c hc => (hCells c hc).toCylindrical) hImage
  obtain ⟨T⟩ := (hCells C hC).exists_chart
  let d := C.shape.dim
  let R : Set (Rn d × Rn n) := (fun x => (T.coord (f x), x)) '' A
  have hF : S.DefinableMap A (T.coord ∘ f) :=
    S.definable_comp hf (T.definable_coord S.definable_univ) (mapsTo_univ _ _)
  have hId : S.DefinableMap A id :=
    S.definableMap_coordinateEmbedding (Embedding.refl (Fin n)) hA
  have hR : DefinableSetOf S.Definable R := S.definable_image (S.definableMap_prodMk hF hId)
  have hExists (z : Rn d) (hz : z ∈ T.domain) : ∃ x : Rn n, (z, x) ∈ R := by
    obtain ⟨x, hx, he⟩ := hCImage (T.bijOn_param.mapsTo hz)
    refine ⟨x, x, hx, Prod.ext ?_ rfl⟩
    change T.coord (f x) = z
    rw [he]
    exact T.leftInvOn_coord hz
  obtain ⟨g, hg, hRight⟩ := S.definableChoiceOn (A := T.domain) (R := R) T.definable_domain hR hExists
  have hSection (z : Rn d) (hz : z ∈ T.domain) : g z ∈ A ∧ T.coord (f (g z)) = z := by
    obtain ⟨x, hx, he⟩ := hRight z hz
    have hG : x = g z := congrArg Prod.snd he
    subst x
    exact ⟨hx, congrArg Prod.fst he⟩
  obtain ⟨V, hSub, _, hVOpen, hSmall, hSmooth⟩ :=
    S.exists_open_contDiffOn_map_small_complement 1 T.definable_domain T.isOpen_domain hg
  have hDom : T.domain.Nonempty := by
    obtain ⟨y, hy⟩ := C.isConnected.1
    exact ⟨T.coord y, T.coord_mapsTo hy⟩
  have hDomDim : S.dim T.domain = (d : WithBot ℕ) :=
    (S.dim_eq_ambient_iff T.definable_domain).2 (T.isOpen_domain.interior_eq.symm ▸ hDom)
  have hV : V.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, diff_empty, hDomDim] at hSmall
    exact (lt_irrefl _ hSmall)
  obtain ⟨z, hz⟩ := hV
  have hGDiff := (hSmooth.contDiffAt (hVOpen.mem_nhds hz)).differentiableAt_one.hasFDerivAt
  have hFDiff := (hDiff (g z) (hSection z (hSub hz)).1).hasFDerivAt
  have hDeriv := (T.hasFDerivAt_coord (f (g z))).comp z (hFDiff.comp z hGDiff)
  have hEq : id =ᶠ[𝓝 z] T.coord ∘ f ∘ g := by
    filter_upwards [T.isOpen_domain.mem_nhds (hSub hz)] with y hy
    exact (hSection y hy).2.symm
  have hLin := (hDeriv.congr_of_eventuallyEq hEq).unique (hasFDerivAt_id z)
  let L : Rn d →ₗ[ℝ] Rn m :=
    (fderiv ℝ f (g z)).toLinearMap.comp (fderiv ℝ g z).toLinearMap
  have hL : Injective L := by
    intro u v huv
    have h := congrArg T.coordLinearMap huv
    change (T.coordLinearMap.comp ((fderiv ℝ f (g z)).comp (fderiv ℝ g z))) u =
      (T.coordLinearMap.comp ((fderiv ℝ f (g z)).comp (fderiv ℝ g z))) v at h
    rw [hLin] at h
    exact h
  have hRange : L.range ≤ (fderiv ℝ f (g z)).toLinearMap.range := by
    rintro _ ⟨w, rfl⟩
    exact ⟨fderiv ℝ g z w, rfl⟩
  have hRankDom : Module.finrank ℝ L.range = d := by
    rw [LinearMap.finrank_range_of_inj hL, Module.finrank_fin_fun]
  have hDimLe : d ≤ Module.finrank ℝ (fderiv ℝ f (g z)).toLinearMap.range :=
    hRankDom ▸ Submodule.finrank_mono hRange
  refine ⟨g z, (hSection z (hSub hz)).1, ?_⟩
  rw [hDim]
  exact WithBot.coe_le_coe.mpr hDimLe

/-- Rank-sensitive definable Sard. A definable image has dimension at most
the largest rank of the differential on the source. It suffices that the
map is differentiable at every point of the definable source. -/
theorem dim_image_le_of_fderiv_finrank_le (S : OMinStructure) {n m r : ℕ}
    {A : Set (Rn n)} {f : Rn n → Rn m} (hA : S.Definable A) (hf : S.DefinableMap A f)
    (hDiff : ∀ x ∈ A, DifferentiableAt ℝ f x)
    (hRank : ∀ x ∈ A, Module.finrank ℝ (fderiv ℝ f x).toLinearMap.range ≤ r) :
    S.dim (f '' A) ≤ (r : WithBot ℕ) := by
  rcases A.eq_empty_or_nonempty with hEmpty | hNe
  · rw [hEmpty, image_empty, S.dim_eq_bot_iff.mpr rfl]
    exact bot_le
  · obtain ⟨x, hx, hr⟩ := S.exists_dim_image_le_fderiv_finrank hA hf hDiff hNe
    exact hr.trans (WithBot.coe_le_coe.mpr (hRank x hx))

/-- On an open definable domain, a definable `C^1` map has image dimension
at most a bound on its differential ranks. -/
theorem dim_image_le_of_contDiffOn_fderiv_finrank_le (S : OMinStructure) {n m r : ℕ}
    {A : Set (Rn n)} {f : Rn n → Rn m} (hA : S.Definable A) (hf : S.DefinableMap A f)
    (hOpen : IsOpen A) (hSmooth : ContDiffOn ℝ 1 f A)
    (hRank : ∀ x ∈ A, Module.finrank ℝ (fderiv ℝ f x).toLinearMap.range ≤ r) :
    S.dim (f '' A) ≤ (r : WithBot ℕ) :=
  S.dim_image_le_of_fderiv_finrank_le hA hf
    (fun _ hx => (hSmooth.contDiffAt (hOpen.mem_nhds hx)).differentiableAt_one) hRank

end OMinStructure

namespace SmoothCellChart

/-- A definable map on a charted carrier has image dimension bounded by the
rank of its differential in the carrier's intrinsic coordinates. -/
theorem dim_image_le_of_fderiv_finrank_le {S : OMinStructure} {k d n m r : ℕ}
    {A : Set (Rn n)} (T : SmoothCellChart S k d A)
    {f : Rn n → Rn m} (hf : S.DefinableMap A f)
    (hDiff : ∀ z ∈ T.domain, DifferentiableAt ℝ (f ∘ T.param) z)
    (hRank : ∀ z ∈ T.domain, Module.finrank ℝ (fderiv ℝ (f ∘ T.param) z).toLinearMap.range ≤ r) :
    S.dim (f '' A) ≤ (r : WithBot ℕ) := by
  have hPull : S.DefinableMap T.domain (f ∘ T.param) :=
    S.definable_comp T.definable_param hf T.bijOn_param.mapsTo
  have hImage : (f ∘ T.param) '' T.domain = f '' A := by
    change (fun z => f (T.param z)) '' T.domain = f '' A
    rw [← image_image f T.param T.domain, T.bijOn_param.image_eq]
  rw [← hImage]
  exact S.dim_image_le_of_fderiv_finrank_le T.definable_domain hPull hDiff hRank

end SmoothCellChart

end LeanOMIN
