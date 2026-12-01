import LeanOMIN.Chapter6.TangentBundleManifold
import LeanOMIN.Chapter6.NormalCharts

open Set Function

namespace LeanOMIN

private theorem exists_coordinateComplement {d n : ℕ} (p : Fin d ↪ Fin n) :
    ∃ q : Fin (n - d) ↪ Fin n, range q = (range p)ᶜ := by
  classical
  letI : Fintype {i : Fin n // i ∉ range p} := Fintype.ofFinite _
  letI : Fintype (range p) := Fintype.ofFinite _
  have hRank := Fintype.card_congr (Equiv.ofInjective p p.injective)
  have hCard : Fintype.card {i : Fin n // i ∉ range p} = n - d := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, ← hRank, Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq hCard).symm
  let q := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨q, ?_⟩
  ext i
  constructor
  · rintro ⟨j, rfl⟩
    exact (e j).property
  · intro hi
    exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩

private noncomputable def coordinateLift {d n : ℕ} (p : Fin d ↪ Fin n) : Rn d →L[ℝ] Rn n :=
  coordinateLinearMap fun i => (Pi.single (p i) (1 : ℝ) : Rn n)

private theorem coordinateLift_eval {d n : ℕ} (p : Fin d ↪ Fin n) (w : Rn d) (i : Fin d) :
    coordinateLift p w (p i) = w i := by
  classical
  simp only [coordinateLift, coordinateLinearMap_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have h : p i ≠ p j := fun h => hji (p.injective h).symm
    simp only [Pi.single_eq_of_ne h, mul_zero]
  · simp

private theorem coordinateLift_zero_of_notMem_range {d n : ℕ} (p : Fin d ↪ Fin n) (w : Rn d)
    {i : Fin n} (hi : i ∉ range p) : coordinateLift p w i = 0 := by
  classical
  simp only [coordinateLift, coordinateLinearMap_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro j _
  have h : i ≠ p j := fun h => hi ⟨j, h.symm⟩
  simp only [Pi.single_eq_of_ne h, mul_zero]

namespace SmoothCellChart

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

/-- Local normal bundle charts use the free coordinates on the base and the
complementary coordinates on the normal vectors. -/
theorem exists_normalBundleChart (T : SmoothCellChart S k d A)
    {r : ℕ} (hr : r + 1 ≤ k) :
    Nonempty (SmoothCellChart S r n (encodeSet (Rn n × Rn n) T.normalBundle)) := by
  classical
  have hk : 0 < k := by omega
  obtain ⟨q, hRange⟩ := exists_coordinateComplement T.coordinates
  let c := n - d
  let U := T.domain ×ˢ (univ : Set (Rn c))
  let P (p : Rn d × Rn c) := (p.1, coordinateLift q p.2)
  let F := T.normalParam ∘ P
  have hOff (i : Fin c) : q i ∉ range T.coordinates := by
    have h : q i ∈ range q := mem_range_self i
    rwa [hRange] at h
  have hFree (w : Rn d) (i : Fin c) : T.freeCoordinateLift w (q i) = 0 :=
    coordinateLift_zero_of_notMem_range T.coordinates w (hOff i)
  have hFillModel (w : Rn c) : coordinateLift q w ∈ T.normalModel := by
    change T.coordLinearMap (coordinateLift q w) = 0
    funext j
    apply coordinateLift_zero_of_notMem_range
    intro h
    rw [hRange] at h
    exact h (mem_range_self j)
  have hU : DefinableSetOf S.Definable U := S.definable_prod T.definable_domain S.definable_univ
  have hPMaps : MapsTo P U T.normalDomain := fun p hp => ⟨hp.1, hFillModel p.2⟩
  have hPDef : S.DefinableMap U P := by
    have hFirst : S.DefinableMap U Prod.fst := S.definableMap_coordinateEmbedding (Fin.castAddEmb c) hU
    have hSecond : S.DefinableMap U Prod.snd := S.definableMap_coordinateEmbedding (Fin.natAddEmb d) hU
    exact S.definableMap_prodMk hFirst (S.definableMap_continuousLinearMap_comp hU hSecond (coordinateLift q))
  have hFDef : S.DefinableMap U F := S.definable_comp hPDef (T.definableMap_normalParam hk) hPMaps
  have hPDiff : ContDiff ℝ r P := contDiff_fst.prodMk ((coordinateLift q).contDiff.comp contDiff_snd)
  have hFDiff : ContDiffOn ℝ r F U :=
    (T.contDiffOn_normalParam hr).comp hPDiff.contDiffOn
      (hPMaps.mono_right (fun _ hp => ⟨hp.1, mem_univ _⟩))
  have hLeft : LeftInvOn (fun a : Rn n × Rn n => (a.1 ∘ T.coordinates, a.2 ∘ q)) F U := by
    rintro ⟨z, w⟩ hz
    refine Prod.ext (T.leftInvOn_coord hz.1) ?_
    funext i
    change (coordinateLift q w - T.freeCoordinateLift
      (coordinateAdjoint (fderiv ℝ T.param z) (coordinateLift q w))) (q i) = w i
    simp only [Pi.sub_apply, coordinateLift_eval, hFree, sub_zero]
  have hFillProjection (v : Rn n) : coordinateLift q (v ∘ q) = T.normalModelProjection v := by
    funext i
    by_cases hi : i ∈ range q
    · obtain ⟨j, rfl⟩ := hi
      change coordinateLift q (v ∘ q) (q j) = (v - T.freeCoordinateLift (T.coordLinearMap v)) (q j)
      simp only [coordinateLift_eval, Pi.sub_apply, hFree, sub_zero, comp_apply]
    · have hIn : i ∈ range T.coordinates := by
        by_contra hn
        exact hi (hRange.symm ▸ (show i ∈ (range T.coordinates)ᶜ from hn))
      obtain ⟨j, rfl⟩ := hIn
      rw [coordinateLift_zero_of_notMem_range q _ hi]
      have h := T.normalModelProjection_mem v
      change T.coordLinearMap (T.normalModelProjection v) = 0 at h
      exact (congrFun h j).symm
  have hBij : BijOn F U T.normalBundle := by
    refine ⟨(T.normalParam_mapsTo hk).comp hPMaps, hLeft.injOn, ?_⟩
    intro p hp
    refine ⟨(T.coord p.1, p.2 ∘ q), ⟨T.coord_mapsTo hp.1, mem_univ _⟩, ?_⟩
    change T.normalParam (T.coord p.1, coordinateLift q (p.2 ∘ q)) = p
    rw [hFillProjection]
    exact T.rightInvOn_normalCoord hk hp
  have hDimLe : d ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective T.coordinates T.coordinates.injective
  have hDim : d + c = n := Nat.add_sub_of_le hDimLe
  have hChart : Nonempty (SmoothCellChart S r (d + c) (encodeSet (Rn n × Rn n) T.normalBundle)) :=
    ⟨SmoothCellChart.ofEncodedPair T.coordinates q hU
      (T.isOpen_domain.prod isOpen_univ) hFDef hFDiff hBij hLeft⟩
  simpa only [hDim] using hChart

end SmoothCellChart

/-- The normal bundle of a definable smooth manifold is itself a definable
smooth manifold of the original ambient dimension. -/
theorem IsDefinableSmoothManifold.isDefinableSmoothManifold_normalBundle
    {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}
    (hM : IsDefinableSmoothManifold S k d A) {r : ℕ} (hr : r + 1 ≤ k) :
    IsDefinableSmoothManifold S r n (encodeSet (Rn n × Rn n) (manifoldNormalBundle A)) := by
  refine ⟨S.definable_manifoldNormalBundle hM.definable_carrier, ?_⟩
  intro y hy
  let dec := splitAtEquiv n n
  have hp : dec y ∈ manifoldNormalBundle A := hy
  obtain ⟨U, hU, hOpen, ⟨T⟩⟩ := hM.local_chart (dec y).1 hp.1
  let V := encodeSet (Rn n × Rn n) (U ×ˢ (univ : Set (Rn n)))
  have hV : y ∈ V := ⟨hU, mem_univ _⟩
  have hVOpen : IsOpen V := by
    change IsOpen (encodeSet (Rn n × Rn n) (U ×ˢ (univ : Set (Rn n))))
    rw [encodeSet_prod_eq_append_image]
    exact (Fin.appendHomeomorph (X := ℝ) n n).isOpenMap _ (hOpen.prod isOpen_univ)
  refine ⟨V, hV, hVOpen, ?_⟩
  have he : encodeSet (Rn n × Rn n) (manifoldNormalBundle A) ∩ V =
      encodeSet (Rn n × Rn n) T.normalBundle := by
    change dec ⁻¹' manifoldNormalBundle A ∩ dec ⁻¹' (U ×ˢ (univ : Set (Rn n))) = dec ⁻¹' T.normalBundle
    rw [← preimage_inter, T.manifoldNormalBundle_inter_eq (by omega) hOpen]
  rw [he]
  exact T.exists_normalBundleChart hr

end LeanOMIN
