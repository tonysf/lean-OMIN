import LeanOMIN.Chapter5.FiniteFunctionTypes
import Mathlib.Topology.Instances.Real.Lemmas

open Set Function Filter
open scoped Topology

namespace LeanOMIN.DiscontinuousFunctionFamily

/-- In the lower half-plane the jump is one, in the upper half-plane it
is the parameter, and on the axis it is zero. -/
noncomputable def jumpFunction (t : ℝ) (p : Rn 2) : ℝ :=
  if p 1 < 0 then p 0 + 1 else if p 1 = 0 then p 0 else p 0 + t

private theorem jumpFunction_below (t : ℝ) {p : Rn 2} (hp : p 1 < 0) :
    jumpFunction t p = p 0 + 1 := if_pos hp

private theorem jumpFunction_axis (t : ℝ) {p : Rn 2} (hp : p 1 = 0) :
    jumpFunction t p = p 0 := by simp [jumpFunction, hp]

private theorem jumpFunction_above (t : ℝ) {p : Rn 2} (hp : 0 < p 1) :
    jumpFunction t p = p 0 + t := by rw [jumpFunction, if_neg hp.not_gt, if_neg hp.ne']

private def vertical (x y : ℝ) : Rn 2 := Fin.append (scalarToRn1 x) (scalarToRn1 y)

@[simp] private theorem vertical_first (x y : ℝ) : vertical x y 0 = x := rfl

@[simp] private theorem vertical_second (x y : ℝ) : vertical x y 1 = y := rfl

private theorem continuous_vertical (x : ℝ) : Continuous (vertical x) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_id

private theorem shift_eq_of_conjugacy_along_vertical {s t : ℝ}
    {ρ : Rn 2 → Rn 2} {reparam : ℝ → ℝ} (hρ : Continuous ρ)
    (hComp : ∀ p, jumpFunction s (ρ p) = reparam (jumpFunction t p))
    {x a b : ℝ} (hAxisValue : ρ (vertical x 0) 0 = reparam x)
    {F : Filter ℝ} [NeBot F] (hF : F ≤ 𝓝 0)
    (hSide : ∀ᶠ y in F, jumpFunction t (vertical x y) = x + a ∧
      jumpFunction s (ρ (vertical x y)) = ρ (vertical x y) 0 + b) :
    reparam (x + a) = reparam x + b := by
  have hCont : Continuous (fun y => ρ (vertical x y) 0 + b) :=
    ((continuous_apply (0 : Fin 2)).comp (hρ.comp (continuous_vertical x))).add continuous_const
  have hLim : Tendsto (fun y => ρ (vertical x y) 0 + b) F (𝓝 (reparam x + b)) := by
    rw [← hAxisValue]
    exact hCont.continuousAt.tendsto.mono_left hF
  have hEq : (fun y => ρ (vertical x y) 0 + b) =ᶠ[F] fun _ => reparam (x + a) := by
    filter_upwards [hSide] with y hy
    rw [← hy.2, hComp, hy.1]
  exact (tendsto_nhds_unique (hLim.congr' hEq) tendsto_const_nhds).symm

private theorem eq_of_two_translation_relations {s t : ℝ} {reparam : ℝ → ℝ} (hreparam : Continuous reparam)
    (hOne : ∀ x, reparam (x + 1) = reparam x + 1) (hShift : ∀ x, reparam (x + t) = reparam x + s) :
    t = s := by
  let w (x : ℝ) := reparam x - x
  have hPeriod : Periodic w 1 := fun x => by
    dsimp [w]
    rw [hOne]
    ring
  obtain ⟨M, hM⟩ := (hPeriod.isBounded_of_continuous one_ne_zero (hreparam.sub continuous_id)).exists_norm_le
  have hIter (n : ℕ) : reparam ((n : ℝ) * t) = reparam 0 + (n : ℝ) * s := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Nat.cast_succ, add_mul, one_mul, hShift, ih]
      ring
  by_contra hNe
  have hPos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr fun h => hNe h.symm)
  obtain ⟨n, hn⟩ := exists_nat_gt ((M + M) / |s - t|)
  have hDiff : w ((n : ℝ) * t) - w 0 = (n : ℝ) * (s - t) := by
    dsimp [w]
    rw [hIter]
    ring
  have hBound : ‖w ((n : ℝ) * t) - w 0‖ ≤ M + M :=
    (norm_sub_le _ _).trans (add_le_add (hM _ (mem_range_self _)) (hM _ (mem_range_self _)))
  rw [hDiff, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hBound
  exact hBound.not_gt ((div_lt_iff₀ hPos).mp hn)

/-- The parameter of a marked jump function is a topological invariant.
Continuity and preservation of the three named regions already suffice. -/
theorem parameter_eq_of_marked_conjugacy {s t : ℝ}
    {ρ : Rn 2 → Rn 2} {reparam : ℝ → ℝ} (hρ : Continuous ρ) (hreparam : Continuous reparam)
    (hBelow : ∀ p : Rn 2, p 1 < 0 → ρ p 1 < 0)
    (hAxis : ∀ p : Rn 2, p 1 = 0 → ρ p 1 = 0)
    (hAbove : ∀ p : Rn 2, 0 < p 1 → 0 < ρ p 1)
    (hComp : ∀ p, jumpFunction s (ρ p) = reparam (jumpFunction t p)) :
    t = s := by
  have hAxisEq (x : ℝ) : ρ (vertical x 0) 0 = reparam x := by
    have h := hComp (vertical x 0)
    rw [jumpFunction_axis s (hAxis _ (vertical_second _ _)), jumpFunction_axis t (vertical_second _ _)] at h
    simpa only [vertical_first] using h
  apply eq_of_two_translation_relations hreparam
  · intro x
    apply shift_eq_of_conjugacy_along_vertical hρ hComp (hAxisEq x)
      (F := 𝓝[<] (0 : ℝ)) nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Iio 0)] with y hy
    have hp : vertical x y 1 < 0 := by simpa only [vertical_second] using hy
    exact ⟨by rw [jumpFunction_below _ hp, vertical_first], jumpFunction_below _ (hBelow _ hp)⟩
  · intro x
    apply shift_eq_of_conjugacy_along_vertical hρ hComp (hAxisEq x)
      (F := 𝓝[>] (0 : ℝ)) nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with y hy
    have hp : 0 < vertical x y 1 := by simpa only [vertical_second] using hy
    exact ⟨by rw [jumpFunction_above _ hp, vertical_first], jumpFunction_above _ (hAbove _ hp)⟩

theorem not_continuous_jumpFunction (t : ℝ) : ¬ Continuous (jumpFunction t) := by
  intro hCont
  let F := 𝓝[<] (0 : ℝ)
  have hL : Tendsto (jumpFunction t ∘ vertical 0) F (𝓝 0) := by
    have h := (hCont.comp (continuous_vertical 0)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Iio (0 : ℝ)))
    simpa only [Function.comp_apply, jumpFunction_axis t (vertical_second 0 0), vertical_first]
      using h
  have hR : Tendsto (jumpFunction t ∘ vertical 0) F (𝓝 1) := by
    refine (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) F (𝓝 1)).congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Iio 0)] with y hy
    rw [Function.comp_apply, jumpFunction_below t (by simpa only [vertical_second] using hy),
      vertical_first, zero_add]
  exact zero_ne_one (tendsto_nhds_unique hL hR)

private abbrev FamilySpace := Rn 1 × Rn 2

private def below : Set FamilySpace := {p | p.2 1 < 0}
private def axis : Set FamilySpace := {p | p.2 1 = 0}
private def above : Set FamilySpace := {p | 0 < p.2 1}

/-- The marked lower half-plane, axis, and upper half-plane in every fiber. -/
def markedDomains : Fin 3 → Set (Rn 1 × Rn 2) := ![below, axis, above]

private theorem definable_below (S : OMinStructure) : DefinableSetOf S.Definable below := by
  have h : S.DefinableMap (univ : Set FamilySpace) (fun p => p.2 1) :=
    S.definableCoordinateEval (Fin.natAdd 1 (1 : Fin 2))
  simpa only [below, mem_univ, true_and] using
    S.definable_lt_of_definableMaps h (S.definable_const _ (0 : ℝ) S.definable_univ)

private theorem definable_axis (S : OMinStructure) : DefinableSetOf S.Definable axis := by
  have h : S.DefinableMap (univ : Set FamilySpace) (fun p => p.2 1) :=
    S.definableCoordinateEval (Fin.natAdd 1 (1 : Fin 2))
  simpa only [axis, mem_univ, true_and] using
    S.definable_eq_of_definableMaps h (S.definable_const _ (0 : ℝ) S.definable_univ)

theorem definable_markedDomains (S : OMinStructure) (i : Fin 3) :
    DefinableSetOf S.Definable (markedDomains i) := by
  fin_cases i
  · exact definable_below S
  · exact definable_axis S
  · have h : S.DefinableMap (univ : Set FamilySpace) (fun p => p.2 1) :=
      S.definableCoordinateEval (Fin.natAdd 1 (1 : Fin 2))
    have hZero : S.DefinableMap (univ : Set FamilySpace) (fun _ => (0 : ℝ)) :=
      S.definable_const _ 0 S.definable_univ
    simpa only [markedDomains, Matrix.cons_val_zero, Matrix.cons_val_succ, above, mem_univ, true_and]
      using S.definable_lt_of_definableMaps hZero h

private theorem definable_joint_jumpFunction (S : OMinStructure) :
    S.DefinableMap (univ : Set FamilySpace) (fun p => jumpFunction (p.1 0) p.2) := by
  let U := (univ : Set FamilySpace)
  have hX : S.DefinableMap U (fun p => p.2 0) :=
    S.definableCoordinateEval (Fin.natAdd 1 (0 : Fin 2))
  have hT : S.DefinableMap U (fun p => p.1 0) :=
    S.definableCoordinateEval (Fin.castAdd 2 (0 : Fin 1))
  let g₁ (p : FamilySpace) := p.2 0 + 1
  let g₀ (p : FamilySpace) := p.2 0
  let gₜ (p : FamilySpace) := p.2 0 + p.1 0
  have h₁ : S.DefinableMap U g₁ := OMinStructure.definableMap_add hX
    (S.definable_const _ 1 S.definable_univ)
  have hₜ : S.DefinableMap U gₜ := OMinStructure.definableMap_add hX hT
  have hAbove : DefinableSetOf S.Definable above := definable_markedDomains S 2
  have hDisj : Disjoint axis above := disjoint_left.mpr fun p hp ha =>
    (show 0 < p.2 1 from ha).ne' hp
  have hUnion : axis ∪ above = belowᶜ := by
    ext p
    change (p.2 1 = 0 ∨ 0 < p.2 1) ↔ ¬ p.2 1 < 0
    exact (le_iff_eq_or_lt' (a := p.2 1) (b := 0)).symm.trans not_lt.symm
  have hRest := S.definable_piecewise hDisj (definable_axis S) hAbove
    (S.definable_restrict (subset_univ axis) (definable_axis S) hX)
    (S.definable_restrict (subset_univ above) hAbove hₜ)
  rw [hUnion] at hRest
  have hWhole := S.definable_piecewise disjoint_compl_right (definable_below S)
    (S.definable_compl (definable_below S))
    (S.definable_restrict (subset_univ below) (definable_below S) h₁) hRest
  have hEq : (fun p : FamilySpace => jumpFunction (p.1 0) p.2) =
      piecewiseOn below g₁ (piecewiseOn axis g₀ gₜ) := by
    funext p
    by_cases hB : p ∈ below
    · rw [piecewiseOn_of_mem hB, jumpFunction_below _ hB]
    · rw [piecewiseOn_of_not_mem hB]
      by_cases hZ : p ∈ axis
      · rw [piecewiseOn_of_mem hZ, jumpFunction_axis _ hZ]
      · rw [piecewiseOn_of_not_mem hZ, jumpFunction_above _ ((lt_or_eq_of_le (not_lt.mp hB)).resolve_right
          (fun h => hZ h.symm))]
  rw [hEq]
  simpa only [union_compl_self] using hWhole

/-- A definable family of discontinuous functions on the full real plane. -/
noncomputable def jumpFamily (S : OMinStructure) :
    DefinableFamilyMap S (univ : Set (Rn 1 × Rn 2)) (FullLineFamily 1) where
  toFun p := scalarToRn1 (jumpFunction (p.1 0) p.2)
  definable_domain := S.definable_univ
  definable_toFun := S.definableMap_scalarToRn1_iff.mpr (definable_joint_jumpFunction S)
  mapsInto := fun _ _ => mem_univ _

private theorem eq_of_mem_trivialization_piece {S : OMinStructure} {C : Set (Rn 1)}
    (T : DefinableFunctionTrivialization S (jumpFamily S) markedDomains C)
    {t s : Rn 1} (ht : t ∈ C) (hs : s ∈ C) : t = s := by
  let e (r : Rn 1) (hr : r ∈ C) := T.domain.fiberHomeomorph hr
  let L (r : Rn 1) (hr : r ∈ C) := T.rangeFiberHomeomorph hr
  let ρ := (e t ht).symm.trans (e s hs)
  let reparam := rn1ToScalar ∘ (L s hs).forward ∘ (L t ht).inverse ∘ scalarToRn1
  have hFiber (r : Rn 1) : familyFiber (univ : Set FamilySpace) r = univ := by
    ext p
    simp [familyFiber]
  have hρCont : Continuous ρ.forward :=
    continuousOn_univ.mp (by simpa only [hFiber] using ρ.continuous_forward)
  have hScalar : Continuous rn1ToScalar := continuous_apply 0
  have hVector : Continuous scalarToRn1 := continuous_pi fun _ => continuous_id
  have hReparam : Continuous reparam :=
    hScalar.comp ((continuousOn_univ.mp (L s hs).continuous_forward).comp
      ((continuousOn_univ.mp (L t ht).continuous_inverse).comp hVector))
  have hDiagram {r : Rn 1} (hr : r ∈ C) {z : Rn 2} (hz : z ∈ T.domain.model) :
      scalarToRn1 (jumpFunction (r 0) ((e r hr).forward z)) =
        (L r hr).forward (T.modelFunction z) := by
    have hPair : T.domain.homeomorph.forward (r, z) = (r, (e r hr).forward z) :=
      Prod.ext (T.domain.preserves_base (r, z) ⟨hr, hz⟩) rfl
    have h := T.commutes (r, z) ⟨hr, hz⟩
    rw [hPair] at h
    exact h
  have hComp (p : Rn 2) :
      jumpFunction (s 0) (ρ.forward p) = reparam (jumpFunction (t 0) p) := by
    have hp : p ∈ familyFiber (univ : Set FamilySpace) t := mem_univ _
    let z := (e t ht).inverse p
    have hz : z ∈ T.domain.model := (e t ht).maps_inverse hp
    have hEq : (e t ht).forward z = p := (e t ht).invOn.2 hp
    have htDiagram := hDiagram ht hz
    rw [hEq] at htDiagram
    have hsDiagram := hDiagram hs hz
    change jumpFunction (s 0) ((e s hs).forward z) =
      rn1ToScalar ((L s hs).forward ((L t ht).inverse (scalarToRn1 (jumpFunction (t 0) p))))
    rw [htDiagram, (L t ht).invOn.1 (mem_univ _), ← hsDiagram, rn1ToScalar_scalarToRn1]
  have hMark (i : Fin 3) (p : Rn 2) :
      (s, ρ.forward p) ∈ markedDomains i ↔ (t, p) ∈ markedDomains i := by
    have hp : p ∈ familyFiber (univ : Set FamilySpace) t := mem_univ _
    have hz := (e t ht).maps_inverse hp
    have hEq := (e t ht).invOn.2 hp
    have hT := T.domain.fiberHomeomorph_mem_part ht i hz
    change (t, (e t ht).forward ((e t ht).inverse p)) ∈ markedDomains i ↔
      (e t ht).inverse p ∈ T.domain.modelParts i at hT
    rw [hEq] at hT
    exact (T.domain.fiberHomeomorph_mem_part hs i hz).trans hT.symm
  have he : t 0 = s 0 := parameter_eq_of_marked_conjugacy hρCont hReparam
    (fun p => (hMark 0 p).mpr) (fun p => (hMark 1 p).mpr) (fun p => (hMark 2 p).mpr) hComp
  exact realEquivRn1.symm.injective he

/-- Without a continuity assumption, the marked family cannot have the
finite partition required in the printed statement of Coste 5.24. -/
theorem not_exists_compatible_functionTrivialization_partition (S : OMinStructure) :
    ¬ ∃ P : Set (Set (Rn 1)), IsDefinablePartition S univ P ∧
      ∀ C ∈ P, Nonempty (DefinableFunctionTrivialization S (jumpFamily S) markedDomains C) := by
  rintro ⟨P, hP, hTriv⟩
  have hFinite : (⋃₀ P).Finite := hP.finite.sUnion fun C hC => by
    obtain ⟨T⟩ := hTriv C hC
    exact Set.Subsingleton.finite (fun _ hx _ hy => eq_of_mem_trivialization_piece T hx hy)
  exact Set.infinite_univ (hP.cover ▸ hFinite)

end LeanOMIN.DiscontinuousFunctionFamily
