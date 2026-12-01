import LeanOMIN.Chapter5.DiscontinuousFunctionFamily
import Mathlib.Analysis.Convex.Topology

open Set Function Filter
open scoped Topology

namespace LeanOMIN.DiscontinuousFunctionFamily

private def xy (x y : ℝ) : Rn 2 := Fin.append (scalarToRn1 x) (scalarToRn1 y)

@[simp] private theorem xy_fst (x y : ℝ) : xy x y 0 = x := rfl

@[simp] private theorem xy_snd (x y : ℝ) : xy x y 1 = y := rfl

private theorem continuous_xy {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => xy (f x) (g x)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact hf
  · exact hg

/-- The horizontal axis is exactly the discontinuity locus, for every
parameter of the jump family. -/
theorem continuousAt_jumpFunction_iff (t : ℝ) (p : Rn 2) :
    ContinuousAt (jumpFunction t) p ↔ p 1 ≠ 0 := by
  have hX : Continuous (fun q : Rn 2 => q 0) := continuous_apply 0
  have hY : Continuous (fun q : Rn 2 => q 1) := continuous_apply 1
  constructor
  · intro hp hZero
    let γ (y : ℝ) := xy (p 0) y
    have hγ : Continuous γ := continuous_xy continuous_const continuous_id
    have h0 : γ 0 = p := by
      ext i
      fin_cases i
      · rfl
      · exact hZero.symm
    have hAt : ContinuousAt (jumpFunction t) (γ 0) := h0.symm ▸ hp
    have hLim : Tendsto (jumpFunction t ∘ γ) (𝓝[<] (0 : ℝ)) (𝓝 (p 0)) := by
      have h := (hAt.comp hγ.continuousAt).tendsto.mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Iio 0))
      simpa only [Function.comp_apply, h0, jumpFunction, hZero, lt_self_iff_false,
        if_false, if_true] using h
    have hOpp : Tendsto (jumpFunction t ∘ γ) (𝓝[<] (0 : ℝ)) (𝓝 (p 0 + 1)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Iio 0)] with y hy
      have hneg : y < 0 := hy
      simp only [Function.comp_apply, γ, jumpFunction, xy_fst, xy_snd, if_pos hneg]
    have he := tendsto_nhds_unique hLim hOpp
    linarith
  · intro hNonzero
    rcases lt_or_gt_of_ne hNonzero with hNeg | hPos
    · apply (hX.add continuous_const).continuousAt.congr
      filter_upwards [(isOpen_lt hY continuous_const).mem_nhds hNeg] with q hq
      exact (if_pos (show q 1 < 0 from hq)).symm
    · have hConst : Continuous (fun _ : Rn 2 => t) := continuous_const
      apply (hX.add hConst).continuousAt.congr
      filter_upwards [(isOpen_lt continuous_const hY).mem_nhds hPos] with q hq
      have h : 0 < q 1 := hq
      simp only [jumpFunction, if_neg h.not_gt, if_neg h.ne', Pi.add_apply]

private theorem axis_iff_of_conjugacy {s t : ℝ} (ρ : Rn 2 ≃ₜ Rn 2) (L : ℝ ≃ₜ ℝ)
    (hComp : ∀ p, jumpFunction s (ρ p) = L (jumpFunction t p)) (p : Rn 2) :
    p 1 = 0 ↔ ρ p 1 = 0 := by
  have hFrom : L.symm ∘ jumpFunction s ∘ ρ = jumpFunction t := by
    funext q
    simp only [Function.comp_apply, hComp, L.symm_apply_apply]
  have hTo : L ∘ jumpFunction t ∘ ρ.symm = jumpFunction s := by
    funext q
    simp only [Function.comp_apply, ← hComp, ρ.apply_symm_apply]
  have hCont : ContinuousAt (jumpFunction t) p ↔ ContinuousAt (jumpFunction s) (ρ p) := by
    constructor
    · intro h
      have hP : ContinuousAt (jumpFunction t) (ρ.symm (ρ p)) := by simpa only [ρ.symm_apply_apply] using h
      have he := L.continuous.continuousAt.comp (hP.comp ρ.symm.continuous.continuousAt)
      rwa [hTo] at he
    · intro h
      have he := L.symm.continuous.continuousAt.comp (h.comp ρ.continuous.continuousAt)
      rwa [hFrom] at he
  rw [continuousAt_jumpFunction_iff, continuousAt_jumpFunction_iff] at hCont
  simpa only [ne_eq, not_not] using not_congr hCont

private theorem preconnected_sign {A : Set (Rn 2)} (hA : IsPreconnected A)
    {g : Rn 2 → ℝ} (hg : Continuous g) (hNonzero : ∀ p ∈ A, g p ≠ 0) :
    (∀ p ∈ A, g p < 0) ∨ ∀ p ∈ A, 0 < g p := by
  by_cases hNeg : ∃ p ∈ A, g p < 0
  · left
    obtain ⟨p, hp, hpNeg⟩ := hNeg
    intro q hq
    by_contra hn
    have hOrd := (hA.image g hg.continuousOn).ordConnected
    have hMem : (0 : ℝ) ∈ g '' A :=
      hOrd.out' (mem_image_of_mem g hp) (mem_image_of_mem g hq) ⟨hpNeg.le, le_of_not_gt hn⟩
    obtain ⟨u, hu, hEq⟩ := hMem
    exact hNonzero u hu hEq
  · right
    intro p hp
    exact lt_of_le_of_ne (le_of_not_gt fun h => hNeg ⟨p, hp, h⟩) (Ne.symm (hNonzero p hp))

private theorem halfPlane_orientation (ρ : Rn 2 ≃ₜ Rn 2)
    (hAxis : ∀ p, p 1 = 0 ↔ ρ p 1 = 0) :
    ((∀ p : Rn 2, p 1 < 0 → ρ p 1 < 0) ∧ (∀ p : Rn 2, 0 < p 1 → 0 < ρ p 1)) ∨
      ((∀ p : Rn 2, p 1 < 0 → 0 < ρ p 1) ∧ (∀ p : Rn 2, 0 < p 1 → ρ p 1 < 0)) := by
  let f : Rn 2 →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hG : Continuous (fun p => ρ p 1) := f.continuous.comp ρ.continuous
  have hLower : IsPreconnected {p : Rn 2 | p 1 < 0} :=
    (convex_halfSpace_lt f.toLinearMap.isLinear 0).isPreconnected
  have hUpper : IsPreconnected {p : Rn 2 | 0 < p 1} :=
    (convex_halfSpace_gt f.toLinearMap.isLinear 0).isPreconnected
  have hNonzero (p : Rn 2) (hp : p 1 ≠ 0) : ρ p 1 ≠ 0 := fun h => hp ((hAxis p).mpr h)
  have hSurj (y : ℝ) (hy : y ≠ 0) : ∃ p : Rn 2, p 1 ≠ 0 ∧ ρ p 1 = y := by
    let p := ρ.symm (xy 0 y)
    have he : ρ p 1 = y := by simp [p]
    exact ⟨p, fun h => hy (he.symm.trans ((hAxis p).mp h)), he⟩
  rcases preconnected_sign hLower hG (fun p hp => hNonzero p (show p 1 < 0 from hp).ne)
      with hLL | hLU
  all_goals rcases preconnected_sign hUpper hG (fun p hp => hNonzero p (show 0 < p 1 from hp).ne')
      with hUL | hUU
  · obtain ⟨p, hp, hEq⟩ := hSurj 1 one_ne_zero
    rcases lt_or_gt_of_ne hp with hp | hp
    · have h := hLL p hp
      linarith
    · have h := hUL p hp
      linarith
  · exact Or.inl ⟨hLL, hUU⟩
  · exact Or.inr ⟨hLU, hUL⟩
  · obtain ⟨p, hp, hEq⟩ := hSurj (-1) (neg_ne_zero.mpr one_ne_zero)
    rcases lt_or_gt_of_ne hp with hp | hp
    · have h := hLU p hp
      linarith
    · have h := hUU p hp
      linarith

private theorem jump_reflected_rescaled {s : ℝ} (hs : 0 < s) (p : Rn 2) :
    jumpFunction s⁻¹ (xy (p 0 / s) (-p 1)) = jumpFunction s p / s := by
  rcases lt_trichotomy (p 1) 0 with hp | hp | hp
  · have hn := neg_pos.mpr hp
    simp only [jumpFunction, xy_fst, xy_snd, if_neg hn.not_gt, if_neg hn.ne',
      if_pos hp, add_div, one_div]
  · simp [jumpFunction, hp]
  · simp only [jumpFunction, xy_fst, xy_snd, if_pos (neg_lt_zero.mpr hp), if_neg hp.not_gt,
      if_neg hp.ne', add_div, div_self hs.ne']

/-- For parameters greater than one the jump functions are pairwise
topologically inequivalent, without any marked subsets. -/
theorem parameter_eq_of_conjugacy_of_one_lt {s t : ℝ} (hs : 1 < s) (ht : 1 < t)
    (ρ : Rn 2 ≃ₜ Rn 2) (L : ℝ ≃ₜ ℝ)
    (hComp : ∀ p, jumpFunction s (ρ p) = L (jumpFunction t p)) : t = s := by
  have hAxis := axis_iff_of_conjugacy ρ L hComp
  rcases halfPlane_orientation ρ hAxis with ⟨hLower, hUpper⟩ | ⟨hLower, hUpper⟩
  · exact parameter_eq_of_marked_conjugacy ρ.continuous L.continuous hLower
      (fun p => (hAxis p).mp) hUpper hComp
  · have hs' : 0 < s := zero_lt_one.trans hs
    let φ (p : Rn 2) := xy (ρ p 0 / s) (-ρ p 1)
    let K (y : ℝ) := L y / s
    have hX : Continuous (fun p => ρ p 0) := (continuous_apply 0).comp ρ.continuous
    have hY : Continuous (fun p => ρ p 1) := (continuous_apply 1).comp ρ.continuous
    have hφ : Continuous φ := continuous_xy (hX.div_const _) hY.neg
    have hBelow (p : Rn 2) (hp : p 1 < 0) : φ p 1 < 0 := neg_lt_zero.mpr (hLower p hp)
    have hAbove (p : Rn 2) (hp : 0 < p 1) : 0 < φ p 1 := neg_pos.mpr (hUpper p hp)
    have hZero (p : Rn 2) (hp : p 1 = 0) : φ p 1 = 0 := neg_eq_zero.mpr ((hAxis p).mp hp)
    have hComm (p : Rn 2) : jumpFunction s⁻¹ (φ p) = K (jumpFunction t p) := by
      rw [show φ p = xy (ρ p 0 / s) (-ρ p 1) from rfl, jump_reflected_rescaled hs', hComp]
    have he := parameter_eq_of_marked_conjugacy hφ (L.continuous.div_const s)
      hBelow hZero hAbove hComm
    have hInv : s⁻¹ < 1 := (inv_lt_one₀ hs').mpr hs
    exact (ht.not_gt (he.symm ▸ hInv)).elim

private def homeomorphOfUniv {S : OMinStructure} {X Y : Type}
    [RnEncoding X] [RnEncoding Y] [TopologicalSpace X] [TopologicalSpace Y]
    (e : DefinableHomeomorph S (univ : Set X) (univ : Set Y)) : X ≃ₜ Y where
  toEquiv := ⟨e.forward, e.inverse, fun x => e.invOn.1 (mem_univ x),
    fun y => e.invOn.2 (mem_univ y)⟩
  continuous_toFun := continuousOn_univ.mp e.continuous_forward
  continuous_invFun := continuousOn_univ.mp e.continuous_inverse

private def scalarLine : ℝ ≃ₜ Rn 1 where
  toEquiv := realEquivRn1
  continuous_toFun := continuous_pi fun _ => continuous_id
  continuous_invFun := continuous_apply 0

/-- Without a continuity assumption, the marked family from 5.24 also
has infinitely many ordinary topological types, as in the negation of
the printed statement of Coste 5.27. -/
theorem not_hasFiniteFunctionTypes (S : OMinStructure) : ¬ HasFiniteFunctionTypes (jumpFamily S) := by
  rintro ⟨R, hR, hCovers⟩
  let param (n : ℕ) := scalarToRn1 ((n : ℝ) + 2)
  have hLarge (n : ℕ) : 1 < param n 0 := by
    change (1 : ℝ) < (n : ℝ) + 2
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  choose ref hRef e L hEq using fun n : ℕ => hCovers (param n)
  let H (n : ℕ) : Rn 2 ≃ₜ Rn 2 := homeomorphOfUniv (e n)
  let K (n : ℕ) : ℝ ≃ₜ ℝ :=
    (scalarLine.trans (homeomorphOfUniv (L n))).trans scalarLine.symm
  have hDiagram (n : ℕ) (p : Rn 2) :
      jumpFunction (param n 0) (H n p) = K n (jumpFunction (ref n 0) p) := by
    have h := hEq n p (mem_univ _)
    have he := congrArg rn1ToScalar h
    change rn1ToScalar (scalarToRn1 (jumpFunction (param n 0) (H n p))) =
      K n (jumpFunction (ref n 0) p) at he
    rwa [rn1ToScalar_scalarToRn1] at he
  let map (n : ℕ) : R := ⟨ref n, hRef n⟩
  have hInj : Injective map := by
    intro i j hij
    have hRefEq : ref i = ref j := congrArg Subtype.val hij
    have hConj (p : Rn 2) :
        jumpFunction (param j 0) (((H i).symm.trans (H j)) p) =
          ((K i).symm.trans (K j)) (jumpFunction (param i 0) p) := by
      let q := (H i).symm p
      have hI := hDiagram i q
      have hRound : H i q = p := (H i).apply_symm_apply p
      rw [hRound] at hI
      change jumpFunction (param j 0) (H j q) = K j ((K i).symm (jumpFunction (param i 0) p))
      rw [hI, (K i).symm_apply_apply, hRefEq, ← hDiagram]
    have hParamEq := parameter_eq_of_conjugacy_of_one_lt (hLarge j) (hLarge i)
      ((H i).symm.trans (H j)) ((K i).symm.trans (K j)) hConj
    change (i : ℝ) + 2 = (j : ℝ) + 2 at hParamEq
    exact_mod_cast add_right_cancel hParamEq
  letI : Finite R := hR
  letI : Finite ℕ := Finite.of_injective map hInj
  exact not_finite ℕ

end LeanOMIN.DiscontinuousFunctionFamily
