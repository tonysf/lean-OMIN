import LeanOMIN.Chapter6.ClosedDefinableEmbedding
import Mathlib.Algebra.BigOperators.Field

open Set Function Filter
open scoped BigOperators Topology

namespace LeanOMIN.OMinStructure

/-- Every finite definable open cover of a definable open set admits a
definable partition of unity of any prescribed finite smoothness order.
The weight of a cover member is locally zero at points outside that member. -/
theorem exists_definable_smooth_partitionOfUnity (S : OMinStructure) (k : ℕ)
    {n : ℕ} {ι : Type*} [Fintype ι] {Ω : Set (Rn n)} {U : ι → Set (Rn n)}
    (hΩDef : S.Definable Ω) (hΩ : IsOpen Ω)
    (hUDef : ∀ i, S.Definable (U i)) (hU : ∀ i, IsOpen (U i)) (hCover : Ω ⊆ ⋃ i, U i) :
    ∃ φ : ι → Rn n → ℝ,
      (∀ i, S.DefinableMap Ω (φ i) ∧ ContDiffOn ℝ k (φ i) Ω) ∧
      (∀ i x, x ∈ Ω → 0 ≤ φ i x ∧ φ i x ≤ 1) ∧
      (∀ x ∈ Ω, ∑ i, φ i x = 1) ∧
      ∀ i x, x ∈ Ω → x ∉ U i → φ i =ᶠ[𝓝 x] fun _ => 0 := by
  have hEquations (i : ι) := S.exists_continuous_smooth_defining_equation k
    (S.definable_compl (hUDef i)) (hU i).isClosed_compl
  choose δ hδDef hδCont hδDiff hδBounds hδZero using hEquations
  have hδNonneg (i : ι) (x : Rn n) : 0 ≤ δ i x := (hδBounds i x).1
  let Δ (x : Rn n) := ∑ i, δ i x
  have hΔPos (x : Rn n) (hx : x ∈ Ω) : 0 < Δ x := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCover hx)
    have hPos : 0 < δ i x := by
      refine (hδNonneg i x).lt_of_ne ?_
      intro he
      have hNot : x ∈ (U i)ᶜ := hδZero i ▸ (show x ∈ {y | δ i y = 0} from he.symm)
      exact hNot hi
    exact Finset.sum_pos' (fun j _ => hδNonneg j x) ⟨i, Finset.mem_univ _, hPos⟩
  have hΔCont : Continuous Δ := continuous_finset_sum _ (fun i _ => hδCont i)
  have hΔDef : S.DefinableMap Ω Δ := definableMap_finset_sum (S := S) (A := Ω) hΩDef Finset.univ
    (fun i _ => S.definable_restrict (subset_univ Ω) hΩDef (hδDef i))
  let c : ℝ := Fintype.card ι + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have hψDef : S.DefinableMap Ω (fun x => Δ x / c) :=
    definableMap_div hΔDef (S.definable_const Ω c hΩDef) (fun _ _ => hc.ne')
  obtain ⟨E⟩ := S.exists_smoothExhaustion_of_isLocallyClosed k hΩDef hΩ.isLocallyClosed
  obtain ⟨ε, hεDef, hεDiff, hεBounds⟩ := E.exists_positive_minorant_of_continuousOn hψDef
    (hΔCont.div_const c).continuousOn (fun x hx => div_pos (hΔPos x hx) hc)
  have hExists (x : Rn n) (hx : x ∈ Ω) : ∃ i, ε x < δ i x := by
    by_contra! h
    have hUpper : Δ x ≤ (Fintype.card ι : ℝ) * ε x := by
      calc
        Δ x ≤ ∑ _ : ι, ε x := Finset.sum_le_sum (fun i _ => h i)
        _ = _ := by simp
    have hε := (lt_div_iff₀ hc).mp (hεBounds x hx).2
    dsimp [c] at hε
    nlinarith [(hεBounds x hx).1]
  let w (i : ι) (x : Rn n) := smoothStep k (δ i x - ε x)
  have hwNonneg (i : ι) (x : Rn n) : 0 ≤ w i x := smoothStep_nonneg k _
  have hwZero (i : ι) (x : Rn n) (hx : x ∈ Ω) (hxU : x ∉ U i) :
      w i =ᶠ[𝓝 x] fun _ => 0 := by
    have hδx : δ i x = 0 := by
      change x ∈ {y | δ i y = 0}
      rwa [hδZero i]
    have hCont : ContinuousAt (fun y => δ i y - ε y) x :=
      (hδCont i).continuousAt.sub (hεDiff.continuousOn.continuousAt (hΩ.mem_nhds hx))
    have hNeg : δ i x - ε x ∈ Iio (0 : ℝ) := by
      change δ i x - ε x < 0
      rw [hδx, zero_sub]
      exact neg_lt_zero.mpr (hεBounds x hx).1
    filter_upwards [hCont.tendsto.eventually (isOpen_Iio.mem_nhds hNeg)] with y hy
    exact (smoothStep_eq_zero_iff k _).mpr (mem_Iio.mp hy).le
  have hwDef (i : ι) : S.DefinableMap Ω (w i) :=
    S.definable_comp (definableMap_sub (S.definable_restrict (subset_univ Ω) hΩDef (hδDef i)) hεDef)
      (S.definableMap_smoothStep k) (mapsTo_univ _ _)
  have hwDiff (i : ι) : ContDiffOn ℝ k (w i) Ω := by
    intro x hx
    by_cases hxU : x ∈ U i
    · have hδ : ContDiffAt ℝ k (δ i) x := (hδDiff i).contDiffAt (by
        simpa only [compl_compl] using (hU i).mem_nhds hxU)
      have hε : ContDiffAt ℝ k ε x := hεDiff.contDiffAt (hΩ.mem_nhds hx)
      exact ((contDiff_smoothStep k).contDiffAt.comp x (hδ.sub hε)).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (hwZero i x hx hxU)).contDiffWithinAt
  let W (x : Rn n) := ∑ i, w i x
  have hWPos (x : Rn n) (hx : x ∈ Ω) : 0 < W x := by
    obtain ⟨i, hi⟩ := hExists x hx
    have hwPos : 0 < w i x := (hwNonneg i x).lt_of_ne
      (fun he => (not_le_of_gt (sub_pos.mpr hi)) ((smoothStep_eq_zero_iff k _).mp he.symm))
    exact Finset.sum_pos' (fun j _ => hwNonneg j x) ⟨i, Finset.mem_univ _, hwPos⟩
  have hWDef : S.DefinableMap Ω W := definableMap_finset_sum (S := S) (A := Ω) hΩDef Finset.univ
    (fun j _ => hwDef j)
  have hWDiff : ContDiffOn ℝ k W Ω := ContDiffOn.sum (fun j _ => hwDiff j)
  let φ (i : ι) (x : Rn n) := w i x / W x
  have hWNe (x : Rn n) (hx : x ∈ Ω) : W x ≠ 0 := (hWPos x hx).ne'
  refine ⟨φ, fun i => ⟨definableMap_div (hwDef i) hWDef hWNe, (hwDiff i).div hWDiff hWNe⟩, ?_, ?_, ?_⟩
  · intro i x hx
    exact ⟨div_nonneg (hwNonneg i x) (hWPos x hx).le, (div_le_one (hWPos x hx)).mpr
      (Finset.single_le_sum (fun j _ => hwNonneg j x) (Finset.mem_univ i))⟩
  · intro x hx
    change (∑ i, w i x / W x) = 1
    rw [← Finset.sum_div]
    exact div_self (hWNe x hx)
  · intro i x hx hxU
    filter_upwards [hwZero i x hx hxU] with y hy
    change w i y / W y = 0
    rw [show w i y = 0 from hy, zero_div]

end LeanOMIN.OMinStructure
