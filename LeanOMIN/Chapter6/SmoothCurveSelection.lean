import LeanOMIN.Chapter3.CurveSelection
import LeanOMIN.Chapter3.DefinableChoice
import LeanOMIN.Chapter6.OneVariableSmoothness

open Set
open scoped ENNReal

namespace LeanOMIN.OMinStructure

/-- Curve selection with a prescribed finite order of smoothness for positive times. -/
theorem curveSelection_contDiffOn (S : OMinStructure) (k : ℕ) {n : ℕ}
    {A : Set (Rn n)} {b : Rn n} (hA : S.Definable A) (hb : b ∈ closure A) :
    ∃ ε > 0, ∃ γ : ℝ → Rn n,
      S.DefinableMap (Ico (0 : ℝ) ε) γ ∧ ContinuousOn γ (Ico 0 ε) ∧
      γ 0 = b ∧ MapsTo γ (Ioo 0 ε) A ∧ ContDiffOn ℝ k γ (Ioo 0 ε) := by
  obtain ⟨γ, hγ, hCont, hZero, hMap⟩ :=
    S.curveSelection_of_definableChoice (fun h => S.definableChoice_of_cellDecomposition h) hA hb
  have hγ' : S.DefinableMap (Ioo (0 : ℝ) 1) γ :=
    S.definable_restrict Ioo_subset_Ico_self (S.definableIoo 0 1) hγ
  obtain ⟨E, hFin, hSub, hSmooth⟩ :=
    S.exists_finite_contDiffOn_curve k (S.definableIoo 0 1) isOpen_Ioo hγ'
  have hZeroNot : (0 : ℝ) ∈ Eᶜ := fun h => (lt_irrefl (0 : ℝ)) (hSub h).1
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hFin.isClosed.isOpen_compl (0 : ℝ) hZeroNot
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hBall
  let ε := min r 1
  have hε : 0 < ε := lt_min hr zero_lt_one
  have hDom : Ico (0 : ℝ) ε ⊆ Ico 0 1 := Ico_subset_Ico_right (min_le_right r 1)
  have hInt : Ioo (0 : ℝ) ε ⊆ Ioo 0 1 := Ioo_subset_Ioo_right (min_le_right r 1)
  refine ⟨ε, hε, γ, S.definable_restrict hDom (S.definableIco 0 ε) hγ,
    hCont.mono hDom, hZero, fun _ hx => hMap (hInt hx), hSmooth.mono ?_⟩
  intro t ht
  exact ⟨hInt ht, hBall ⟨(neg_lt_zero.mpr hr).trans ht.1, ht.2.trans_le (min_le_left r 1)⟩⟩

end LeanOMIN.OMinStructure
