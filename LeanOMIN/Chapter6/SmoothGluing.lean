import LeanOMIN.Chapter6.SmoothPartitionOfUnity

open Set Function Filter
open scoped BigOperators Topology

namespace LeanOMIN.OMinStructure

/-- Local definable smooth maps on a finite open cover can be combined
while preserving their common values on a prescribed subset. -/
theorem exists_definable_smooth_gluing (S : OMinStructure) (k : ℕ)
    {n m : ℕ} {ι : Type*} [Fintype ι] {Ω A : Set (Rn n)} {U : ι → Set (Rn n)}
    {f : Rn n → Rn m} {g : ι → Rn n → Rn m}
    (hΩDef : S.Definable Ω) (hΩ : IsOpen Ω) (hA : A ⊆ Ω)
    (hUDef : ∀ i, S.Definable (U i)) (hU : ∀ i, IsOpen (U i)) (hCover : Ω ⊆ ⋃ i, U i)
    (hgDef : ∀ i, S.DefinableMap (U i) (g i)) (hg : ∀ i, ContDiffOn ℝ k (g i) (U i))
    (hAgree : ∀ i, EqOn (g i) f (A ∩ U i)) :
    ∃ F : Rn n → Rn m, S.DefinableMap Ω F ∧ ContDiffOn ℝ k F Ω ∧ EqOn F f A := by
  obtain ⟨φ, hφ, _, hSum, hZero⟩ := S.exists_definable_smooth_partitionOfUnity k
    hΩDef hΩ hUDef hU hCover
  let D (i : ι) := Ω ∩ U i
  let w (i : ι) := piecewiseOn (D i) (fun x => φ i x • g i x) (fun _ => 0)
  let F (x : Rn n) := ∑ i, w i x
  have hD (i : ι) : S.Definable (D i) := S.definable_inter hΩDef (hUDef i)
  have hwDef (i : ι) : S.DefinableMap Ω (w i) := by
    let V := Ω \ U i
    have hV : S.Definable V := S.definable_inter hΩDef (S.definable_compl (hUDef i))
    have hDisj : Disjoint (D i) V := Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2
    have hUnion : D i ∪ V = Ω := by
      ext x
      change (x ∈ Ω ∧ x ∈ U i) ∨ (x ∈ Ω ∧ x ∉ U i) ↔ x ∈ Ω
      tauto
    have hDO : D i ⊆ Ω := inter_subset_left
    have hDU : D i ⊆ U i := inter_subset_right
    have hφD := S.definable_restrict hDO (hD i) (hφ i).1
    have hgD := S.definable_restrict hDU (hD i) (hgDef i)
    have hTerm : S.DefinableMap (D i) (fun x => φ i x • g i x) := by
      apply definableMap_of_coordinateRn (S := S) (A := D i) (hD i)
      exact fun j => definableMap_mul hφD (S.definableMap_coordinate hgD j)
    rw [← hUnion]
    exact S.definable_piecewise hDisj (hD i) hV hTerm (S.definable_const V (0 : Rn m) hV)
  have hwDiff (i : ι) : ContDiffOn ℝ k (w i) Ω := by
    intro x hx
    by_cases hxi : x ∈ U i
    · have hDi : IsOpen (D i) := hΩ.inter (hU i)
      have hTerm : ContDiffOn ℝ k (fun y => φ i y • g i y) (D i) :=
        ((hφ i).2.mono inter_subset_left).smul ((hg i).mono inter_subset_right)
      have hTerm' : ContDiffOn ℝ k (w i) (D i) :=
        hTerm.congr (fun _ hy => piecewiseOn_of_mem hy)
      exact (hTerm'.contDiffAt (hDi.mem_nhds ⟨hx, hxi⟩)).contDiffWithinAt
    · have hZero' : w i =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hZero i x hx hxi] with y hy
        by_cases hyD : y ∈ D i
        · rw [show w i y = φ i y • g i y from piecewiseOn_of_mem hyD,
            show φ i y = 0 from hy, zero_smul]
        · exact piecewiseOn_of_not_mem hyD
      exact (contDiffAt_const.congr_of_eventuallyEq hZero').contDiffWithinAt
  refine ⟨F, ?_, ContDiffOn.sum (fun i _ => hwDiff i), ?_⟩
  · apply definableMap_of_coordinateRn (S := S) (A := Ω) hΩDef
    intro j
    have he : (fun x => F x j) = fun x => ∑ i, w i x j := by
      funext x
      exact Finset.sum_apply j _ _
    rw [he]
    exact definableMap_finset_sum (S := S) (A := Ω) hΩDef Finset.univ
      (fun i _ => S.definableMap_coordinate (hwDef i) j)
  · intro x hx
    have hxΩ := hA hx
    calc
      F x = ∑ i, φ i x • f x := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hxi : x ∈ U i
        · rw [show w i x = φ i x • g i x from piecewiseOn_of_mem ⟨hxΩ, hxi⟩]
          rw [hAgree i ⟨hx, hxi⟩]
        · have hz := (hZero i x hxΩ hxi).self_of_nhds
          rw [show w i x = 0 from piecewiseOn_of_not_mem (fun hd : x ∈ D i => hxi hd.2)]
          rw [show φ i x = 0 from hz, zero_smul]
      _ = (∑ i, φ i x) • f x := Finset.sum_smul.symm
      _ = f x := by rw [hSum x hxΩ, one_smul]

end LeanOMIN.OMinStructure
