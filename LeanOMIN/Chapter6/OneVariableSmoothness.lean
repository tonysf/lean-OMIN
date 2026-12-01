import LeanOMIN.Chapter6.DerivativeLocus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Monotone

open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace LeanOMIN

private theorem exists_differentiableAt_of_monotoneOn {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : MonotoneOn f (Ioo a b)) :
    ∃ x ∈ Ioo a b, DifferentiableAt ℝ f x := by
  have hVol : volume (Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo, ENNReal.ofReal_ne_zero_iff]
    exact sub_pos.mpr hab
  have hFreq := frequently_ae_mem_iff.mpr hVol
  obtain ⟨x, hx, hdiff⟩ := (hFreq.and_eventually hf.ae_differentiableWithinAt_of_mem).exists
  exact ⟨x, hx, (hdiff hx).differentiableAt (isOpen_Ioo.mem_nhds hx)⟩

namespace OMinStructure

/-- Coste 6.4 over the reals. A definable real function on an open definable
domain is differentiable outside a finite set. -/
theorem finite_not_differentiableAt (S : OMinStructure) {A : Set ℝ} {f : ℝ → ℝ}
    (hA : DefinableSetOf S.Definable A) (hOpen : IsOpen A) (hf : S.DefinableMap A f) :
    {x ∈ A | ¬ DifferentiableAt ℝ f x}.Finite := by
  let bad := {x ∈ A | ¬ DifferentiableAt ℝ f x}
  have he : bad = A ∩ {x ∈ A | DifferentiableAt ℝ f x}ᶜ := by
    ext x
    simp only [bad, mem_setOf_eq, mem_inter_iff, mem_compl_iff, and_congr_right_iff]
    intro hx
    simp only [hx, true_and]
  have hbad : DefinableSetOf S.Definable bad := by
    rw [he]
    exact S.definable_inter hA (S.definable_compl (S.definableDifferentiableAtLocus hA hOpen hf))
  rcases S.definableSubsetRealFiniteOrContainsIoo hbad with hfinite | ⟨a, b, hab, hJ⟩
  · exact hfinite
  have hJf := S.definable_restrict (fun _ hx => (hJ hx).1) (S.definableIoo a b) hf
  obtain ⟨u, v, huv, hUV, _, hOrder⟩ := coste22_exists_continuous_const_or_strictMonotoneOn_Ioo hab hJf
  have hExists : ∃ x ∈ Ioo u v, DifferentiableAt ℝ f x := by
    rcases hOrder with hMono | hAnti | hConst
    · exact exists_differentiableAt_of_monotoneOn huv hMono.monotoneOn
    · have hNeg : MonotoneOn (-f) (Ioo u v) :=
        fun _ hx _ hy hxy => neg_le_neg (hAnti.antitoneOn hx hy hxy)
      obtain ⟨x, hx, hd⟩ := exists_differentiableAt_of_monotoneOn huv hNeg
      exact ⟨x, hx, by simpa only [neg_neg] using hd.neg⟩
    · apply exists_differentiableAt_of_monotoneOn huv
      intro x hx y hy _
      exact (hConst ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩).le
  obtain ⟨x, hx, hd⟩ := hExists
  exact ((hJ (hUV hx)).2 hd).elim

/-- Outside a finite set the two extended-real one-sided limits coincide at a real value. -/
theorem finite_not_equal_oneSidedDerivatives (S : OMinStructure) {A : Set ℝ} {f : ℝ → ℝ}
    (hA : DefinableSetOf S.Definable A) (hOpen : IsOpen A) (hf : S.DefinableMap A f) :
    {x ∈ A | ¬ ∃ d : ℝ,
      Tendsto (fun y => (slope f x y : EReal)) (𝓝[<] x) (𝓝 (d : EReal)) ∧
      Tendsto (fun y => (slope f x y : EReal)) (𝓝[>] x) (𝓝 (d : EReal))}.Finite := by
  apply (S.finite_not_differentiableAt hA hOpen hf).subset
  rintro x ⟨hx, hFail⟩
  refine ⟨hx, fun hd => hFail ?_⟩
  have h := hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt
  exact ⟨deriv f x, EReal.tendsto_coe.mpr h.1, EReal.tendsto_coe.mpr h.2⟩

/-- Coste 6.5 for scalar functions. For every finite order, removing a finite
set leaves an open set on which the function is of that differentiability class. -/
theorem exists_finite_contDiffOn (S : OMinStructure) (k : ℕ) {A : Set ℝ} {f : ℝ → ℝ}
    (hA : DefinableSetOf S.Definable A) (hOpen : IsOpen A) (hf : S.DefinableMap A f) :
    ∃ E : Set ℝ, E.Finite ∧ E ⊆ A ∧ ContDiffOn ℝ k f (A \ E) := by
  induction k generalizing A f with
  | zero =>
    let bad := {x ∈ A | ¬ DifferentiableAt ℝ f x}
    refine ⟨bad, S.finite_not_differentiableAt hA hOpen hf, fun _ hx => hx.1, ?_⟩
    apply contDiffOn_zero.mpr
    intro x hx
    have hd : DifferentiableAt ℝ f x := not_not.mp fun h => hx.2 ⟨hx.1, h⟩
    exact hd.continuousAt.continuousWithinAt
  | succ k ih =>
    let bad := {x ∈ A | ¬ DifferentiableAt ℝ f x}
    let U := {x ∈ A | DifferentiableAt ℝ f x}
    have hbad : bad.Finite := S.finite_not_differentiableAt hA hOpen hf
    have he : A \ bad = U := by
      ext x
      simp [bad, U]
    have hUopen : IsOpen U := he ▸ hOpen.sdiff hbad.isClosed
    have hU := S.definableDifferentiableAtLocus hA hOpen hf
    have hderiv := S.definableMap_deriv hA hOpen hf
    obtain ⟨E, hE, hEU, hDiff⟩ := ih hU hUopen hderiv
    refine ⟨bad ∪ E, hbad.union hE, union_subset (fun _ hx => hx.1) (hEU.trans fun _ hx => hx.1), ?_⟩
    rw [← diff_diff, he]
    change ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) f (U \ E)
    apply (contDiffOn_succ_iff_deriv_of_isOpen (hUopen.sdiff hE.isClosed)).mpr
    refine ⟨fun x hx => hx.1.2.differentiableWithinAt, by simp, hDiff⟩

/-- Finite-dimensional definable curves are `C^k` away from finitely many
parameter values, for each finite `k`. -/
theorem exists_finite_contDiffOn_curve (S : OMinStructure) (k : ℕ) {n : ℕ} {A : Set ℝ}
    {f : ℝ → Rn n} (hA : DefinableSetOf S.Definable A) (hOpen : IsOpen A) (hf : S.DefinableMap A f) :
    ∃ E : Set ℝ, E.Finite ∧ E ⊆ A ∧ ContDiffOn ℝ k f (A \ E) := by
  choose E hFin hSub hDiff using fun i : Fin n =>
    S.exists_finite_contDiffOn k hA hOpen
      (S.definable_comp hf (S.definableCoordinateEval i) (mapsTo_univ _ _))
  refine ⟨⋃ i, E i, finite_iUnion hFin, iUnion_subset hSub, contDiffOn_pi.mpr ?_⟩
  intro i
  exact (hDiff i).mono fun _ hx => ⟨hx.1, fun h => hx.2 (mem_iUnion_of_mem i h)⟩

end OMinStructure

end LeanOMIN
