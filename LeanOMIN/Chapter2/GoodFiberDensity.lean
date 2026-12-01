import LeanOMIN.Chapter2.CylindricalCells
import LeanOMIN.Chapter2.FiberNeighbors
import LeanOMIN.Chapter2.NonnormalHeight
import Mathlib.Tactic.Linarith

open Set

namespace LeanOMIN

/-- Coste's open-subset consequence of piecewise continuity (Exercise 2.13). -/
def OMinStructure.OpenSubsetContinuity (S : OMinStructure) (m : ℕ) : Prop :=
  ∀ ⦃U : Set (Rn m)⦄ ⦃f : Rn m → ℝ⦄, S.Definable U → S.DefinableMap U f →
    IsOpen U → U.Nonempty →
    ∃ V : Set (Rn m), V ⊆ U ∧ S.Definable V ∧ IsOpen V ∧ V.Nonempty ∧ ContinuousOn f V

/-- Piecewise continuity on recursive cylindrical cells supplies a continuous open piece. -/
theorem OMinStructure.openSubsetContinuity_of_piecewiseContinuity (S : OMinStructure) {m : ℕ}
    (hpc : ∀ ⦃U : Set (Rn m)⦄ ⦃f : Rn m → ℝ⦄, S.Definable U → S.DefinableMap U f →
      ∃ D : CdcdOf S.Definable m, D.AdaptedTo [U] ∧
        (∀ c ∈ D.cells, IsCylindricalCell S c) ∧
        ∀ c ∈ D.cells, c.carrier ⊆ U → ContinuousOn f c.carrier) :
    S.OpenSubsetContinuity m := by
  intro U f hU hf hOpen hNonempty
  obtain ⟨D, hadapt, hCells, hCont⟩ := hpc hU hf
  obtain ⟨x, hxU, c, hc, hdim, hxc⟩ :=
    dense_iff_inter_open.mp (D.dense_fullDimension hCells) U hOpen hNonempty
  have hsub : c.carrier ⊆ U := (hadapt U (by simp) c hc).resolve_right
    (fun hdis => Set.disjoint_left.mp hdis hxc hxU)
  exact ⟨c.carrier, hsub, c.definable, (hCells c hc).isOpen_iff_dimension_eq.mpr hdim,
    ⟨x, hxc⟩, hCont c hc hsub⟩

private theorem normalFiberPoint_of_continuous_gap {m : ℕ} {A : Set (Rn (m + 1))}
    {U : Set (Rn m)} {β lo hi : Rn m → ℝ} {x : Rn m}
    (hU : IsOpen U) (hx : x ∈ U) (hβ : ContinuousOn β U)
    (hlo : ContinuousOn lo U) (hhi : ContinuousOn hi U)
    (hgap : ∀ y ∈ U, lo y < β y ∧ β y < hi y ∧
      ∀ t ∈ realFiber A y, t ≠ β y → t ≤ lo y ∨ hi y ≤ t)
    (htrace : ∀ y ∈ U, β y ∈ realFiber A y ↔ β x ∈ realFiber A x) :
    normalFiberPoint A x (β x) := by
  let r := min (β x - lo x) (hi x - β x) / 2
  have hr : 0 < r := half_pos (lt_min (sub_pos.mpr (hgap x hx).1) (sub_pos.mpr (hgap x hx).2.1))
  have hlo_x : lo x < β x - r := by
    have h := min_le_left (β x - lo x) (hi x - β x)
    dsimp [r] at hr ⊢
    linarith
  have hhi_x : β x + r < hi x := by
    have h := min_le_right (β x - lo x) (hi x - β x)
    dsimp [r] at hr ⊢
    linarith
  let W := (U ∩ β ⁻¹' Metric.ball (β x) r) ∩
    ((U ∩ lo ⁻¹' Iio (β x - r)) ∩ (U ∩ hi ⁻¹' Ioi (β x + r)))
  have hW : IsOpen W :=
    (hβ.isOpen_inter_preimage hU Metric.isOpen_ball).inter
      ((hlo.isOpen_inter_preimage hU isOpen_Iio).inter (hhi.isOpen_inter_preimage hU isOpen_Ioi))
  have hxW : x ∈ W := ⟨⟨hx, Metric.mem_ball_self hr⟩, ⟨hx, hlo_x⟩, ⟨hx, hhi_x⟩⟩
  have heq (y : Rn m) (hy : y ∈ W) (t : ℝ) (ht : t ∈ Metric.ball (β x) r)
      (htA : t ∈ realFiber A y) : t = β y := by
    rw [Real.ball_eq_Ioo] at ht
    by_contra hne
    have hleft : lo y < β x - r := hy.2.1.2
    have hright : β x + r < hi y := hy.2.2.2
    rcases (hgap y hy.1.1).2.2 t htA hne with hlt | hgt
    · exact (not_lt_of_ge hlt) (hleft.trans ht.1)
    · exact (not_lt_of_ge hgt) (ht.2.trans hright)
  refine ⟨W, r, hW, hxW, hr, ?_⟩
  by_cases hxA : β x ∈ realFiber A x
  · refine Or.inr ⟨β, hβ.mono (fun _ hy => hy.1.1), (fun _ hy => hy.1.2), ?_⟩
    intro y hy t ht
    refine ⟨heq y hy t ht, ?_⟩
    rintro rfl
    exact (htrace y hy.1.1).mpr hxA
  · refine Or.inl fun y hy t ht htA => hxA ((htrace y hy.1.1).mp ?_)
    rwa [← heq y hy t ht htA]

private theorem zero_one_eq_of_mem_ball {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (h : a ∈ Metric.ball b (1 / 2)) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · norm_num [Metric.mem_ball, Real.dist_eq] at h
  · norm_num [Metric.mem_ball, Real.dist_eq] at h
  · rfl

/-- Coste 2.9's good locus is dense. The continuity hypothesis concerns the
base dimension, one less than the dimension of the fiber family. -/
theorem OMinStructure.dense_goodFiberLocus (S : OMinStructure) [DefinableRealField S] {m : ℕ}
    (hpc : S.OpenSubsetContinuity m)
    {A : Set (Rn (m + 1))} (hA : S.Definable A)
    (hfin : ∀ y : Rn m, Finite {t : ℝ // Fin.append y (scalarToRn1 t) ∈ A})
    (hbounded : ∀ ⦃y : Rn m⦄ ⦃t : ℝ⦄, Fin.append y (scalarToRn1 t) ∈ A → t ∈ Icc (-1 : ℝ) 1) :
    Dense (goodFiberLocus A) := by
  classical
  let bad := (goodFiberLocus A)ᶜ
  let B := interior bad
  by_contra hD
  have hBne : B.Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro hempty
    apply hD
    rw [dense_iff_closure_eq]
    have h := congrArg (fun s : Set (Rn m) => sᶜ) hempty
    simpa only [B, bad, interior_compl, compl_compl, compl_empty] using h
  have hbad : S.Definable bad := S.definable_compl (S.definableGoodFiberLocus hA hfin hbounded)
  have hB : S.Definable B := S.definableInterior hbad
  obtain ⟨β, hβ, hn⟩ := S.definableNonnormalHeight hA hfin hbounded
  obtain ⟨lo, hi, hlo, hhi, hgap⟩ := S.definableFiberNeighbors hA hbad hβ hfin
  let E := {x | x ∈ bad ∧ β x ∈ realFiber A x}
  have hid : S.DefinableMap bad (fun x : Rn m => x) :=
    S.definableMap_coordinateEmbedding (Function.Embedding.refl (Fin m)) hbad
  have hE : S.Definable E :=
    S.definable_preimageOn (S.definableMap_prodMk hid hβ) (definable_realFiberRelation hA)
  have hEsub : E ⊆ bad := fun _ hx => hx.1
  let χ : Rn m → ℝ := piecewiseOn E (fun _ => 1) (fun _ => 0)
  have hdiff : S.Definable (bad \ E) := S.definable_inter hbad (S.definable_compl hE)
  have hUnion : E ∪ (bad \ E) = bad := by
    ext x
    by_cases hx : x ∈ E
    · exact ⟨fun _ => hEsub hx, fun _ => Or.inl hx⟩
    · simp [hx]
  have hχ : S.DefinableMap bad χ := by
    rw [← hUnion]
    exact S.definable_piecewise (Set.disjoint_left.mpr fun _ hx hy => hy.2 hx) hE hdiff
      (S.definable_const _ 1 hE) (S.definable_const _ 0 hdiff)
  obtain ⟨B₁, hB₁B, hB₁, hB₁open, hB₁ne, hcβ⟩ :=
    hpc hB (S.definable_restrict interior_subset hB hβ) isOpen_interior hBne
  have hB₁bad : B₁ ⊆ bad := hB₁B.trans interior_subset
  obtain ⟨B₂, hB₂B₁, hB₂, hB₂open, hB₂ne, hclo⟩ :=
    hpc hB₁ (S.definable_restrict hB₁bad hB₁ hlo) hB₁open hB₁ne
  have hB₂bad := hB₂B₁.trans hB₁bad
  obtain ⟨B₃, hB₃B₂, hB₃, hB₃open, hB₃ne, hchi⟩ :=
    hpc hB₂ (S.definable_restrict hB₂bad hB₂ hhi) hB₂open hB₂ne
  have hB₃bad := hB₃B₂.trans hB₂bad
  obtain ⟨V, hVB₃, _, hVopen, ⟨x, hxV⟩, hcχ⟩ :=
    hpc hB₃ (S.definable_restrict hB₃bad hB₃ hχ) hB₃open hB₃ne
  have hVbad := hVB₃.trans hB₃bad
  let W := V ∩ χ ⁻¹' Metric.ball (χ x) (1 / 2)
  have hWopen : IsOpen W := hcχ.isOpen_inter_preimage hVopen Metric.isOpen_ball
  have hxW : x ∈ W := ⟨hxV, Metric.mem_ball_self (by norm_num)⟩
  have hWbad : W ⊆ bad := inter_subset_left.trans hVbad
  have hval (y : Rn m) : χ y = 0 ∨ χ y = 1 := by
    by_cases hy : y ∈ E
    · exact Or.inr (piecewiseOn_of_mem hy)
    · exact Or.inl (piecewiseOn_of_not_mem hy)
  have hχ_iff {y : Rn m} (hy : y ∈ bad) : χ y = 1 ↔ β y ∈ realFiber A y := by
    by_cases hyA : β y ∈ realFiber A y
    · have h : y ∈ E := ⟨hy, hyA⟩
      simp [χ, piecewiseOn_of_mem h, hyA]
    · have h : y ∉ E := fun he => hyA he.2
      simp [χ, piecewiseOn_of_not_mem h, hyA]
  have htrace : ∀ y ∈ W, β y ∈ realFiber A y ↔ β x ∈ realFiber A x := by
    intro y hy
    rw [← hχ_iff (hWbad hy), ← hχ_iff (hWbad hxW),
      zero_one_eq_of_mem_ball (hval y) (hval x) hy.2]
  have hWB₃ : W ⊆ B₃ := inter_subset_left.trans hVB₃
  exact (hn x (hWbad hxW)).2
    (normalFiberPoint_of_continuous_gap hWopen hxW
      (hcβ.mono (hWB₃.trans (hB₃B₂.trans hB₂B₁))) (hclo.mono (hWB₃.trans hB₃B₂))
      (hchi.mono hWB₃) (fun y hy => hgap y (hWbad hy)) htrace)

end LeanOMIN
