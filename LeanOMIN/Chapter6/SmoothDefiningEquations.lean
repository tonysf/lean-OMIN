import LeanOMIN.Chapter6.SmoothCutoff
import LeanOMIN.Chapter6.SmoothExhaustion
import LeanOMIN.Chapter3.DefinablePaths
import Mathlib.LinearAlgebra.Matrix.DotProduct

open Set Function Filter
open scoped Topology

namespace LeanOMIN

namespace SmoothCellChart

/-- A carrier with a smooth exhaustion of its free-coordinate domain has a
bounded definable equation smooth off its missing boundary. The equation
uses the residual from the free-coordinate graph. -/
theorem exists_definable_smooth_defining_equation {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}
    (T : SmoothCellChart S k d A) (E : DefinableSmoothExhaustion S k T.domain) :
    ∃ f : Rn n → ℝ, S.DefinableMap (univ : Set (Rn n)) f ∧
      ContDiffOn ℝ k f (closure A \ A)ᶜ ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ {x | f x = 0} = A := by
  let U := T.coord ⁻¹' T.domain
  let base : Rn n → Rn n := T.param ∘ T.coord
  let residual (x : Rn n) := x - base x
  let Q (x : Rn n) := (1 + E.energy (T.coord x)) * dotProduct (residual x) (residual x)
  let f := piecewiseOn U (smoothStep k ∘ Q) (fun _ => 1)
  have hUDef : S.Definable U := S.definable_preimage_coordinateEmbedding T.coordinates T.definable_domain
  have hUOpen : IsOpen U := T.isOpen_domain.preimage T.contDiff_coord.continuous
  have hCoordMap : MapsTo T.coord U T.domain := fun _ hx => hx
  have hCoordDef := T.definable_coord hUDef
  have hADom : A ⊆ U := T.coord_mapsTo
  have hBaseMap : MapsTo base U A := T.bijOn_param.mapsTo.comp hCoordMap
  have hBaseDef : S.DefinableMap U base := S.definable_comp hCoordDef T.definable_param hCoordMap
  have hBase : ContDiffOn ℝ k base U := T.contDiffOn_param.comp T.contDiff_coord.contDiffOn hCoordMap
  have hRes : ContDiffOn ℝ k residual U := contDiffOn_id.sub hBase
  have hResDef : S.DefinableMap U residual := by
    have hId : S.DefinableMap U id :=
      S.definableMap_coordinateEmbedding (Embedding.refl (Fin n)) hUDef
    apply OMinStructure.definableMap_of_coordinateRn (S := S) (A := U) hUDef
    intro i
    exact OMinStructure.definableMap_sub (S.definableMap_coordinate hId i)
      (S.definableMap_coordinate hBaseDef i)
  have hEnergy : ContDiffOn ℝ k (E.energy ∘ T.coord) U :=
    E.contDiffOn_energy.comp T.contDiff_coord.contDiffOn hCoordMap
  have hEnergyDef : S.DefinableMap U (E.energy ∘ T.coord) :=
    S.definable_comp hCoordDef E.definable_energy hCoordMap
  have hQ : ContDiffOn ℝ k Q U :=
    (contDiffOn_const.add hEnergy).mul ((contDiff_dotProduct_self k).comp_contDiffOn hRes)
  have hQDef : S.DefinableMap U Q :=
    OMinStructure.definableMap_mul
      (OMinStructure.definableMap_add (S.definable_const U (1 : ℝ) hUDef) hEnergyDef)
      (OMinStructure.definableMap_dotProduct (S := S) (A := U) hUDef hResDef hResDef)
  have hFDef : S.DefinableMap (univ : Set (Rn n)) f := by
    simpa only [union_compl_self] using S.definable_piecewise (A := U) (B := Uᶜ) disjoint_compl_right hUDef
      (S.definable_compl hUDef) (S.definable_comp hQDef (S.definableMap_smoothStep k) (mapsTo_univ _ _))
      (S.definable_const Uᶜ (1 : ℝ) (S.definable_compl hUDef))
  have hFOn : ContDiffOn ℝ k f U :=
    ((contDiff_smoothStep k).comp_contDiffOn hQ).congr (fun _ hx => piecewiseOn_of_mem hx)
  have hFAtOutside (x : Rn n) (hx : x ∈ (closure A \ A)ᶜ) (hxU : x ∉ U) :
      f =ᶠ[𝓝 x] fun _ => 1 := by
    have hxCl : x ∉ closure A := fun hc => hx ⟨hc, fun ha => hxU (hADom ha)⟩
    obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hxCl)
    let η := δ / 2
    have hη : 0 < η := half_pos hδ
    let K := {z ∈ T.domain | E.energy z ≤ 1 / η ^ 2}
    have hK : IsClosed K := (E.isCompact_sublevel _).isClosed
    have hxK : x ∈ T.coord ⁻¹' Kᶜ := fun h => hxU h.1
    have hNearK := (hK.isOpen_compl.preimage T.contDiff_coord.continuous).mem_nhds hxK
    filter_upwards [Metric.ball_mem_nhds x hη, hNearK] with y hyBall hyK
    by_cases hyU : y ∈ U
    · rw [show f y = smoothStep k (Q y) from piecewiseOn_of_mem hyU]
      apply smoothStep_eq_one
      have hAway : δ ≤ dist x (base y) := by
        by_contra! h
        have hIn : base y ∈ Metric.ball x δ := by simpa only [Metric.mem_ball, dist_comm] using h
        exact hBall hIn (subset_closure (hBaseMap hyU))
      have hTri := dist_triangle x y (base y)
      rw [dist_comm x y] at hTri
      have hDist : η ≤ ‖residual y‖ := by
        have hyClose := Metric.mem_ball.mp hyBall
        change η ≤ ‖y - base y‖
        rw [← dist_eq_norm]
        dsimp [η] at *
        linarith
      have hSq : η ^ 2 ≤ dotProduct (residual y) (residual y) :=
        ((sq_le_sq₀ hη.le (norm_nonneg _)).2 hDist).trans (norm_sq_le_dotProduct_self _)
      have hEnergyNonneg := E.energy_nonneg _ (hCoordMap hyU)
      by_contra! h
      have hScale : (1 + E.energy (T.coord y)) * η ^ 2 ≤ Q y :=
        mul_le_mul_of_nonneg_left hSq (add_nonneg zero_le_one hEnergyNonneg)
      have hEnergyLe : E.energy (T.coord y) ≤ 1 / η ^ 2 := by
        apply (le_div_iff₀ (pow_pos hη _)).mpr
        exact ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg η)).trans
          hScale).trans h.le
      exact hyK ⟨hCoordMap hyU, hEnergyLe⟩
    · exact piecewiseOn_of_not_mem hyU
  refine ⟨f, hFDef, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxU : x ∈ U
    · exact (hFOn.contDiffAt (hUOpen.mem_nhds hxU)).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (hFAtOutside x hx hxU)).contDiffWithinAt
  · intro x
    by_cases hx : x ∈ U
    · rw [show f x = smoothStep k (Q x) from piecewiseOn_of_mem hx]
      exact ⟨smoothStep_nonneg k _, smoothStep_le_one k _⟩
    · rw [show f x = 1 from piecewiseOn_of_not_mem hx]
      exact ⟨zero_le_one, le_rfl⟩
  · ext x
    change f x = 0 ↔ x ∈ A
    by_cases hx : x ∈ U
    · have hEnergyPos : 0 < 1 + E.energy (T.coord x) :=
        add_pos_of_pos_of_nonneg zero_lt_one (E.energy_nonneg _ (hCoordMap hx))
      rw [show f x = smoothStep k (Q x) from piecewiseOn_of_mem hx, smoothStep_eq_zero_iff]
      constructor
      · intro h
        have hResNonneg := dotProduct_self_nonnegative (residual x)
        have hResZero : dotProduct (residual x) (residual x) = 0 := by
          apply le_antisymm _ hResNonneg
          by_contra! hPos
          exact (not_lt_of_ge h) (mul_pos hEnergyPos hPos)
        have he : x = base x := sub_eq_zero.mp (dotProduct_self_eq_zero.mp hResZero)
        exact he.symm ▸ hBaseMap hx
      · intro hxA
        have he : base x = x := T.rightInvOn_coord hxA
        simp only [Q, residual, he, sub_self, zero_dotProduct, mul_zero, le_refl]
    · rw [show f x = 1 from piecewiseOn_of_not_mem hx]
      exact ⟨fun h => (one_ne_zero h).elim, fun h => (hx (hADom h)).elim⟩

end SmoothCellChart

/-- Coste 6.16 for a smooth cylindrical cell. Its free coordinates give a
bounded definable equation of full order `k` off the missing boundary. -/
theorem IsSmoothCylindricalCell.exists_definable_smooth_defining_equation {S : OMinStructure} {k n : ℕ}
    {C : CellOf S.Definable n} (hC : IsSmoothCylindricalCell S k C) :
    ∃ f : Rn n → ℝ, S.DefinableMap (univ : Set (Rn n)) f ∧
      ContDiffOn ℝ k f (closure C.carrier \ C.carrier)ᶜ ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      {x | f x = 0} = C.carrier := by
  obtain ⟨T, ⟨E⟩⟩ := hC.exists_chart_with_exhaustion
  exact T.exists_definable_smooth_defining_equation E

/-- Products of bounded defining equations give an equation for a finite union. -/
theorem OMinStructure.exists_smooth_defining_equation_sUnion_list (S : OMinStructure)
    {k n : ℕ} {U : Set (Rn n)} {L : List (Set (Rn n))}
    (hL : ∀ A ∈ L, ∃ f : Rn n → ℝ, S.DefinableMap (univ : Set (Rn n)) f ∧
      ContDiffOn ℝ k f U ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ {x | f x = 0} = A) :
    ∃ f : Rn n → ℝ, S.DefinableMap (univ : Set (Rn n)) f ∧ ContDiffOn ℝ k f U ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ {x | f x = 0} = ⋃₀ {A | A ∈ L} := by
  induction L with
  | nil =>
    refine ⟨fun _ => 1, S.definable_const _ 1 S.definable_univ, contDiffOn_const,
      fun _ => ⟨zero_le_one, le_rfl⟩, ?_⟩
    simp
  | cons A L ih =>
    obtain ⟨f, hf, hfSmooth, hfBounds, hfZeros⟩ := hL A List.mem_cons_self
    obtain ⟨g, hg, hgSmooth, hgBounds, hgZeros⟩ := ih (fun B hB => hL B (List.mem_cons_of_mem _ hB))
    refine ⟨fun x => f x * g x, OMinStructure.definableMap_mul hf hg, hfSmooth.mul hgSmooth, ?_, ?_⟩
    · intro x
      exact ⟨mul_nonneg (hfBounds x).1 (hgBounds x).1,
        (mul_le_mul (hfBounds x).2 (hgBounds x).2 (hgBounds x).1 zero_le_one).trans_eq (one_mul _)⟩
    · ext x
      have hF : f x = 0 ↔ x ∈ A := by rw [← hfZeros]; rfl
      have hG : g x = 0 ↔ x ∈ ⋃₀ {B | B ∈ L} := by rw [← hgZeros]; rfl
      change f x * g x = 0 ↔ x ∈ ⋃₀ {B | B ∈ A :: L}
      rw [mul_eq_zero, hF, hG]
      constructor
      · rintro (hx | hx)
        · exact mem_sUnion.mpr ⟨A, List.mem_cons_self, hx⟩
        · obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
          exact mem_sUnion.mpr ⟨B, List.mem_cons_of_mem _ hB, hxB⟩
      · rintro ⟨B, hB, hxB⟩
        rcases List.mem_cons.mp hB with rfl | hB
        · exact Or.inl hxB
        · exact Or.inr (mem_sUnion.mpr ⟨B, hB, hxB⟩)

end LeanOMIN
