import LeanOMIN.Chapter6.SmoothCells
import LeanOMIN.Ominimal.LinearAlgebra
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Semicontinuity.Basic

open Set Function

namespace LeanOMIN

theorem dotProduct_self_nonnegative {n : ℕ} (v : Rn n) : 0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem norm_sq_le_dotProduct_self {n : ℕ} (v : Rn n) : ‖v‖ ^ 2 ≤ dotProduct v v := by
  have hNonneg := dotProduct_self_nonnegative v
  rw [← Real.sq_sqrt hNonneg, sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)]
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, Real.sq_sqrt hNonneg]
  simpa only [dotProduct, pow_two] using
    Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)

theorem contDiff_dotProduct_self {n : ℕ} (k : ℕ) :
    ContDiff ℝ k (fun v : Rn n => dotProduct v v) := by
  unfold dotProduct
  apply ContDiff.sum
  intro i _
  have hEval := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff (n := (k : WithTop ℕ∞))
  exact hEval.mul hEval

/-- A nonnegative definable smooth function with compact sublevel sets. -/
structure DefinableSmoothExhaustion (S : OMinStructure) (k : ℕ) {n : ℕ} (U : Set (Rn n)) where
  definable_domain : S.Definable U
  energy : Rn n → ℝ
  definable_energy : S.DefinableMap U energy
  contDiffOn_energy : ContDiffOn ℝ k energy U
  energy_nonneg : ∀ x ∈ U, 0 ≤ energy x
  isCompact_sublevel : ∀ r : ℝ, IsCompact {x ∈ U | energy x ≤ r}

namespace DefinableSmoothExhaustion

open OMinStructure

variable {S : OMinStructure} {k n : ℕ} {U : Set (Rn n)}

/-- The point has a constant exhaustion. -/
def zero (S : OMinStructure) (k : ℕ) : DefinableSmoothExhaustion S k (univ : Set (Rn 0)) where
  definable_domain := S.definable_univ
  energy := fun _ => 0
  definable_energy := S.definable_const _ 0 S.definable_univ
  contDiffOn_energy := contDiffOn_const
  energy_nonneg := fun _ _ => le_rfl
  isCompact_sublevel _ := (Set.Subsingleton.finite (fun _ _ _ _ => Subsingleton.elim _ _)).isCompact

/-- On a closed definable set the Euclidean squared length is a smooth exhaustion. -/
noncomputable def of_isClosed (S : OMinStructure) (k : ℕ) {n : ℕ} {U : Set (Rn n)}
    (hU : S.Definable U) (hClosed : IsClosed U) : DefinableSmoothExhaustion S k U where
  definable_domain := hU
  energy := fun x => dotProduct x x
  definable_energy := by
    have hId : S.DefinableMap U id :=
      S.definableMap_coordinateEmbedding (Embedding.refl (Fin n)) hU
    exact definableMap_dotProduct (S := S) (A := U) hU hId hId
  contDiffOn_energy := (contDiff_dotProduct_self k).contDiffOn
  energy_nonneg := fun x _ => dotProduct_self_nonnegative x
  isCompact_sublevel r := by
    let M := max r 0 + 1
    have hK : IsClosed {x ∈ U | dotProduct x x ≤ r} :=
      hClosed.inter (isClosed_Iic.preimage (contDiff_dotProduct_self k).continuous)
    refine (isCompact_closedBall (0 : Rn n) M).of_isClosed_subset hK ?_
    intro x hx
    have hxSq := (norm_sq_le_dotProduct_self x).trans hx.2
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [M]
    nlinarith [sq_nonneg (‖x‖ - 1 / 2), le_max_left r 0]

private theorem contDiff_prefix {n k : ℕ} :
    ContDiff ℝ k (fun z : Rn (n + 1) => (splitAtEquiv n 1 z).1) :=
  contDiff_pi.mpr fun i => (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (n + 1) => ℝ) (Fin.castAdd 1 i)).contDiff

private theorem contDiff_height {n k : ℕ} :
    ContDiff ℝ k (fun z : Rn (n + 1) => rn1ToScalar (splitAtEquiv n 1 z).2) :=
  (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (n + 1) => ℝ) (Fin.natAdd n 0)).contDiff

private theorem mem_fullBand_iff_prefix_mem (z : Rn (n + 1)) :
    z ∈ fullBand U ↔ (splitAtEquiv n 1 z).1 ∈ U := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (splitAtEquiv n 1).symm.surjective z
  rw [Equiv.apply_symm_apply, splitAtEquiv_symm_apply, fin_append_mem_fullBand]

/-- A line factor can be added by adding the square of its coordinate. -/
noncomputable def fullBand (E : DefinableSmoothExhaustion S k U) :
    DefinableSmoothExhaustion S k (LeanOMIN.fullBand U) := by
  let base : Rn (n + 1) → Rn n := fun z => (splitAtEquiv n 1 z).1
  let height : Rn (n + 1) → ℝ := fun z => rn1ToScalar (splitAtEquiv n 1 z).2
  let f : Rn (n + 1) → ℝ := fun z => E.energy (base z) + height z ^ 2
  have hB := S.definableFullBand E.definable_domain
  have hMap : MapsTo base (LeanOMIN.fullBand U) U := fun z hz => (mem_fullBand_iff_prefix_mem z).mp hz
  have hb : S.DefinableMap (LeanOMIN.fullBand U) base :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb 1) hB
  have ht : S.DefinableMap (LeanOMIN.fullBand U) height :=
    S.definable_restrict (subset_univ _) hB (S.definableCoordinateEval (Fin.natAdd n 0))
  have hf : ContDiffOn ℝ k f (LeanOMIN.fullBand U) :=
    (E.contDiffOn_energy.comp contDiff_prefix.contDiffOn hMap).add (contDiff_height.pow 2).contDiffOn
  refine ⟨hB, f, ?_, hf, ?_, ?_⟩
  · simpa only [f, pow_two] using definableMap_add (S.definable_comp hb E.definable_energy hMap)
      (definableMap_mul ht ht)
  · exact fun z hz => add_nonneg (E.energy_nonneg _ (hMap hz)) (sq_nonneg _)
  · intro r
    let M := max r 0 + 1
    let K := {x ∈ U | E.energy x ≤ r}
    let P := (fun (p : Rn n × Rn 1) => Fin.append p.1 p.2) '' (K ×ˢ Metric.closedBall 0 M)
    have hP : IsCompact P :=
      ((E.isCompact_sublevel r).prod (isCompact_closedBall (0 : Rn 1) M)).image (Fin.continuous_append n 1)
    have hPsub : P ⊆ LeanOMIN.fullBand U := by
      rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
      exact fin_append_mem_fullBand.mpr hxy.1.1
    have he : {z ∈ LeanOMIN.fullBand U | f z ≤ r} = P ∩ f ⁻¹' Iic r := by
      ext z
      constructor
      · rintro ⟨hz, hfz⟩
        have hK : base z ∈ K := ⟨hMap hz, by dsimp [f] at hfz; nlinarith [sq_nonneg (height z)]⟩
        have ht2 : height z ^ 2 ≤ r := by dsimp [f] at hfz; linarith [E.energy_nonneg _ (hMap hz)]
        have htM : |height z| ≤ M := by
          rw [abs_le]
          constructor <;> by_contra! h <;> dsimp [M] at h <;>
            nlinarith [le_max_left r 0, le_max_right r 0, sq_nonneg (height z - 1), sq_nonneg (height z + 1)]
        have hBall : (splitAtEquiv n 1 z).2 ∈ Metric.closedBall (0 : Rn 1) M := by
          rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonempty]
          intro i
          have hi : i = 0 := Fin.eq_zero i
          subst i
          simpa only [height, rn1ToScalar, Real.norm_eq_abs] using htM
        refine ⟨⟨(base z, (splitAtEquiv n 1 z).2), ⟨hK, hBall⟩, ?_⟩, hfz⟩
        change Fin.append (splitAtEquiv n 1 z).1 (splitAtEquiv n 1 z).2 = z
        rw [← splitAtEquiv_symm_apply]
        exact (splitAtEquiv n 1).symm_apply_apply z
      · exact fun hz => ⟨hPsub hz.1, hz.2⟩
    rw [he]
    exact (hf.continuousOn.mono hPsub).lowerSemicontinuousOn.isCompact_inter_preimage_Iic hP r

/-- Intersecting with the locus where a smooth scalar map is positive
preserves existence of an exhaustion. The reciprocal is a barrier at its zero set. -/
noncomputable def restrictPositive (E : DefinableSmoothExhaustion S k U) {f : Rn n → ℝ}
    (hf : S.DefinableMap U f) (hfs : ContDiffOn ℝ k f U) :
    DefinableSmoothExhaustion S k {x ∈ U | 0 < f x} := by
  let V := {x ∈ U | 0 < f x}
  let g (x : Rn n) := E.energy x + 1 / f x
  have hV : S.Definable V :=
    S.definable_lt_of_definableMaps (S.definable_const U 0 E.definable_domain) hf
  have hSub : V ⊆ U := fun _ hx => hx.1
  have hnz : ∀ x ∈ V, f x ≠ 0 := fun _ hx => ne_of_gt hx.2
  have hg : ContDiffOn ℝ k g V := (E.contDiffOn_energy.mono hSub).add
    (contDiffOn_const.div (hfs.mono hSub) hnz)
  refine ⟨hV, g, ?_, hg, ?_, ?_⟩
  · exact definableMap_add (S.definable_restrict hSub hV E.definable_energy)
      (definableMap_div (S.definable_const V 1 hV) (S.definable_restrict hSub hV hf) hnz)
  · exact fun x hx => add_nonneg (E.energy_nonneg x hx.1) (div_nonneg zero_le_one hx.2.le)
  · intro r
    let K := {x ∈ U | E.energy x ≤ r}
    let c := 1 / (max r 0 + 1)
    let P := K ∩ f ⁻¹' Ici c
    have hc : 0 < c := by dsimp [c]; positivity
    have hK : IsCompact K := E.isCompact_sublevel r
    have hKU : K ⊆ U := fun _ hx => hx.1
    have hP : IsCompact P :=
      (hfs.continuousOn.mono hKU).upperSemicontinuousOn.isCompact_inter_preimage_Ici hK c
    have hPV : P ⊆ V := fun _ hx => ⟨hx.1.1, hc.trans_le hx.2⟩
    have he : {x ∈ V | g x ≤ r} = P ∩ g ⁻¹' Iic r := by
      ext x
      constructor
      · rintro ⟨hx, hgx⟩
        have hrec : 0 < 1 / f x := div_pos zero_lt_one hx.2
        have hgx' : E.energy x + 1 / f x ≤ r := hgx
        have hEx : E.energy x ≤ r := by linarith
        have hfrec : 1 / f x ≤ max r 0 + 1 := by linarith [E.energy_nonneg x hx.1, le_max_left r 0]
        have hfc : c ≤ f x := by
          have hM : 0 < max r 0 + 1 := by positivity
          exact (div_le_iff₀ hM).2 (by simpa only [mul_comm] using (div_le_iff₀ hx.2).1 hfrec)
        exact ⟨⟨⟨hx.1, hEx⟩, hfc⟩, hgx⟩
      · exact fun hx => ⟨hPV hx.1, hx.2⟩
    rw [he]
    exact (hg.continuousOn.mono hPV).lowerSemicontinuousOn.isCompact_inter_preimage_Iic hP r

private def bandPrefix (z : Rn (n + 1)) : Rn n :=
  (splitAtEquiv n 1 z).1

private def bandHeight (z : Rn (n + 1)) : ℝ :=
  rn1ToScalar (splitAtEquiv n 1 z).2

private theorem definableMap_bandHeight (hU : S.Definable U) :
    S.DefinableMap (LeanOMIN.fullBand U) (bandHeight (n := n)) :=
  S.definable_restrict (subset_univ _) (S.definableFullBand hU)
    (S.definableCoordinateEval (Fin.natAdd n 0))

private theorem definableMap_comp_bandPrefix (hU : S.Definable U) {f : Rn n → ℝ}
    (hf : S.DefinableMap U f) : S.DefinableMap (LeanOMIN.fullBand U) (f ∘ bandPrefix) :=
  S.definable_comp
    (S.definableMap_coordinateEmbedding (Fin.castAddEmb 1) (S.definableFullBand hU)) hf
    (fun z hz => (mem_fullBand_iff_prefix_mem z).mp hz)

private theorem contDiffOn_comp_bandPrefix {f : Rn n → ℝ} (hf : ContDiffOn ℝ k f U) :
    ContDiffOn ℝ k (f ∘ bandPrefix) (LeanOMIN.fullBand U) :=
  hf.comp contDiff_prefix.contDiffOn (fun z hz => (mem_fullBand_iff_prefix_mem z).mp hz)

private theorem eq_halfInfiniteBand (f : Rn n → ℝ) :
    {z ∈ LeanOMIN.fullBand U | 0 < bandHeight z - (f ∘ bandPrefix) z} =
      LeanOMIN.halfInfiniteBand U f := by
  ext z
  obtain ⟨⟨x, y⟩, rfl⟩ := (splitAtEquiv n 1).symm.surjective z
  rw [splitAtEquiv_symm_apply]
  simpa only [bandHeight, bandPrefix, comp_apply, splitAtEquiv_fin_append, mem_setOf_eq,
    sub_pos, fin_append_mem_fullBand, scalarToRn1_rn1ToScalar] using
    (fin_append_mem_halfInfiniteBand (A := U) (f := f) (x := x) (t := rn1ToScalar y)).symm

private theorem eq_belowBand (f : Rn n → ℝ) :
    {z ∈ LeanOMIN.fullBand U | 0 < (f ∘ bandPrefix) z - bandHeight z} =
      LeanOMIN.belowBand U f := by
  ext z
  obtain ⟨⟨x, y⟩, rfl⟩ := (splitAtEquiv n 1).symm.surjective z
  rw [splitAtEquiv_symm_apply]
  simpa only [bandHeight, bandPrefix, comp_apply, splitAtEquiv_fin_append, mem_setOf_eq,
    sub_pos, fin_append_mem_fullBand, scalarToRn1_rn1ToScalar] using
    (fin_append_mem_belowBand (A := U) (g := f) (x := x) (t := rn1ToScalar y)).symm

/-- A lower endpoint adds a barrier to the exhaustion. -/
noncomputable def halfInfiniteBand (E : DefinableSmoothExhaustion S k U) {f : Rn n → ℝ}
    (hf : S.DefinableMap U f) (hfs : ContDiffOn ℝ k f U) :
    DefinableSmoothExhaustion S k (LeanOMIN.halfInfiniteBand U f) :=
  eq_halfInfiniteBand f ▸ E.fullBand.restrictPositive
    (definableMap_sub (definableMap_bandHeight E.definable_domain)
      (definableMap_comp_bandPrefix E.definable_domain hf))
    (contDiff_height.contDiffOn.sub (contDiffOn_comp_bandPrefix hfs))

/-- An upper endpoint adds a barrier to the exhaustion. -/
noncomputable def belowBand (E : DefinableSmoothExhaustion S k U) {f : Rn n → ℝ}
    (hf : S.DefinableMap U f) (hfs : ContDiffOn ℝ k f U) :
    DefinableSmoothExhaustion S k (LeanOMIN.belowBand U f) :=
  eq_belowBand f ▸ E.fullBand.restrictPositive
    (definableMap_sub (definableMap_comp_bandPrefix E.definable_domain hf)
      (definableMap_bandHeight E.definable_domain))
    ((contDiffOn_comp_bandPrefix hfs).sub contDiff_height.contDiffOn)

/-- Both endpoints of a bounded band contribute barriers to the exhaustion. -/
noncomputable def boundedBand (E : DefinableSmoothExhaustion S k U) {f g : Rn n → ℝ}
    (hf : S.DefinableMap U f) (hg : S.DefinableMap U g)
    (hfs : ContDiffOn ℝ k f U) (hgs : ContDiffOn ℝ k g U) :
    DefinableSmoothExhaustion S k (LeanOMIN.boundedBand U f g) := by
  let F := E.halfInfiniteBand hf hfs
  have hSub : LeanOMIN.halfInfiniteBand U f ⊆ LeanOMIN.fullBand U := by
    rw [← eq_halfInfiniteBand f]
    exact fun _ hx => hx.1
  have hD := S.definable_restrict hSub F.definable_domain
    (definableMap_sub (definableMap_comp_bandPrefix E.definable_domain hg)
      (definableMap_bandHeight E.definable_domain))
  have hS := ((contDiffOn_comp_bandPrefix hgs).sub contDiff_height.contDiffOn).mono hSub
  have he : {z ∈ LeanOMIN.halfInfiniteBand U f | 0 < (g ∘ bandPrefix) z - bandHeight z} =
      LeanOMIN.boundedBand U f g := by
    ext z
    obtain ⟨⟨x, y⟩, rfl⟩ := (splitAtEquiv n 1).symm.surjective z
    rw [splitAtEquiv_symm_apply]
    simp only [bandHeight, bandPrefix, comp_apply, splitAtEquiv_fin_append, mem_setOf_eq, sub_pos]
    have hLower : Fin.append x y ∈ LeanOMIN.halfInfiniteBand U f ↔ x ∈ U ∧ f x < rn1ToScalar y := by
      simpa only [scalarToRn1_rn1ToScalar] using
        (fin_append_mem_halfInfiniteBand (A := U) (f := f) (x := x) (t := rn1ToScalar y))
    have hBoth : Fin.append x y ∈ LeanOMIN.boundedBand U f g ↔
        x ∈ U ∧ f x < rn1ToScalar y ∧ rn1ToScalar y < g x := by
      simpa only [scalarToRn1_rn1ToScalar] using
        (fin_append_mem_boundedBand (A := U) (f := f) (g := g) (x := x) (t := rn1ToScalar y))
    rw [hLower, hBoth, and_assoc]
  exact he ▸ F.restrictPositive hD hS

end DefinableSmoothExhaustion

namespace IsSmoothCylindricalCell

/-- The recursive free-coordinate chart of a smooth cylindrical cell can
be chosen to have a definable smooth exhaustion. -/
theorem exists_chart_with_exhaustion {S : OMinStructure} {k n : ℕ} {C : CellOf S.Definable n}
    (h : IsSmoothCylindricalCell S k C) :
    ∃ T : SmoothCellChart S k C.shape.dim C.carrier, Nonempty (DefinableSmoothExhaustion S k T.domain) := by
  induction h with
  | zero =>
    exact ⟨SmoothCellChart.ofIsOpen S k S.definable_univ isOpen_univ, ⟨DefinableSmoothExhaustion.zero S k⟩⟩
  | graph _ hf hs ih =>
    obtain ⟨T, E⟩ := ih
    exact ⟨T.graph hf (hs.inChart T), E⟩
  | boundedBand _ hf hg hfs hgs hlt ih =>
    obtain ⟨T, ⟨E⟩⟩ := ih
    refine ⟨T.boundedBand hf hg (hfs.inChart T) (hgs.inChart T) hlt, ?_⟩
    exact ⟨E.boundedBand (S.definable_comp T.definable_param hf T.bijOn_param.mapsTo)
      (S.definable_comp T.definable_param hg T.bijOn_param.mapsTo) (hfs.inChart T) (hgs.inChart T)⟩
  | halfInfiniteBand _ hf hs ih =>
    obtain ⟨T, ⟨E⟩⟩ := ih
    refine ⟨T.halfInfiniteBand hf (hs.inChart T), ?_⟩
    exact ⟨E.halfInfiniteBand (S.definable_comp T.definable_param hf T.bijOn_param.mapsTo) (hs.inChart T)⟩
  | belowBand _ hg hs ih =>
    obtain ⟨T, ⟨E⟩⟩ := ih
    refine ⟨T.belowBand hg (hs.inChart T), ?_⟩
    exact ⟨E.belowBand (S.definable_comp T.definable_param hg T.bijOn_param.mapsTo) (hs.inChart T)⟩
  | fullBand _ ih =>
    obtain ⟨T, ⟨E⟩⟩ := ih
    exact ⟨T.fullBand, ⟨E.fullBand⟩⟩

end IsSmoothCylindricalCell

end LeanOMIN
