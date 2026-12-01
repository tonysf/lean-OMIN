import LeanOMIN.Chapter6.DefinableEuclideanDistance

open Set Function

namespace LeanOMIN

private theorem dist_le_euclidean_dist {n : ℕ} (x y : Rn n) :
    dist x y ≤ dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 y) := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [← squaredEuclideanDistance_eq_dist_sq, dist_eq_norm]
  exact norm_sq_le_dotProduct_self _

private theorem exists_dist_lt_of_euclideanDistanceTo_lt {n : ℕ} {C : Set (Rn n)}
    (hC : C.Nonempty) {x : Rn n} {r : ℝ} (h : euclideanDistanceTo C x < r) :
    ∃ z ∈ C, dist z x < r := by
  let e : Rn n → EuclideanSpace ℝ (Fin n) := WithLp.toLp 2
  have h' : Metric.infDist (e x) (e '' C) < r := h
  obtain ⟨_, ⟨z, hz, rfl⟩, hNear⟩ := (Metric.infDist_lt_iff (hC.image e)).mp h'
  exact ⟨z, hz, (dist_comm _ _).trans_lt ((dist_le_euclidean_dist x z).trans_lt hNear)⟩

namespace OMinStructure

/-- A continuous inverse section of a definable locally injective
nonexpansive map has a definable relatively open neighborhood on which
the map is injective. -/
theorem exists_relativelyOpen_injOn_of_continuous_section (S : OMinStructure) {d n : ℕ}
    {X C : Set (Rn n)} {π : Rn n → Rn d} {s : Rn d → Rn n}
    (hX : S.Definable X) (hC : S.Definable C) (hCX : C ⊆ X) (hπ : S.DefinableMap X π)
    (hLip : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (hs : ContinuousOn s (π '' C)) (hInv : LeftInvOn s π C)
    (hLocal : ∀ x ∈ C, ∃ r > 0, InjOn π (X ∩ Metric.ball x r)) :
    ∃ U : Set (Rn n), S.Definable U ∧ IsOpen U ∧ C ⊆ X ∩ U ∧ InjOn π (X ∩ U) := by
  let q := euclideanDistanceTo C
  let D := X ×ˢ X
  let bad (x y : Rn n) := x ∈ X ∧ y ∈ X ∧ π y = π x ∧ y ≠ x ∧ q y ≤ q x
  let B := {x | ∃ y, bad x y}
  have hD : DefinableSetOf S.Definable D := S.definable_prod hX hX
  have hF : S.DefinableMap D Prod.fst := S.definableMap_coordinateEmbedding (Fin.castAddEmb n) hD
  have hG : S.DefinableMap D Prod.snd := S.definableMap_coordinateEmbedding (Fin.natAddEmb n) hD
  have hπX := S.definable_comp hF hπ (fun _ hz => hz.1)
  have hπY := S.definable_comp hG hπ (fun _ hz => hz.2)
  have hZero := S.definable_const D (0 : ℝ) hD
  have hπEq := S.definable_eq_of_definableMaps (definableMap_dist hπY hπX) hZero
  have hEq := S.definable_eq_of_definableMaps (definableMap_dist hG hF) hZero
  have hqDef : S.DefinableMap univ q := S.definable_euclideanDistanceTo hC
  have hLt := S.definable_lt_of_definableMaps (S.definable_comp hF hqDef (mapsTo_univ _ _))
    (S.definable_comp hG hqDef (mapsTo_univ _ _))
  have hBad : DefinableSetOf S.Definable {z : Rn n × Rn n | bad z.1 z.2} := by
    change S.Definable (encodeSet (Rn n × Rn n) {z | bad z.1 z.2})
    convert S.definable_inter hπEq (S.definable_inter (S.definable_compl hEq) (S.definable_compl hLt)) using 1
    ext z
    let p := (RnEncoding.equiv (α := Rn n × Rn n)).symm z
    change (p.1 ∈ X ∧ p.2 ∈ X ∧ π p.2 = π p.1 ∧ p.2 ≠ p.1 ∧ q p.2 ≤ q p.1) ↔
      (p ∈ D ∧ dist (π p.2) (π p.1) = 0) ∧
        ¬ (p ∈ D ∧ dist p.2 p.1 = 0) ∧ ¬ (p ∈ D ∧ q p.1 < q p.2)
    simp only [D, mem_prod, dist_eq_zero]
    constructor
    · rintro ⟨hx, hy, hπ, hNe, hLe⟩
      exact ⟨⟨⟨hx, hy⟩, hπ⟩, (fun he => hNe he.2), fun h => (not_lt_of_ge hLe) h.2⟩
    · rintro ⟨⟨⟨hx, hy⟩, hπ⟩, hNe, hLe⟩
      exact ⟨hx, hy, hπ, (fun he => hNe ⟨⟨hx, hy⟩, he⟩),
        le_of_not_gt (fun h => hLe ⟨⟨hx, hy⟩, h⟩)⟩
  have hB : S.Definable B := S.definable_existsLast hBad
  let U := (closure B)ᶜ
  refine ⟨U, S.definable_compl (S.definableClosure hB), isClosed_closure.isOpen_compl, ?_, ?_⟩
  · intro x hx
    refine ⟨hCX hx, ?_⟩
    obtain ⟨r, hr, hInj⟩ := hLocal x hx
    obtain ⟨η, hη, hClose⟩ := Metric.continuousWithinAt_iff.mp
      (hs (π x) (mem_image_of_mem π hx)) (r / 2) (half_pos hr)
    let ρ := min (r / 2) (η / 2)
    have hρ : 0 < ρ := lt_min (half_pos hr) (half_pos hη)
    have hqCont : Continuous q := continuous_euclideanDistanceTo C
    have hqNear : x ∈ {y | q y < ρ} := by
      change euclideanDistanceTo C x < ρ
      rwa [euclideanDistanceTo_eq_zero_of_mem hx]
    obtain ⟨ε, hε, hεBall⟩ := Metric.isOpen_iff.mp (isOpen_lt hqCont continuous_const) x hqNear
    let δ := min ρ ε
    have hδ : 0 < δ := lt_min hρ hε
    have hDisj : Disjoint (Metric.ball x δ) B := by
      apply Set.disjoint_left.mpr
      rintro t ht ⟨y, htX, hyX, hπY, hNe, hLe⟩
      have htSmall : dist t x < ρ := (Metric.mem_ball.mp ht).trans_le (min_le_left _ _)
      have htρ : q t < ρ := hεBall (Metric.mem_ball.mpr
        ((Metric.mem_ball.mp ht).trans_le (min_le_right _ _)))
      obtain ⟨z, hz, hzNear⟩ := exists_dist_lt_of_euclideanDistanceTo_lt ⟨x, hx⟩ (hLe.trans_lt htρ)
      have hπNear : dist (π z) (π x) < η := calc
        dist (π z) (π x) ≤ dist (π z) (π y) + dist (π y) (π x) := dist_triangle _ _ _
        _ ≤ dist z y + dist t x :=
          add_le_add (hLip z y) (by rw [hπY]; exact hLip t x)
        _ < η := by
          have hρ' : ρ ≤ η / 2 := min_le_right _ _
          linarith
      have hzX : dist z x < r / 2 := by
        have h := hClose (mem_image_of_mem π hz) hπNear
        rwa [show s (π z) = z from hInv hz, show s (π x) = x from hInv hx] at h
      have hyNear : dist y x < r := calc
        dist y x ≤ dist y z + dist z x := dist_triangle _ _ _
        _ < r := by
          rw [dist_comm y z]
          have hρ' : ρ ≤ r / 2 := min_le_left _ _
          linarith
      have htNear : dist t x < r := by
        have hρ' : ρ ≤ r / 2 := min_le_left _ _
        linarith
      exact hNe (hInj ⟨hyX, Metric.mem_ball.mpr hyNear⟩ ⟨htX, Metric.mem_ball.mpr htNear⟩ hπY)
    intro hxCl
    have hFreq := (mem_closure_iff_frequently.mp hxCl).and_eventually (Metric.ball_mem_nhds x hδ)
    obtain ⟨y, hyB, hyBall⟩ := hFreq.exists
    exact Set.disjoint_left.mp hDisj hyBall hyB
  · intro x hx y hy he
    by_contra hNe
    rcases le_total (q x) (q y) with hXY | hYX
    · exact hy.2 (subset_closure ⟨x, hy.1, hx.1, he, hNe, hXY⟩)
    · exact hx.2 (subset_closure ⟨y, hx.1, hy.1, he.symm, Ne.symm hNe, hYX⟩)

end OMinStructure

end LeanOMIN
