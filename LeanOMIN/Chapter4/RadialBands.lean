import LeanOMIN.Chapter4.ClosedBandEquivalence
import LeanOMIN.Chapter4.RadialBodies

open Set Filter Function
open scoped Topology

namespace LeanOMIN

/-- The two endpoint graphs and the vertical intervals over the base boundary. -/
def verticalBandBoundary {E : Type*} (A D : Set E) (l u : E → ℝ) : Set (E × ℝ) :=
  {p ∈ closedVerticalBand A l u | p.1 ∈ D ∨ p.2 = l p.1 ∨ p.2 = u p.1}

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem conePoint_along_base {A D : Set E} {c : E} {f : E → ℝ}
    (hA : A = insert c (coneOver c D))
    (hf : ∀ x ∈ D, ∀ t ∈ Icc (0 : ℝ) 1, f (conePoint c t x) = conePoint (f c) t (f x))
    {x : E} (hx : x ∈ A) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    f (conePoint c r x) = conePoint (f c) r (f x) := by
  rw [hA] at hx
  rcases mem_insert_iff.mp hx with he | ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
  · simp [he]
  · have htI : t ∈ Icc (0 : ℝ) 1 := ht
    have hrt : r * t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hr.1 htI.1, mul_le_one₀ hr.2 htI.1 htI.2⟩
    change f (conePoint c r (conePoint c t y)) = conePoint (f c) r (f (conePoint c t y))
    rw [← conePoint_mul, hf y hy (r * t) hrt, hf y hy t htI, conePoint_mul]

private theorem eventually_conePoint_mem_base {A D : Set E} {c x : E}
    (hA : A = insert c (coneOver c D)) (hx : x ∈ A) (hxD : x ∉ D) :
    ∀ᶠ r : ℝ in 𝓝 1, conePoint c r x ∈ A := by
  rw [hA] at hx ⊢
  rcases mem_insert_iff.mp hx with he | ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
  · simp [he]
  change conePoint c t y ∉ D at hxD
  have htI : t ∈ Icc (0 : ℝ) 1 := ht
  rcases htI.1.eq_or_lt with ht0 | htPos
  · simp [← ht0]
  have htLt : t < 1 := htI.2.lt_of_ne (fun he => hxD (by simpa [he] using hy))
  have hOpen : IsOpen ((fun r : ℝ => r * t) ⁻¹' Ioo (0 : ℝ) 1) :=
    isOpen_Ioo.preimage (continuous_id.mul continuous_const)
  have hMem : (1 : ℝ) ∈ (fun r : ℝ => r * t) ⁻¹' Ioo (0 : ℝ) 1 := by
    change 1 * t ∈ Ioo (0 : ℝ) 1
    rw [one_mul]
    exact ⟨htPos, htLt⟩
  filter_upwards [hOpen.mem_nhds hMem] with r hr
  have hrI : r * t ∈ Ioo (0 : ℝ) 1 := hr
  exact mem_insert_of_mem _ ⟨(r * t, y), ⟨Ioo_subset_Icc_self hrI, hy⟩, conePoint_mul _ _ _ _⟩

private theorem conePoint_mono_real {a b x y r : ℝ} (hab : a ≤ b) (hxy : x ≤ y)
    (hr : r ∈ Icc (0 : ℝ) 1) : conePoint a r x ≤ conePoint b r y := by
  simp only [conePoint_eq_combo, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hr.2))
    (mul_le_mul_of_nonneg_left hxy hr.1)

private theorem conePoint_strict_real {a b x y r : ℝ} (hab : a < b) (hxy : x ≤ y)
    (hr : r ∈ Ico (0 : ℝ) 1) : conePoint a r x < conePoint b r y := by
  simp only [conePoint_eq_combo, smul_eq_mul]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hab (sub_pos.mpr hr.2))
    (mul_le_mul_of_nonneg_left hxy hr.1)

private theorem conePoint_tendsto_one {x c : E} :
    Tendsto (fun r : ℝ => conePoint c r x) (𝓝 1) (𝓝 x) := by
  have h : Continuous (fun r : ℝ => conePoint c r x) :=
    (continuous_conePoint c).comp (continuous_id.prodMk continuous_const)
  simpa only [conePoint_one] using (h.continuousAt (x := (1 : ℝ))).tendsto

/-- A closed band whose endpoints are affine on rays in the base is the cone
on its endpoint graphs and its restriction to the base boundary. A center
strictly between the endpoints has unique positive ray representatives. -/
theorem exists_coneRepresentation_closedVerticalBand {A D : Set E} {c : E} {h : ℝ}
    {l u : E → ℝ} (hCompact : IsCompact A) (hA : A = insert c (coneOver c D))
    (hc : c ∉ D) (hUnique : HasUniqueRays c D)
    (hl : ContinuousOn l A) (hu : ContinuousOn u A)
    (hL : ∀ x ∈ D, ∀ r ∈ Icc (0 : ℝ) 1, l (conePoint c r x) = conePoint (l c) r (l x))
    (hU : ∀ x ∈ D, ∀ r ∈ Icc (0 : ℝ) 1, u (conePoint c r x) = conePoint (u c) r (u x))
    (h0 : l c < h) (h1 : h < u c) :
    let Q := closedVerticalBand A l u
    let B := verticalBandBoundary A D l u
    Q = insert (c, h) (coneOver (c, h) B) ∧ HasUniqueRays (c, h) B := by
  let Q := closedVerticalBand A l u
  let B := verticalBandBoundary A D l u
  have hcA : c ∈ A := hA.symm ▸ mem_insert _ _
  have hcQ : (c, h) ∈ Q := ⟨hcA, h0.le, h1.le⟩
  have hSegment {x : E} {t : ℝ} (hp : (x, t) ∈ Q) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
      conePoint (c, h) r (x, t) ∈ Q := by
    change conePoint c r x ∈ A ∧ l (conePoint c r x) ≤ conePoint h r t ∧
      conePoint h r t ≤ u (conePoint c r x)
    refine ⟨conePoint_mem_coneBody hA hp.1 hr, ?_, ?_⟩
    · rw [conePoint_along_base hA hL hp.1 hr]
      exact conePoint_mono_real h0.le hp.2.1 hr
    · rw [conePoint_along_base hA hU hp.1 hr]
      exact conePoint_mono_real h1.le hp.2.2 hr
  change Q = insert (c, h) (coneOver (c, h) B) ∧ HasUniqueRays (c, h) B
  apply exists_coneRepresentation_of_rayExtension (isCompact_closedVerticalBand hCompact hl hu) hcQ
  · rintro ⟨x, t⟩ hp r hr
    exact hSegment hp.1 hr
  · rintro ⟨x, t⟩ hp r hr hIn
    have hrI : r ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hr
    have hrI' : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
    have hNot : conePoint c r x ∉ D := conePoint_notMem_coneBoundary hA hc hUnique hp.1.1 hrI'
    have hLo : l (conePoint c r x) < conePoint h r t := by
      rw [conePoint_along_base hA hL hp.1.1 hrI]
      exact conePoint_strict_real h0 hp.1.2.1 hrI'
    have hUp : conePoint h r t < u (conePoint c r x) := by
      rw [conePoint_along_base hA hU hp.1.1 hrI]
      exact conePoint_strict_real h1 hp.1.2.2 hrI'
    rcases hIn.2 with hm | he | he
    · exact hNot hm
    · exact hLo.ne he.symm
    · exact hUp.ne he
  · rintro ⟨x, t⟩ hp hpB _
    have hxD : x ∉ D := fun h => hpB ⟨hp, Or.inl h⟩
    have htL : l x < t := hp.2.1.lt_of_ne (fun h => hpB ⟨hp, Or.inr (Or.inl h.symm)⟩)
    have htU : t < u x := hp.2.2.lt_of_ne (fun h => hpB ⟨hp, Or.inr (Or.inr h)⟩)
    have hBase := eventually_conePoint_mem_base hA hp.1 hxD
    have hX : Tendsto (fun r : ℝ => conePoint c r x) (𝓝 1) (𝓝[A] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨conePoint_tendsto_one, hBase⟩
    have hT : Tendsto (fun r : ℝ => conePoint h r t) (𝓝 1) (𝓝 t) := conePoint_tendsto_one
    have hLo := ((hl x hp.1).tendsto.comp hX).eventually_lt hT htL
    have hUp := hT.eventually_lt ((hu x hp.1).tendsto.comp hX) htU
    have hP : ∀ᶠ r : ℝ in 𝓝 1, conePoint (c, h) r (x, t) ∈ Q := by
      filter_upwards [hBase, hLo, hUp] with r hr hrL hrU
      exact ⟨hr, hrL.le, hrU.le⟩
    obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.mp hP
    have hr : 1 + ε / 2 ∈ Metric.ball (1 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity)]
      linarith
    exact ⟨1 + ε / 2, by linarith, hεB hr⟩

/-- A graph affine on each base ray is the cone on its restriction to the
base boundary. -/
theorem exists_coneRepresentation_rawGraph {A D : Set E} {c : E} {f : E → ℝ}
    (hA : A = insert c (coneOver c D)) (hRays : HasUniqueRays c D)
    (hf : ∀ x ∈ D, ∀ r ∈ Icc (0 : ℝ) 1, f (conePoint c r x) = conePoint (f c) r (f x)) :
    rawGraph A f = insert (c, f c) (coneOver (c, f c) (rawGraph D f)) ∧
      HasUniqueRays (c, f c) (rawGraph D f) := by
  constructor
  · ext ⟨x, y⟩
    change (x ∈ A ∧ y = f x) ↔ _
    constructor
    · rintro ⟨hx, rfl⟩
      rw [hA] at hx
      rcases mem_insert_iff.mp hx with rfl | ⟨⟨r, z⟩, ⟨hr, hz⟩, he⟩
      · exact mem_insert _ _
      change conePoint c r z = x at he
      refine mem_insert_of_mem _ ⟨(r, (z, f z)), ⟨hr, hz, rfl⟩, ?_⟩
      exact Prod.ext he ((hf z hz r hr).symm.trans (congrArg f he))
    · intro hp
      rcases mem_insert_iff.mp hp with he | ⟨⟨r, ⟨z, t⟩⟩, ⟨hr, hz, heZ⟩, he⟩
      · have hx : x = c := congrArg Prod.fst he
        have hy : y = f c := congrArg Prod.snd he
        have hc : c ∈ A := hA.symm ▸ mem_insert _ _
        exact ⟨hx.symm ▸ hc, hy.trans (congrArg f hx).symm⟩
      change t = f z at heZ
      subst t
      change (conePoint c r z, conePoint (f c) r (f z)) = (x, y) at he
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp he
      exact ⟨hA.symm ▸ mem_insert_of_mem _ ⟨(r, z), ⟨hr, hz⟩, rfl⟩, (hf z hz r hr).symm⟩
  · rintro r s hr hs ⟨x, u⟩ ⟨y, v⟩ ⟨hx, hu⟩ ⟨hy, hv⟩ he
    change u = f x at hu
    change v = f y at hv
    obtain ⟨hr', hxy⟩ := hRays hr hs hx hy (congrArg Prod.fst he)
    exact ⟨hr', Prod.ext hxy (hu.trans ((congrArg f hxy).trans hv.symm))⟩

end NormedSpace

end LeanOMIN
