import LeanOMIN.Chapter4.ConeExtension
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

open Set Function
open scoped Topology

namespace LeanOMIN

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem conePoint_mul (a : E) (s t : ℝ) (x : E) :
    conePoint a (s * t) x = conePoint a s (conePoint a t x) := by
  simp [conePoint, mul_smul]

@[simp] theorem conePoint_same (a : E) (s : ℝ) : conePoint a s a = a := by
  simp [conePoint]

theorem conePoint_eq_lineMap (a x : E) (s : ℝ) :
    conePoint a s x = AffineMap.lineMap a x s := by
  rw [conePoint, AffineMap.lineMap_apply_module', add_comm]

theorem conePoint_eq_combo (a x : E) (s : ℝ) :
    conePoint a s x = (1 - s) • a + s • x := by
  rw [conePoint_eq_lineMap, AffineMap.lineMap_apply_module]

theorem map_conePoint {F : Type*} [AddCommGroup F] [Module ℝ F]
    (f : E →ᵃ[ℝ] F) (a x : E) (s : ℝ) :
    f (conePoint a s x) = conePoint (f a) s (f x) := by
  simp only [conePoint_eq_lineMap, f.apply_lineMap]

theorem conePoint_injective_right (a : E) {t : ℝ} (ht : t ≠ 0) :
    Injective (conePoint a t) := by
  intro x y he
  have he' : t • (x - a) = t • (y - a) := add_left_cancel he
  have h := congrArg (fun x : E => t⁻¹ • x) he'
  simp only [smul_smul, inv_mul_cancel₀ ht, one_smul] at h
  simpa only [sub_add_cancel] using (congrArg (fun x : E => x + a) h)

/-- If every proper segment toward a chosen boundary point misses the boundary,
then the boundary points give unique positive ray representatives. -/
theorem hasUniqueRays_of_conePoint_notMem {a : E} {B : Set E}
    (hB : ∀ x ∈ B, ∀ t ∈ Ioo (0 : ℝ) 1, conePoint a t x ∉ B) :
    HasUniqueRays a B := by
  intro s t hs ht x y hx hy he
  have hNotLt {s t : ℝ} {x y : E} (hs : 0 < s) (hst : s < t)
      (hx : x ∈ B) (hy : y ∈ B) (he : conePoint a s x = conePoint a t y) : False := by
    have ht := hs.trans hst
    have hMem : s / t ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos hs ht, (div_lt_iff₀ ht).mpr (by simpa only [one_mul] using hst)⟩
    have he' : conePoint a (s / t) x = y := by
      apply conePoint_injective_right a ht.ne'
      rw [← conePoint_mul, mul_div_cancel₀ _ ht.ne', he]
    exact hB x hx (s / t) hMem (he'.symm ▸ hy)
  have he_st : s = t :=
    le_antisymm (le_of_not_gt fun h => hNotLt ht.1 h hy hx he.symm)
      (le_of_not_gt fun h => hNotLt hs.1 h hx hy he)
  exact ⟨he_st, conePoint_injective_right a hs.1.ne' (he_st.symm ▸ he)⟩

theorem conePoint_mem_coneBody {a : E} {A B : Set E}
    (hA : A = insert a (coneOver a B)) {x : E} (hx : x ∈ A) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : conePoint a r x ∈ A := by
  rw [hA] at hx ⊢
  rcases mem_insert_iff.mp hx with he | ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
  · simp [he]
  · exact mem_insert_of_mem _ ⟨(r * t, y), ⟨⟨mul_nonneg hr.1 ht.1,
      mul_le_one₀ hr.2 ht.1 ht.2⟩, hy⟩, conePoint_mul _ _ _ _⟩

theorem conePoint_notMem_coneBoundary {a : E} {A B : Set E}
    (hA : A = insert a (coneOver a B)) (ha : a ∉ B) (hUnique : HasUniqueRays a B)
    {x : E} (hx : x ∈ A) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : conePoint a r x ∉ B := by
  rw [hA] at hx
  rcases mem_insert_iff.mp hx with he | ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
  · simpa only [he, conePoint_same] using ha
  · intro hm
    let z := conePoint a r (conePoint a t y)
    change z ∈ B at hm
    have htI : t ∈ Icc (0 : ℝ) 1 := ht
    have hrt : r * t < 1 := by
      calc
        r * t ≤ r * 1 := mul_le_mul_of_nonneg_left htI.2 hr.1
        _ = r := mul_one r
        _ < 1 := hr.2
    have hz : conePoint a (r * t) y = z := conePoint_mul _ _ _ _
    have hrPos : 0 < r * t := by
      refine lt_of_le_of_ne (mul_nonneg hr.1 htI.1) ?_
      intro he
      rw [← he, conePoint_zero] at hz
      exact ha (hz.symm ▸ hm)
    have h := (hUnique ⟨hrPos, hrt.le⟩ ⟨zero_lt_one, le_rfl⟩ hy hm
      (hz.trans (conePoint_one _ _).symm)).1
    exact hrt.ne h

end Module

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A compact body is the cone on its chosen boundary if segments from its
center stay in the body and every nonboundary ray can be extended in it. -/
theorem eq_insert_coneOver_of_rayExtension {a : E} {Q B : Set E}
    (hQ : IsCompact Q) (ha : a ∈ Q)
    (hSegment : ∀ x ∈ B, ∀ r ∈ Icc (0 : ℝ) 1, conePoint a r x ∈ Q)
    (hExtend : ∀ x ∈ Q, x ∉ B → x ≠ a → ∃ r : ℝ, 1 < r ∧ conePoint a r x ∈ Q) :
    Q = insert a (coneOver a B) := by
  apply Subset.antisymm ?_ ?_
  · intro x hx
    by_cases hxa : x = a
    · exact mem_insert_iff.mpr (Or.inl hxa)
    let T : Set ℝ := {r | 0 ≤ r ∧ conePoint a r x ∈ Q}
    have hCont : Continuous (fun r : ℝ => conePoint a r x) :=
      (continuous_conePoint a).comp (continuous_id.prodMk continuous_const)
    have hClosed : IsClosed T := isClosed_Ici.inter (hQ.isClosed.preimage hCont)
    have hT1 : 1 ∈ T := ⟨zero_le_one, by simpa only [conePoint_one] using hx⟩
    have hBound : BddAbove T := by
      obtain ⟨R, hR⟩ := hQ.isBounded.subset_closedBall a
      have hNorm : 0 < ‖x - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxa)
      refine ⟨R / ‖x - a‖, ?_⟩
      intro r hr
      have h := Metric.mem_closedBall.mp (hR hr.2)
      rw [dist_eq_norm, conePoint, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hr.1] at h
      exact (le_div_iff₀ hNorm).mpr h
    obtain ⟨r, hr, hMax⟩ := (show ∃ r, IsGreatest T r from
      ⟨sSup T, hClosed.isGreatest_csSup ⟨1, hT1⟩ hBound⟩)
    have hr1 : 1 ≤ r := hMax hT1
    have hrPos : 0 < r := zero_lt_one.trans_le hr1
    let y := conePoint a r x
    have hy : y ∈ B := by
      by_contra hyB
      have hya : y ≠ a := fun he => hrPos.ne' (eq_zero_of_conePoint_eq_vertex hxa he)
      obtain ⟨s, hs, hsQ⟩ := hExtend y hr.2 hyB hya
      have hsT : s * r ∈ T :=
        ⟨mul_nonneg (zero_lt_one.trans hs).le hr.1, by rwa [conePoint_mul]⟩
      have hLt : r < s * r := by simpa only [one_mul] using mul_lt_mul_of_pos_right hs hrPos
      exact (hMax hsT).not_gt hLt
    apply mem_insert_of_mem
    refine ⟨(r⁻¹, y), ⟨⟨inv_nonneg.mpr hr.1, inv_le_one_of_one_le₀ hr1⟩, hy⟩, ?_⟩
    change conePoint a r⁻¹ (conePoint a r x) = x
    rw [← conePoint_mul, inv_mul_cancel₀ hrPos.ne', conePoint_one]
  · intro x hx
    rcases mem_insert_iff.mp hx with he | ⟨⟨r, z⟩, ⟨hr, hz⟩, rfl⟩
    · exact he.symm ▸ ha
    · exact hSegment z hz r hr

/-- A center, its compact body, and its boundary determine a cone with unique
positive ray representatives if the open segments all lie in the interior
part and rays through the interior can be prolonged. -/
theorem exists_coneRepresentation_of_rayExtension {a : E} {Q B : Set E}
    (hQ : IsCompact Q) (ha : a ∈ Q)
    (hSegment : ∀ x ∈ B, ∀ r ∈ Icc (0 : ℝ) 1, conePoint a r x ∈ Q)
    (hMiss : ∀ x ∈ B, ∀ r ∈ Ioo (0 : ℝ) 1, conePoint a r x ∉ B)
    (hExtend : ∀ x ∈ Q, x ∉ B → x ≠ a → ∃ r : ℝ, 1 < r ∧ conePoint a r x ∈ Q) :
    Q = insert a (coneOver a B) ∧ HasUniqueRays a B :=
  ⟨eq_insert_coneOver_of_rayExtension hQ ha hSegment hExtend,
    hasUniqueRays_of_conePoint_notMem hMiss⟩

end NormedSpace

end LeanOMIN
