import LeanOMIN.Chapter4.RadialBodies

open Set Function

namespace LeanOMIN

/-- Linear interpolation between a height at the vertex and a function on the
base of a cone. -/
noncomputable def radialScalarValue {n : ℕ} (a : Rn n) (B : Set (Rn n)) (v : ℝ)
    (g : Rn n → ℝ) (x : Rn n) : ℝ := by
  classical
  exact if h : x ∈ coneOver a B then
    conePoint v h.choose.1 (g h.choose.2)
  else v

theorem radialScalarValue_at_vertex {n : ℕ} {a : Rn n} {B : Set (Rn n)}
    (ha : a ∉ B) {v : ℝ} {g : Rn n → ℝ} :
    radialScalarValue a B v g a = v := by
  classical
  unfold radialScalarValue
  split
  · rename_i h
    obtain ⟨hp, he⟩ := h.choose_spec
    have hZero : h.choose.1 = 0 := eq_zero_of_conePoint_eq_vertex
      (ne_of_mem_of_not_mem hp.2 ha) he
    rw [hZero, conePoint_zero]
  · rfl

theorem radialScalarValue_at_conePoint {n : ℕ} {a : Rn n} {B : Set (Rn n)}
    (ha : a ∉ B) (hRays : HasUniqueRays a B)
    {v : ℝ} {g : Rn n → ℝ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {x : Rn n} (hx : x ∈ B) :
    radialScalarValue a B v g (conePoint a r x) = conePoint v r (g x) := by
  classical
  have hm : conePoint a r x ∈ coneOver a B := ⟨(r, x), ⟨hr, hx⟩, rfl⟩
  rcases hr.1.eq_or_lt with he | hrPos
  · simp only [← he, conePoint_zero, radialScalarValue_at_vertex ha]
  simp only [radialScalarValue, dif_pos hm]
  obtain ⟨hp, he⟩ := hm.choose_spec
  have hpPos : 0 < hm.choose.1 := by
    refine hp.1.1.lt_of_ne ?_
    intro hzero
    change conePoint a hm.choose.1 hm.choose.2 = conePoint a r x at he
    rw [← hzero, conePoint_zero] at he
    exact hrPos.ne' (eq_zero_of_conePoint_eq_vertex (ne_of_mem_of_not_mem hx ha) he.symm)
  obtain ⟨h1, h2⟩ := hRays ⟨hpPos, hp.1.2⟩ ⟨hrPos, hr.2⟩ hp.2 hx he
  rw [h1, h2]

theorem radialScalarValue_eqOn_base {n : ℕ} {a : Rn n} {B : Set (Rn n)}
    (ha : a ∉ B) (hRays : HasUniqueRays a B) (v : ℝ) (g : Rn n → ℝ) :
    EqOn (radialScalarValue a B v g) g B := by
  intro x hx
  simpa only [conePoint_one] using
    (radialScalarValue_at_conePoint ha hRays (v := v) (g := g) ⟨zero_le_one, le_rfl⟩ hx)

private theorem radialScalarValue_graph {n : ℕ} {a : Rn n} {B : Set (Rn n)}
    (ha : a ∉ B) (hRays : HasUniqueRays a B) (v : ℝ) (g : Rn n → ℝ) :
    rawGraph (insert a (coneOver a B)) (radialScalarValue a B v g) =
      insert (a, v)
        ((fun p : ℝ × Rn n => (conePoint a p.1 p.2, conePoint v p.1 (g p.2))) ''
          (Icc 0 1 ×ˢ B)) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hx, hy⟩
    change y = radialScalarValue a B v g x at hy
    subst y
    rcases mem_insert_iff.mp hx with he | ⟨⟨r, z⟩, ⟨hr, hz⟩, rfl⟩
    · change x = a at he
      simp [he, radialScalarValue_at_vertex ha]
    · apply mem_insert_of_mem
      refine ⟨(r, z), ⟨hr, hz⟩, Prod.ext rfl ?_⟩
      exact (radialScalarValue_at_conePoint ha hRays hr hz).symm
  · intro hm
    rcases mem_insert_iff.mp hm with he | ⟨⟨r, z⟩, ⟨hr, hz⟩, he⟩
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp he
      exact ⟨mem_insert _ _, (radialScalarValue_at_vertex ha).symm⟩
    · have hp : (x, y) = (conePoint a r z, conePoint v r (g z)) := he.symm
      rw [hp]
      exact ⟨mem_insert_of_mem _ ⟨(r, z), ⟨hr, hz⟩, rfl⟩,
        (radialScalarValue_at_conePoint ha hRays hr hz).symm⟩

/-- A continuous height function on a compact base extends continuously along
the cone by linear interpolation with the chosen height at the vertex. -/
theorem continuousOn_radialScalarValue {n : ℕ} {a : Rn n} {B : Set (Rn n)}
    (hB : IsCompact B) (ha : a ∉ B) (hRays : HasUniqueRays a B) {v : ℝ} {g : Rn n → ℝ}
    (hg : ContinuousOn g B) : ContinuousOn (radialScalarValue a B v g) (insert a (coneOver a B)) := by
  let A := insert a (coneOver a B)
  let f := radialScalarValue a B v g
  let D : Set (ℝ × Rn n) := Icc 0 1 ×ˢ B
  have hGraph : IsCompact (rawGraph A f) := by
    rw [radialScalarValue_graph ha hRays]
    apply IsCompact.insert
    have hg' : ContinuousOn (fun p : ℝ × Rn n => (p.1, g p.2)) D :=
      continuous_fst.continuousOn.prodMk (hg.comp continuous_snd.continuousOn (fun _ hp => hp.2))
    exact (isCompact_Icc.prod hB).image_of_continuousOn
      ((continuous_conePoint a).continuousOn.prodMk ((continuous_conePoint v).comp_continuousOn hg'))
  have hFst : BijOn Prod.fst (rawGraph A f) A := by
    refine ⟨fun _ hp => hp.1, ?_, ?_⟩
    · rintro ⟨x, y⟩ ⟨_, hy⟩ ⟨z, t⟩ ⟨_, ht⟩ h
      exact Prod.ext h (hy.trans ((congrArg f h).trans ht.symm))
    · intro x hx
      exact ⟨(x, f x), ⟨hx, rfl⟩, rfl⟩
  obtain ⟨f', hCont, hEq⟩ := exists_continuousOn_of_compact_bijective_fst hGraph hFst
  apply hCont.congr
  intro x hx
  have hm : (x, f x) ∈ rawGraph A f' := hEq.symm ▸ (show (x, f x) ∈ rawGraph A f from ⟨hx, rfl⟩)
  exact hm.2

/-- Radial interpolation of a definable height function is definable. -/
theorem OMinStructure.definableMap_radialScalarValue (S : OMinStructure) {n : ℕ}
    {a : Rn n} {B : Set (Rn n)} (hB : S.Definable B) (ha : a ∉ B)
    (hRays : HasUniqueRays a B) {v : ℝ} {g : Rn n → ℝ} (hg : S.DefinableMap B g) :
    S.DefinableMap (insert a (coneOver a B)) (radialScalarValue a B v g) := by
  let P : Set (ℝ × Rn n) := Icc 0 1 ×ˢ B
  have hP : DefinableSetOf S.Definable P := S.definable_prod (S.definableIcc 0 1) hB
  have htAll : S.DefinableMap (univ : Set (ℝ × Rn n)) Prod.fst :=
    S.definableCoordinateEval (Fin.castAdd n (0 : Fin 1))
  have ht : S.DefinableMap P Prod.fst := S.definable_restrict (subset_univ _) hP htAll
  have hx : S.DefinableMap P Prod.snd := S.definableMap_coordinateEmbedding (Fin.natAddEmb 1) hP
  have hg' : S.DefinableMap P (g ∘ Prod.snd) := S.definable_comp hx hg (fun _ hp => hp.2)
  have hv := S.definable_const P v hP
  have hF : S.DefinableMap P (fun p : ℝ × Rn n => conePoint v p.1 (g p.2)) :=
    OMinStructure.definableMap_add hv
      (OMinStructure.definableMap_mul ht (OMinStructure.definableMap_sub hg' hv))
  have hI := S.definable_image (S.definableMap_prodMk
    (S.definableMap_conePoint a hP ht hx) hF)
  change S.Definable (encodeSet (Rn n × ℝ) (rawGraph _ _))
  rw [radialScalarValue_graph ha hRays, ← singleton_union]
  have hA : S.Definable
      (encodeSet (Rn n × ℝ) ({(a, v)} : Set (Rn n × ℝ))) := by
    convert S.definable_singleton ((RnEncoding.equiv (α := Rn n × ℝ)) (a, v)) using 1
    ext z
    simp [encodeSet, Equiv.symm_apply_eq]
  exact S.definable_union hA hI

end LeanOMIN
