import LeanOMIN.Chapter3.DefinablePaths
import LeanOMIN.Chapter4.CompactRelation

open Set Function

namespace LeanOMIN

/-- A point on the segment from `a` to `x` at parameter `t`. -/
noncomputable def conePoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : E) (t : ℝ) (x : E) : E :=
  a + t • (x - a)

@[simp] theorem conePoint_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a x : E) : conePoint a 0 x = a := by
  simp [conePoint]

@[simp] theorem conePoint_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a x : E) : conePoint a 1 x = x := by
  simp [conePoint]

/-- The union of segments from a vertex to the points of the base. -/
def coneOver {E : Type*} [AddCommGroup E] [Module ℝ E] (a : E) (B : Set E) : Set E :=
  (fun p : ℝ × E => conePoint a p.1 p.2) '' (Icc 0 1 ×ˢ B)

/-- Every point on the base has a different positive ray from the vertex. -/
def HasUniqueRays {E : Type*} [AddCommGroup E] [Module ℝ E] (a : E) (B : Set E) : Prop :=
  ∀ ⦃s t : ℝ⦄, s ∈ Ioc 0 1 → t ∈ Ioc 0 1 →
    ∀ ⦃x y : E⦄, x ∈ B → y ∈ B →
    conePoint a s x = conePoint a t y → s = t ∧ x = y

theorem eq_zero_of_conePoint_eq_vertex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a x : E} {t : ℝ}
    (hx : x ≠ a) (h : conePoint a t x = a) : t = 0 := by
  have he : t • (x - a) = 0 := add_left_cancel (h.trans (add_zero a).symm)
  exact (smul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hx)

theorem continuous_conePoint {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E] [Module ℝ E] [ContinuousSMul ℝ E] (a : E) :
    Continuous (fun p : ℝ × E => conePoint a p.1 p.2) :=
  continuous_const.add (continuous_fst.smul (continuous_snd.sub continuous_const))

theorem OMinStructure.definableMap_conePoint (S : OMinStructure)
    {α : Type} [RnEncoding α] {n : ℕ} {A : Set α} {t : α → ℝ} {x : α → Rn n}
    (a : Rn n) (hA : DefinableSetOf S.Definable A)
    (ht : S.DefinableMap A t) (hx : S.DefinableMap A x) :
    S.DefinableMap A (fun p => conePoint a (t p) (x p)) := by
  apply S.definableMap_of_coordinateRn hA
  intro i
  have ha := S.definable_const A (a i) hA
  have hxi := S.definableMap_coordinate hx i
  exact OMinStructure.definableMap_add ha
    (OMinStructure.definableMap_mul ht (OMinStructure.definableMap_sub hxi ha))

private def coneCorrespondence {m n : ℕ} (a : Rn m) (b : Rn n) (B : Set (Rn m)) (f : Rn m → Rn n) :
    Set (Rn m × Rn n) :=
  (fun p : ℝ × Rn m => (conePoint a p.1 p.2, conePoint b p.1 (f p.2))) '' (Icc 0 1 ×ˢ B)

private theorem coneCorrespondence_compact {m n : ℕ} {a : Rn m} {b : Rn n}
    {B : Set (Rn m)} {ρ : Rn m → Rn n}
    (hB : IsCompact B) (hρ : ContinuousOn ρ B) : IsCompact (coneCorrespondence a b B ρ) := by
  have h₂ : ContinuousOn (fun p : ℝ × Rn m => (p.1, ρ p.2)) (Icc 0 1 ×ˢ B) :=
    continuous_fst.continuousOn.prodMk (hρ.comp continuous_snd.continuousOn (fun _ hp => hp.2))
  exact (isCompact_Icc.prod hB).image_of_continuousOn
    ((continuous_conePoint a).continuousOn.prodMk ((continuous_conePoint b).comp_continuousOn h₂))

private theorem OMinStructure.definable_coneCorrespondence (S : OMinStructure)
    {m n : ℕ} {a : Rn m} {b : Rn n} {B : Set (Rn m)} {ρ : Rn m → Rn n}
    (hB : S.Definable B) (hρ : S.DefinableMap B ρ) :
    DefinableSetOf S.Definable (coneCorrespondence a b B ρ) := by
  let P : Set (ℝ × Rn m) := Icc 0 1 ×ˢ B
  have hP : DefinableSetOf S.Definable P := S.definable_prod (S.definableIcc 0 1) hB
  have htAll : S.DefinableMap (univ : Set (ℝ × Rn m)) Prod.fst :=
    S.definableCoordinateEval (Fin.castAdd m (0 : Fin 1))
  have ht : S.DefinableMap P Prod.fst := S.definable_restrict (subset_univ _) hP htAll
  have hx : S.DefinableMap P Prod.snd := S.definableMap_coordinateEmbedding (Fin.natAddEmb 1) hP
  have hρ' : S.DefinableMap P (ρ ∘ Prod.snd) := S.definable_comp hx hρ (fun _ hp => hp.2)
  exact S.definable_image (S.definableMap_prodMk
    (S.definableMap_conePoint a hP ht hx) (S.definableMap_conePoint b hP ht hρ'))

private theorem conePoint_eq_cases {n : ℕ} {a : Rn n} {B : Set (Rn n)}
    (ha : a ∉ B) (hRadial : HasUniqueRays a B)
    {s t : ℝ} {x y : Rn n} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (hx : x ∈ B) (hy : y ∈ B) (he : conePoint a s x = conePoint a t y) :
    s = 0 ∧ t = 0 ∨ s = t ∧ x = y := by
  rcases hs.1.eq_or_lt with hzero | hsPos
  · have hzone : s = 0 := hzero.symm
    have htzero := eq_zero_of_conePoint_eq_vertex (ne_of_mem_of_not_mem hy ha) (by
      rw [hzone, conePoint_zero] at he
      exact he.symm)
    exact Or.inl ⟨hzone, htzero⟩
  rcases ht.1.eq_or_lt with hzero | htPos
  · have hzone : t = 0 := hzero.symm
    have hszero := eq_zero_of_conePoint_eq_vertex (ne_of_mem_of_not_mem hx ha) (by
      rw [hzone, conePoint_zero] at he
      exact he)
    exact Or.inl ⟨hszero, hzone⟩
  exact Or.inr (hRadial ⟨hsPos, hs.2⟩ ⟨htPos, ht.2⟩ hx hy he)

private theorem coneCorrespondence_bijective_projections {m n : ℕ}
    {a : Rn m} {b : Rn n} {B : Set (Rn m)} {D : Set (Rn n)} {ρ : Rn m → Rn n}
    (ha : a ∉ B) (hb : b ∉ D) (hρ : BijOn ρ B D)
    (hARadial : HasUniqueRays a B) (hBRadial : HasUniqueRays b D) :
    BijOn Prod.fst (coneCorrespondence a b B ρ) (coneOver a B) ∧
      BijOn Prod.snd (coneCorrespondence a b B ρ) (coneOver b D) := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro _ ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩ _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ he
      rcases conePoint_eq_cases ha hARadial hs ht hx hy he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · rfl
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
      exact ⟨(s, ρ x), ⟨hs, hρ.mapsTo hx⟩, rfl⟩
    · rintro _ ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩ _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ he
      rcases conePoint_eq_cases hb hBRadial hs ht (hρ.mapsTo hx) (hρ.mapsTo hy) he with
        ⟨rfl, rfl⟩ | ⟨rfl, he⟩
      · simp
      · have hxy : x = y := hρ.injOn hx hy he
        subst y
        rfl
    · rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hρ.surjOn hy
      exact ⟨_, ⟨(t, x), ⟨ht, hx⟩, rfl⟩, rfl⟩

/-- Extend a definable homeomorphism between compact bases to a homeomorphism
of their cones, preserving the segment parameter along each ray. -/
theorem OMinStructure.exists_definable_coneMap (S : OMinStructure) {m n : ℕ}
    {a : Rn m} {b : Rn n} {B : Set (Rn m)} {D : Set (Rn n)} {ρ : Rn m → Rn n}
    (hB : S.Definable B) (hCompact : IsCompact B) (ha : a ∉ B) (hb : b ∉ D)
    (hρDef : S.DefinableMap B ρ) (hρCont : ContinuousOn ρ B) (hρ : BijOn ρ B D)
    (hARadial : HasUniqueRays a B) (hBRadial : HasUniqueRays b D) :
    ∃ g : Rn m → Rn n, S.DefinableMap (coneOver a B) g ∧
      ContinuousOn g (coneOver a B) ∧ BijOn g (coneOver a B) (coneOver b D) ∧
      EqOn g ρ B ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ B, g (conePoint a s x) = conePoint b s (ρ x) := by
  obtain ⟨hFst, hSnd⟩ := coneCorrespondence_bijective_projections ha hb hρ hARadial hBRadial
  obtain ⟨g, hg, hGraph⟩ :=
    exists_continuousOn_of_compact_bijective_fst (coneCorrespondence_compact hCompact hρCont) hFst
  have hDef : S.DefinableMap (coneOver a B) g := by
    change DefinableSetOf S.Definable (rawGraph (coneOver a B) g)
    rw [hGraph]
    exact S.definable_coneCorrespondence hB hρDef
  have hBij : BijOn g (coneOver a B) (coneOver b D) :=
    bijOn_of_bijective_snd_rawGraph (hGraph.symm ▸ hSnd)
  have he (t : ℝ) (ht : t ∈ Icc 0 1) (x : Rn m) (hx : x ∈ B) :
      g (conePoint a t x) = conePoint b t (ρ x) := by
    have h : (conePoint a t x, conePoint b t (ρ x)) ∈ coneCorrespondence a b B ρ :=
      ⟨(t, x), ⟨ht, hx⟩, rfl⟩
    rw [← hGraph] at h
    exact h.2.symm
  exact ⟨g, hDef, hg, hBij, fun x hx => by simpa only [conePoint_one] using he 1 ⟨zero_le_one, le_rfl⟩ x hx, he⟩

/-- Extend a definable homeomorphism of the base along the segments of a cone. -/
theorem OMinStructure.exists_definable_coneExtension (S : OMinStructure) {n : ℕ}
    {a : Rn n} {B : Set (Rn n)} {ρ : Rn n → Rn n}
    (hB : S.Definable B) (hCompact : IsCompact B) (ha : a ∉ B)
    (hρDef : S.DefinableMap B ρ) (hρCont : ContinuousOn ρ B) (hρ : BijOn ρ B B)
    (hRadial : ∀ ⦃s t : ℝ⦄, s ∈ Ioc 0 1 → t ∈ Ioc 0 1 →
      ∀ ⦃x y : Rn n⦄, x ∈ B → y ∈ B → conePoint a s x = conePoint a t y → s = t ∧ x = y) :
    ∃ g : Rn n → Rn n, S.DefinableMap (coneOver a B) g ∧
      ContinuousOn g (coneOver a B) ∧ BijOn g (coneOver a B) (coneOver a B) ∧
      EqOn g ρ B ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ B, g (conePoint a s x) = conePoint a s (ρ x) :=
  S.exists_definable_coneMap hB hCompact ha ha hρDef hρCont hρ hRadial hRadial

/-- The cone map with both vertices included. If a base is empty the
corresponding cone consists of its vertex alone. -/
theorem OMinStructure.exists_definable_coneMap_withVertex (S : OMinStructure) {m n : ℕ}
    {a : Rn m} {b : Rn n} {B : Set (Rn m)} {D : Set (Rn n)} {ρ : Rn m → Rn n}
    (hB : S.Definable B) (hCompact : IsCompact B) (ha : a ∉ B) (hb : b ∉ D)
    (hρDef : S.DefinableMap B ρ) (hρCont : ContinuousOn ρ B) (hρ : BijOn ρ B D)
    (hARadial : HasUniqueRays a B) (hBRadial : HasUniqueRays b D) :
    ∃ g : Rn m → Rn n, S.DefinableMap (insert a (coneOver a B)) g ∧
      ContinuousOn g (insert a (coneOver a B)) ∧
      BijOn g (insert a (coneOver a B)) (insert b (coneOver b D)) ∧
      g a = b ∧ EqOn g ρ B ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ B, g (conePoint a s x) = conePoint b s (ρ x) := by
  rcases B.eq_empty_or_nonempty with hE | ⟨x, hx⟩
  · have hDE : D = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨z, hz, _⟩ := hρ.surjOn hy
      exact Set.notMem_empty z (hE ▸ hz)
    have hConeA : insert a (coneOver a B) = {a} := by simp [coneOver, hE]
    have hConeB : insert b (coneOver b D) = {b} := by simp [coneOver, hDE]
    rw [hConeA, hConeB]
    refine ⟨fun _ => b, S.definable_const _ b (S.definable_singleton a),
      continuous_const.continuousOn, ?_, rfl, ?_, ?_⟩
    · refine ⟨fun _ _ => mem_singleton _, ?_, ?_⟩
      · intro x hx y hy _
        exact (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm
      · rintro y hy
        exact ⟨a, mem_singleton _, (mem_singleton_iff.mp hy).symm⟩
    · intro z hz
      exact (Set.notMem_empty z (hE ▸ hz)).elim
    · intro t _ z hz
      exact (Set.notMem_empty z (hE ▸ hz)).elim
  · have hConeA : a ∈ coneOver a B := ⟨(0, x), ⟨⟨le_rfl, zero_le_one⟩, hx⟩, conePoint_zero _ _⟩
    have hConeB : b ∈ coneOver b D :=
      ⟨(0, ρ x), ⟨⟨le_rfl, zero_le_one⟩, hρ.mapsTo hx⟩, conePoint_zero _ _⟩
    obtain ⟨g, hg, hgc, hBij, hEq, hRadial⟩ :=
      S.exists_definable_coneMap hB hCompact ha hb hρDef hρCont hρ hARadial hBRadial
    rw [insert_eq_of_mem hConeA, insert_eq_of_mem hConeB]
    exact ⟨g, hg, hgc, hBij, by simpa only [conePoint_zero] using hRadial 0 ⟨le_rfl, zero_le_one⟩ x hx,
      hEq, hRadial⟩

/-- Along a cone, the radial extension preserves every linear projection
preserved on the base. -/
theorem coneExtension_preserves_linearMap {m n : ℕ} {a : Rn n} {B : Set (Rn n)}
    {ρ g : Rn n → Rn n} (L : Rn n →ₗ[ℝ] Rn m)
    (hρ : EqOn (L ∘ ρ) L B)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ B, g (conePoint a t x) = conePoint a t (ρ x)) :
    EqOn (L ∘ g) L (coneOver a B) := by
  rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
  change L (g (conePoint a t x)) = L (conePoint a t x)
  have he : L (ρ x) = L x := hρ hx
  rw [hg t ht x hx]
  simp only [conePoint, map_add, map_smul, map_sub, he]

end LeanOMIN
