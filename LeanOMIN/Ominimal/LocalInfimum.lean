import LeanOMIN.Ominimal.LinearAlgebra
import LeanOMIN.Ominimal.ProductMaps
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Local infima of definable functions

Coste, Exercise 1.16. Lower bounds on the values in a ball are a definable
relation. Their greatest element gives the finite part of the local infimum,
and the absence of a lower bound gives its negative-infinity locus.
-/

open Set Filter Function
open scoped Topology

namespace LeanOMIN

/-- Values of `f` on the part of `A` with radius less than `r`. -/
def radiusValues {n : ℕ} (A : Set (Rn n)) (f d : Rn n → ℝ) (r : ℝ) : Set ℝ :=
  f '' {x ∈ A | d x < r}

/-- The infimum of the local values in the complete lattice of extended reals. -/
noncomputable def radiusInfimum {n : ℕ} (A : Set (Rn n)) (f d : Rn n → ℝ) (r : ℝ) : EReal :=
  sInf (Real.toEReal '' radiusValues A f d r)

/-- Values within an open ball for the canonical metric on `Rn`. -/
def localValues {n : ℕ} (A : Set (Rn n)) (f : Rn n → ℝ) (a : Rn n) (r : ℝ) : Set ℝ :=
  radiusValues A f (fun x => dist x a) r

/-- The local infimum for the canonical metric on `Rn`. -/
noncomputable def localInfimum {n : ℕ} (A : Set (Rn n)) (f : Rn n → ℝ) (a : Rn n) (r : ℝ) : EReal :=
  radiusInfimum A f (fun x => dist x a) r

section Infimum

variable {n : ℕ} {A : Set (Rn n)} {f d : Rn n → ℝ} {a : Rn n} {r : ℝ}

/-- A radius continuous at the center has nonempty positive sublevels along
any set containing the center in its closure. -/
theorem radiusValues_nonempty (ha : a ∈ closure A) (hd : ContinuousAt d a) (hZero : d a = 0)
    (hr : 0 < r) : (radiusValues A f d r).Nonempty := by
  have hN : {x | d x < r} ∈ 𝓝 a := hd (isOpen_Iio.mem_nhds (hZero.symm ▸ hr))
  obtain ⟨x, hD, hA⟩ := mem_closure_iff_nhds.mp ha _ hN
  exact ⟨f x, x, ⟨hA, hD⟩, rfl⟩

theorem radiusInfimum_ne_top (hV : (radiusValues A f d r).Nonempty) : radiusInfimum A f d r ≠ ⊤ := by
  obtain ⟨v, hv⟩ := hV
  have hLe : radiusInfimum A f d r ≤ (v : EReal) := sInf_le (mem_image_of_mem _ hv)
  exact ne_top_of_le_ne_top (EReal.coe_ne_top v) hLe

private theorem coe_lowerBound_iff {V : Set ℝ} {b : ℝ} :
    (b : EReal) ∈ lowerBounds (Real.toEReal '' V) ↔ b ∈ lowerBounds V := by
  constructor
  · intro h c hc
    exact EReal.coe_le_coe_iff.mp (h (mem_image_of_mem _ hc))
  · intro h _ hc
    obtain ⟨c, hc, rfl⟩ := hc
    exact EReal.coe_le_coe_iff.mpr (h hc)

theorem radiusInfimum_eq_bot_iff (hV : (radiusValues A f d r).Nonempty) :
    radiusInfimum A f d r = ⊥ ↔ ¬ BddBelow (radiusValues A f d r) := by
  constructor
  · rintro h ⟨b, hb⟩
    have he : (b : EReal) ≤ radiusInfimum A f d r := le_sInf (coe_lowerBound_iff.mpr hb)
    exact (EReal.bot_lt_coe b).not_ge (h ▸ he)
  · intro h
    by_contra hb
    have he := EReal.coe_toReal (radiusInfimum_ne_top hV) hb
    have hLow : (radiusInfimum A f d r).toReal ∈ lowerBounds (radiusValues A f d r) :=
      coe_lowerBound_iff.mp (he.symm ▸ (isGLB_sInf (Real.toEReal '' radiusValues A f d r)).1)
    exact h ⟨_, hLow⟩

theorem radiusInfimum_eq_coe_iff (hV : (radiusValues A f d r).Nonempty) (b : ℝ) :
    radiusInfimum A f d r = (b : EReal) ↔ IsGLB (radiusValues A f d r) b := by
  let V := radiusValues A f d r
  let W := Real.toEReal '' V
  have hGLB : IsGLB W (radiusInfimum A f d r) := isGLB_sInf W
  constructor
  · intro he
    rw [he] at hGLB
    exact ⟨coe_lowerBound_iff.mp hGLB.1, fun _ hc => EReal.coe_le_coe_iff.mp (hGLB.2 (coe_lowerBound_iff.mpr hc))⟩
  · intro hb
    have hLe : (b : EReal) ≤ radiusInfimum A f d r := hGLB.2 (coe_lowerBound_iff.mpr hb.1)
    have hBound : radiusInfimum A f d r ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot b) hLe
    have he := EReal.coe_toReal (radiusInfimum_ne_top hV) hBound
    have hB : (radiusInfimum A f d r).toReal ∈ lowerBounds V := coe_lowerBound_iff.mp (he.symm ▸ hGLB.1)
    exact le_antisymm (he ▸ EReal.coe_le_coe_iff.mpr (hb.2 hB)) hLe

/-- The sublevel values grow with the radius, so their infimum decreases. -/
theorem antitone_radiusInfimum (A : Set (Rn n)) (f d : Rn n → ℝ) : Antitone (radiusInfimum A f d) := by
  intro r s hrs
  exact sInf_le_sInf (image_mono (image_mono fun _ hx => ⟨hx.1, hx.2.trans_le hrs⟩))

/-- Any positive-radius neighborhood basis computes the extended-real liminf. -/
theorem liminf_nhdsWithin_eq_iSup_radiusInfimum
    (hBasis : (𝓝[A] a).HasBasis (fun r : ℝ => 0 < r) (fun r => {x ∈ A | d x < r})) :
    (𝓝[A] a).liminf (fun x => (f x : EReal)) = ⨆ r > (0 : ℝ), radiusInfimum A f d r := by
  rw [hBasis.liminf_eq_iSup_iInf]
  congr 1
  funext r
  congr 1
  funext hr
  rw [radiusInfimum]
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨v, ⟨x, hx, rfl⟩, rfl⟩
    exact iInf₂_le x hx
  · apply le_iInf₂
    intro x hx
    exact sInf_le ⟨f x, ⟨x, hx, rfl⟩, rfl⟩

/-- As the radius decreases to zero, the infima converge to the extended-real
liminf for every such neighborhood basis. -/
theorem tendsto_radiusInfimum
    (hBasis : (𝓝[A] a).HasBasis (fun r : ℝ => 0 < r) (fun r => {x ∈ A | d x < r})) :
    Tendsto (radiusInfimum A f d) (𝓝[>] (0 : ℝ)) (𝓝 ((𝓝[A] a).liminf (fun x => (f x : EReal)))) := by
  rw [liminf_nhdsWithin_eq_iSup_radiusInfimum hBasis]
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨r, hr⟩ := lt_iSup_iff.mp hb
    obtain ⟨hPos, hLt⟩ := lt_iSup_iff.mp hr
    apply ((nhdsGT_basis (0 : ℝ)).mem_iff.mpr ⟨r, hPos, ?_⟩)
    intro s hs
    exact hLt.trans_le (antitone_radiusInfimum A f d hs.2.le)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (le_iSup₂ r hr).trans_lt hb

private theorem metric_radius_basis (A : Set (Rn n)) (a : Rn n) :
    (𝓝[A] a).HasBasis (fun r : ℝ => 0 < r) (fun r => {x ∈ A | dist x a < r}) := by
  have he : (fun r : ℝ => {x ∈ A | dist x a < r}) = fun r => Metric.ball a r ∩ A := by
    funext r
    ext x
    exact and_comm
  rw [he]
  exact Metric.nhdsWithin_basis_ball

theorem localValues_nonempty (ha : a ∈ closure A) (hr : 0 < r) : (localValues A f a r).Nonempty :=
  radiusValues_nonempty ha (continuous_id.dist continuous_const).continuousAt (dist_self a) hr

theorem localInfimum_ne_top (ha : a ∈ closure A) (hr : 0 < r) : localInfimum A f a r ≠ ⊤ :=
  radiusInfimum_ne_top (localValues_nonempty ha hr)

theorem localInfimum_eq_bot_iff (ha : a ∈ closure A) (hr : 0 < r) :
    localInfimum A f a r = ⊥ ↔ ¬ BddBelow (localValues A f a r) :=
  radiusInfimum_eq_bot_iff (localValues_nonempty ha hr)

theorem localInfimum_eq_coe_iff (ha : a ∈ closure A) (hr : 0 < r) (b : ℝ) :
    localInfimum A f a r = (b : EReal) ↔ IsGLB (localValues A f a r) b :=
  radiusInfimum_eq_coe_iff (localValues_nonempty ha hr) b

theorem antitone_localInfimum (A : Set (Rn n)) (f : Rn n → ℝ) (a : Rn n) :
    Antitone (localInfimum A f a) := antitone_radiusInfimum A f _

/-- The extended-real liminf along `A` is the supremum of its local infima. -/
theorem liminf_nhdsWithin_eq_iSup_localInfimum (A : Set (Rn n)) (f : Rn n → ℝ) (a : Rn n) :
    (𝓝[A] a).liminf (fun x => (f x : EReal)) = ⨆ r > (0 : ℝ), localInfimum A f a r :=
  liminf_nhdsWithin_eq_iSup_radiusInfimum (metric_radius_basis A a)

/-- The local infima converge to the extended-real liminf. -/
theorem tendsto_localInfimum (A : Set (Rn n)) (f : Rn n → ℝ) (a : Rn n) :
    Tendsto (localInfimum A f a) (𝓝[>] (0 : ℝ)) (𝓝 ((𝓝[A] a).liminf (fun x => (f x : EReal)))) :=
  tendsto_radiusInfimum (metric_radius_basis A a)

end Infimum

namespace OMinStructure

variable (S : OMinStructure) {n : ℕ} {A : Set (Rn n)} {f d : Rn n → ℝ}

private theorem definable_radiusValues_relation (hf : S.DefinableMap A f) (hd : S.DefinableMap (univ : Set (Rn n)) d) :
    DefinableSetOf S.Definable {p : ℝ × ℝ | p.2 ∈ radiusValues A f d p.1} := by
  let Q := (ℝ × ℝ) × Rn n
  have hp := S.definableMap_prod_fst (ℝ × ℝ) (Rn n)
  have hx := S.definableMap_prod_snd (ℝ × ℝ) (Rn n)
  have hr := S.definable_comp hp (S.definableMap_prod_fst ℝ ℝ) (mapsTo_univ _ _)
  have hv := S.definable_comp hp (S.definableMap_prod_snd ℝ ℝ) (mapsTo_univ _ _)
  have hDist := S.definable_comp hx hd (mapsTo_univ _ _)
  have hBall : DefinableSetOf S.Definable {q : Q | d q.2 < q.1.1} := by
    simpa only [mem_univ, true_and] using S.definable_lt_of_definableMaps hDist hr
  have hVal : DefinableSetOf S.Definable {q : Q | (q.2, q.1.2) ∈ rawGraph A f} := by
    simpa only [mem_univ, true_and] using S.definable_preimageOn (S.definableMap_prodMk hx hv) hf
  have hR : DefinableSetOf S.Definable {q : Q | q.2 ∈ A ∧ d q.2 < q.1.1 ∧ f q.2 = q.1.2} := by
    have he : {q : Q | q.2 ∈ A ∧ d q.2 < q.1.1 ∧ f q.2 = q.1.2} =
        {q : Q | d q.2 < q.1.1} ∩ {q : Q | (q.2, q.1.2) ∈ rawGraph A f} := by
      ext q
      change (_ ∧ _ ∧ _) ↔ _ ∧ _ ∧ _
      rw [eq_comm (a := f q.2)]
      tauto
    rw [he]
    exact S.definable_inter hBall hVal
  have he : {p : ℝ × ℝ | p.2 ∈ radiusValues A f d p.1} =
      {p : ℝ × ℝ | ∃ x ∈ A, d x < p.1 ∧ f x = p.2} := by
    ext p
    constructor
    · rintro ⟨x, ⟨hx, hd⟩, he⟩
      exact ⟨x, hx, hd, he⟩
    · rintro ⟨x, hx, hd, he⟩
      exact ⟨x, ⟨hx, hd⟩, he⟩
  rw [he]
  exact S.definable_existsLast hR

private def lowerBoundRelation (A : Set (Rn n)) (f d : Rn n → ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ lowerBounds (radiusValues A f d p.1)}

private theorem definable_lowerBoundRelation (hf : S.DefinableMap A f) (hd : S.DefinableMap (univ : Set (Rn n)) d) :
    DefinableSetOf S.Definable (lowerBoundRelation A f d) := by
  let Q := (ℝ × ℝ) × ℝ
  have hp := S.definableMap_prod_fst (ℝ × ℝ) ℝ
  have hx := S.definableMap_prod_snd (ℝ × ℝ) ℝ
  have hr := S.definable_comp hp (S.definableMap_prod_fst ℝ ℝ) (mapsTo_univ _ _)
  have hb := S.definable_comp hp (S.definableMap_prod_snd ℝ ℝ) (mapsTo_univ _ _)
  have hV : DefinableSetOf S.Definable {q : Q | q.2 ∈ radiusValues A f d q.1.1} := by
    simpa only [mem_univ, true_and] using
      S.definable_preimageOn (S.definableMap_prodMk hr hx) (S.definable_radiusValues_relation hf hd)
  have hL : DefinableSetOf S.Definable {q : Q | q.2 < q.1.2} := by
    simpa only [mem_univ, true_and] using S.definable_lt_of_definableMaps hx hb
  have hR := S.definable_existsLast (P := fun (p : ℝ × ℝ) (u : ℝ) =>
    u ∈ radiusValues A f d p.1 ∧ u < p.2) (S.definable_inter hV hL)
  have he : lowerBoundRelation A f d = {p : ℝ × ℝ | ∃ u, u ∈ radiusValues A f d p.1 ∧ u < p.2}ᶜ := by
    ext p
    simp only [lowerBoundRelation, mem_setOf_eq, mem_compl_iff, mem_lowerBounds, not_exists, not_and, not_lt]
  rw [he]
  exact S.definable_compl hR

private theorem definable_isGLB_radiusValues (hf : S.DefinableMap A f) (hd : S.DefinableMap (univ : Set (Rn n)) d) :
    DefinableSetOf S.Definable {p : ℝ × ℝ | IsGLB (radiusValues A f d p.1) p.2} := by
  let Q := (ℝ × ℝ) × ℝ
  have hBound := S.definable_lowerBoundRelation hf hd
  have hp := S.definableMap_prod_fst (ℝ × ℝ) ℝ
  have hx := S.definableMap_prod_snd (ℝ × ℝ) ℝ
  have hr := S.definable_comp hp (S.definableMap_prod_fst ℝ ℝ) (mapsTo_univ _ _)
  have hb := S.definable_comp hp (S.definableMap_prod_snd ℝ ℝ) (mapsTo_univ _ _)
  have hV : DefinableSetOf S.Definable {q : Q | q.2 ∈ lowerBounds (radiusValues A f d q.1.1)} := by
    simpa only [lowerBoundRelation, mem_univ, true_and, mem_setOf_eq] using
      S.definable_preimageOn (S.definableMap_prodMk hr hx) hBound
  have hL : DefinableSetOf S.Definable {q : Q | q.1.2 < q.2} := by
    simpa only [mem_univ, true_and] using S.definable_lt_of_definableMaps hb hx
  have hR := S.definable_existsLast (P := fun (p : ℝ × ℝ) (u : ℝ) =>
    u ∈ lowerBounds (radiusValues A f d p.1) ∧ p.2 < u) (S.definable_inter hV hL)
  have he : {p : ℝ × ℝ | IsGLB (radiusValues A f d p.1) p.2} =
      lowerBoundRelation A f d ∩ {p | ∃ u, u ∈ lowerBounds (radiusValues A f d p.1) ∧ p.2 < u}ᶜ := by
    ext p
    change (_ ∧ p.2 ∈ upperBounds _) ↔ _ ∧ _
    simp only [lowerBoundRelation, mem_setOf_eq, mem_compl_iff,
      mem_upperBounds, not_exists, not_and, not_lt]
  rw [he]
  exact S.definable_inter hBound (S.definable_compl hR)

/-- The positive radii for which the local infimum equals negative infinity
form a definable subset of the real line. -/
theorem definable_radiusInfimum_bot_locus (hf : S.DefinableMap A f) (hd : S.DefinableMap (univ : Set (Rn n)) d)
    (hV : ∀ r > 0, (radiusValues A f d r).Nonempty) :
    DefinableSetOf S.Definable {r : ℝ | 0 < r ∧ radiusInfimum A f d r = ⊥} := by
  have hBound := S.definable_lowerBoundRelation hf hd
  have hBdd : DefinableSetOf S.Definable {r : ℝ | BddBelow (radiusValues A f d r)} :=
    S.definable_existsLast hBound
  have he : {r : ℝ | 0 < r ∧ radiusInfimum A f d r = ⊥} = Ioi 0 ∩ {r | BddBelow (radiusValues A f d r)}ᶜ := by
    ext r
    change (0 < r ∧ radiusInfimum A f d r = ⊥) ↔ 0 < r ∧ ¬ BddBelow (radiusValues A f d r)
    exact and_congr_right (fun hr => radiusInfimum_eq_bot_iff (hV r hr))
  rw [he]
  exact S.definable_inter (S.definableIoi 0) (S.definable_compl hBdd)

/-- The finite-valued part of the local infimum is a definable real function. -/
theorem definable_radiusInfimum_toReal (hf : S.DefinableMap A f) (hd : S.DefinableMap (univ : Set (Rn n)) d)
    (hV : ∀ r > 0, (radiusValues A f d r).Nonempty) :
    S.DefinableMap {r : ℝ | 0 < r ∧ radiusInfimum A f d r ≠ ⊥}
      (fun r => (radiusInfimum A f d r).toReal) := by
  let D : Set ℝ := {r | 0 < r ∧ radiusInfimum A f d r ≠ ⊥}
  let g (r : ℝ) := (radiusInfimum A f d r).toReal
  change DefinableSetOf S.Definable (rawGraph D g)
  have hR : DefinableSetOf S.Definable {p : ℝ × ℝ | 0 < p.1} := by
    simpa only [mem_univ, true_and] using S.definable_preimageOn (S.definableMap_prod_fst ℝ ℝ) (S.definableIoi 0)
  have he : rawGraph D g = {p : ℝ × ℝ | 0 < p.1} ∩ {p | IsGLB (radiusValues A f d p.1) p.2} := by
    ext p
    change (0 < p.1 ∧ radiusInfimum A f d p.1 ≠ ⊥) ∧ p.2 = g p.1 ↔
      0 < p.1 ∧ IsGLB (radiusValues A f d p.1) p.2
    constructor
    · rintro ⟨⟨hr, hBot⟩, h⟩
      have hEq := EReal.coe_toReal (radiusInfimum_ne_top (hV p.1 hr)) hBot
      exact ⟨hr, (radiusInfimum_eq_coe_iff (hV p.1 hr) p.2).mp (h ▸ hEq.symm)⟩
    · rintro ⟨hr, h⟩
      have hEq := (radiusInfimum_eq_coe_iff (hV p.1 hr) p.2).mpr h
      exact ⟨⟨hr, hEq ▸ EReal.coe_ne_bot _⟩, by simp only [g, hEq, EReal.toReal_coe]⟩
  rw [he]
  exact S.definable_inter hR (S.definable_isGLB_radiusValues hf hd)

private theorem definable_distance_to_center (a : Rn n) :
    S.DefinableMap (univ : Set (Rn n)) (fun x => dist x a) :=
  S.definableMap_dist (S.definableMap_coordinateEmbedding (Embedding.refl _) S.definable_univ)
    (S.definable_const _ a S.definable_univ)

variable {a : Rn n}

/-- The negative-infinity locus for the canonical metric is definable. -/
theorem definable_localInfimum_bot_locus (hf : S.DefinableMap A f) (ha : a ∈ closure A) :
    DefinableSetOf S.Definable {r : ℝ | 0 < r ∧ localInfimum A f a r = ⊥} :=
  S.definable_radiusInfimum_bot_locus hf (S.definable_distance_to_center a)
    (fun _ hr => localValues_nonempty ha hr)

/-- The finite-valued part for the canonical metric is a definable real function. -/
theorem definable_localInfimum_toReal (hf : S.DefinableMap A f) (ha : a ∈ closure A) :
    S.DefinableMap {r : ℝ | 0 < r ∧ localInfimum A f a r ≠ ⊥}
      (fun r => (localInfimum A f a r).toReal) :=
  S.definable_radiusInfimum_toReal hf (S.definable_distance_to_center a)
    (fun _ hr => localValues_nonempty ha hr)

end OMinStructure

end LeanOMIN
