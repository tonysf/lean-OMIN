import LeanOMIN.Chapter3.FiberClosure
import LeanOMIN.Chapter5.FiberTransfer
import LeanOMIN.Chapter5.TypeGerms
import Mathlib.Topology.Algebra.Order.Field

/-!
# Closure and generic fibers

Coste, Exercise 5.10. The germ field carries its order topology. A generic
fiber of the family of real fiber closures is the closure of the generic fiber.
-/

open Set Filter Function
open scoped Topology

namespace LeanOMIN

namespace DefinableGerm

/-- The order topology on the field of definable germs. -/
scoped instance orderTopologicalSpace {S : OMinStructure} {m : ℕ} {l : Filter (Rn m)}
    [DecidesDefinable S l] : TopologicalSpace (DefinableGerm S l) := Preorder.topology _

scoped instance instOrderTopology {S : OMinStructure} {m : ℕ} {l : Filter (Rn m)}
    [DecidesDefinable S l] : OrderTopology (DefinableGerm S l) := ⟨rfl⟩

end DefinableGerm

open scoped DefinableGerm

/-- Positive-radius coordinate boxes form a neighborhood basis in a finite product. -/
theorem nhds_basis_coordinate_boxes {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {n : ℕ}
    (x : Fin n → 𝕜) : (𝓝 x).HasBasis (fun r : 𝕜 => 0 < r)
      (fun r => {y : Fin n → 𝕜 | ∀ i, |y i - x i| < r}) := by
  rw [nhds_pi]
  have h := Filter.hasBasis_pi_same_index (fun i : Fin n => nhds_basis_abs_sub_lt (x i))
    (fun I k hI hk => by
      by_cases hNe : I.Nonempty
      · obtain ⟨i, hi, hMin⟩ := I.exists_min_image k hI hNe
        exact ⟨k i, hk i hi, fun j hj _ hv => hv.trans_le (hMin j hj)⟩
      · rw [not_nonempty_iff_eq_empty.mp hNe]
        exact ⟨1, zero_lt_one, fun _ hj => hj.elim⟩)
  refine h.to_hasBasis ?_ ?_
  · rintro ⟨I, r⟩ ⟨_, hr⟩
    exact ⟨r, hr, fun y hy i _ => hy i⟩
  · intro r hr
    exact ⟨⟨univ, r⟩, ⟨finite_univ, hr⟩, fun y hy i => hy i (mem_univ i)⟩

theorem mem_closure_iff_coordinate_boxes {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {n : ℕ}
    {A : Set (Fin n → 𝕜)} {x : Fin n → 𝕜} : x ∈ closure A ↔
    ∀ r : 𝕜, 0 < r → ∃ y ∈ A, ∀ i, |y i - x i| < r := by
  rw [mem_closure_iff_nhds]
  constructor
  · intro h r hr
    obtain ⟨y, hy, hyA⟩ := h _ ((nhds_basis_coordinate_boxes x).mem_of_mem hr)
    exact ⟨y, hyA, hy⟩
  · intro h U hU
    obtain ⟨r, hr, hSub⟩ := (nhds_basis_coordinate_boxes x).mem_iff.mp hU
    obtain ⟨y, hy, hBox⟩ := h r hr
    exact ⟨y, hSub hBox, hy⟩

variable {S : OMinStructure} {m n : ℕ} {A : Set (Rn (m + n))}

/-- Regard a family in appended coordinates as a set in the corresponding product. -/
def coordinateFamily (A : Set (Rn (m + n))) : Set (Rn m × Rn n) :=
  {p | Fin.append p.1 p.2 ∈ A}

@[simp] theorem encodeSet_coordinateFamily (A : Set (Rn (m + n))) :
    encodeSet (Rn m × Rn n) (coordinateFamily A) = A := by
  ext z
  change Fin.append (splitAtEquiv m n z).1 (splitAtEquiv m n z).2 ∈ A ↔ z ∈ A
  rw [← splitAtEquiv_symm_apply, Prod.mk.eta, Equiv.symm_apply_apply]

theorem definable_coordinateFamily (hA : S.Definable A) :
    DefinableSetOf S.Definable (coordinateFamily A) := by
  change S.Definable (encodeSet _ _)
  rwa [encodeSet_coordinateFamily]

private theorem mem_encodeSet_append_pair {P : Type*} [RnEncoding P]
    (X : Set (P × Rn n)) (t : P) (x : Rn n) :
    Fin.append (RnEncoding.equiv t) x ∈ encodeSet (P × Rn n) X ↔ (t, x) ∈ X := by
  have he : (RnEncoding.equiv (α := P × Rn n)) (t, x) = Fin.append (RnEncoding.equiv t) x := by
    change (splitAtEquiv (RnEncoding.dim P) n).symm (RnEncoding.equiv t, x) = _
    exact splitAtEquiv_symm_apply _ _
  rw [← he]
  change (RnEncoding.equiv (α := P × Rn n)).symm (RnEncoding.equiv (t, x)) ∈ X ↔ _
  rw [Equiv.symm_apply_apply]

@[simp] theorem coordinateFamily_encodeSet (X : Set (Rn m × Rn n)) :
    coordinateFamily (encodeSet (Rn m × Rn n) X) = X := by
  ext ⟨t, x⟩
  exact mem_encodeSet_append_pair X t x

/-- Take the closure of each fiber of a family indexed by a coordinatized type. -/
def fiberClosureFamily {P : Type*} (X : Set (P × Rn n)) : Set (P × Rn n) :=
  {p | p.2 ∈ closure {x | (p.1, x) ∈ X}}

private theorem encodeSet_fiberClosureFamily {P : Type*} [RnEncoding P]
    (X : Set (P × Rn n)) :
    encodeSet (P × Rn n) (fiberClosureFamily X) = fiberwiseClosure (encodeSet (P × Rn n) X) := by
  ext z
  obtain ⟨⟨t, y⟩, rfl⟩ := (splitAtEquiv (RnEncoding.dim P) n).symm.surjective z
  obtain ⟨p, rfl⟩ := (RnEncoding.equiv (α := P)).surjective t
  rw [splitAtEquiv_symm_apply, mem_encodeSet_append_pair, fin_append_mem_fiberwiseClosure]
  have he : coordinateFiber (RnEncoding.equiv p) (encodeSet (P × Rn n) X) =
      {x | (p, x) ∈ X} := Set.ext fun x => mem_encodeSet_append_pair X p x
  rw [he]
  rfl

theorem definable_fiberClosureFamily [DefinableRealField S] {P : Type*} [RnEncoding P]
    {X : Set (P × Rn n)} (hX : DefinableSetOf S.Definable X) :
    DefinableSetOf S.Definable (fiberClosureFamily X) := by
  change S.Definable (encodeSet _ _)
  rw [encodeSet_fiberClosureFamily]
  exact S.definableFiberwiseClosure hX

@[simp] theorem coordinateFamily_inter (A B : Set (Rn (m + n))) :
    coordinateFamily (A ∩ B) = coordinateFamily A ∩ coordinateFamily B := rfl

@[simp] theorem coordinateFamily_diff (A B : Set (Rn (m + n))) :
    coordinateFamily (A \ B) = coordinateFamily A \ coordinateFamily B := rfl

/-- Closedness relative to `Y` can be checked using ambient closure. -/
theorem isClosed_subtype_preimage_iff {α : Type*} [TopologicalSpace α]
    {X Y : Set α} (hXY : X ⊆ Y) :
    IsClosed ((Subtype.val : Y → α) ⁻¹' X) ↔ closure X ∩ Y ⊆ X := by
  have hImage : (Subtype.val : Y → α) '' ((Subtype.val : Y → α) ⁻¹' X) = X :=
    image_preimage_eq_of_subset (by simpa only [Subtype.range_val] using hXY)
  rw [← closure_subset_iff_isClosed, Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
    hImage]
  exact ⟨fun h x hx => h (show (⟨x, hx.2⟩ : Y) ∈ Subtype.val ⁻¹' closure X from hx.1),
    fun h x hx => h ⟨hx, x.property⟩⟩

private def radiusHits (A : Set (Rn (m + n))) (f : Rn m → Rn n) :
    Set ((Rn m × ℝ) × Rn n) :=
  {p | (p.1.1, p.2) ∈ coordinateFamily A ∧ dist p.2 (f p.1.1) < p.1.2}

private theorem definable_radiusHits [DefinableRealField S]
    (hA : S.Definable A) {f : Rn m → Rn n} (hf : S.DefinableMap univ f) :
    DefinableSetOf S.Definable (radiusHits A f) := by
  let P := Rn m × ℝ
  let Q := P × Rn n
  have hFirst := S.definableMap_prod_fst P (Rn n)
  have hx : S.DefinableMap (univ : Set Q) (fun p => p.1.1) :=
    S.definable_comp hFirst (S.definableMap_prod_fst _ _) (mapsTo_univ _ _)
  have hy := S.definableMap_prod_snd P (Rn n)
  have hr : S.DefinableMap (univ : Set Q) (fun p => p.1.2) :=
    S.definable_comp hFirst (S.definableMap_prod_snd _ _) (mapsTo_univ _ _)
  have hc := S.definable_comp hx hf (mapsTo_univ _ _)
  have hBall : DefinableSetOf S.Definable {p : (Rn n × ℝ) × Rn n | dist p.2 p.1.1 < p.1.2} :=
    S.definableVariableBallRelation n
  simpa only [radiusHits, mem_univ, true_and] using S.definable_inter
    (S.definable_preimageOn (S.definableMap_prodMk hx hy) (definable_coordinateFamily hA))
    (S.definable_preimageOn (S.definableMap_prodMk (S.definableMap_prodMk hc hr) hy) hBall)

private theorem definable_fixed_radiusHits [DefinableRealField S]
    (hA : S.Definable A) {f : Rn m → Rn n} {r : Rn m → ℝ}
    (hf : S.DefinableMap univ f) (hr : S.DefinableMap univ r) :
    DefinableSetOf S.Definable {p : Rn m × Rn n | ((p.1, r p.1), p.2) ∈ radiusHits A f} := by
  have hFirst := S.definableMap_prod_fst (Rn m) (Rn n)
  have hSecond := S.definableMap_prod_snd (Rn m) (Rn n)
  have hR := S.definable_comp hFirst hr (mapsTo_univ _ _)
  simpa only [mem_univ, true_and] using S.definable_preimageOn
    (S.definableMap_prodMk (S.definableMap_prodMk hFirst hR) hSecond) (definable_radiusHits hA hf)

private theorem definable_empty_radius [DefinableRealField S]
    (hA : S.Definable A) {f : Rn m → Rn n} (hf : S.DefinableMap univ f) :
    DefinableSetOf S.Definable {p : Rn m × ℝ | 0 < p.2 ∧ ¬ ∃ y, (p, y) ∈ radiusHits A f} := by
  let P := Rn m × ℝ
  have hPos : DefinableSetOf S.Definable {p : P | 0 < p.2} := by
    simpa only [mem_univ, true_and] using S.definable_preimageOn
      (S.definableMap_prod_snd (Rn m) ℝ) (S.definableIoi 0)
  have hHit : DefinableSetOf S.Definable {p : P | ∃ y, (p, y) ∈ radiusHits A f} :=
    S.definable_existsLast (definable_radiusHits hA hf)
  exact S.definable_inter hPos (S.definable_compl hHit)

namespace DefinableGerm

variable {l : Filter (Rn m)} [DecidesDefinable S l]

theorem ofFun_pos_iff {r : Rn m → ℝ} (hr : S.DefinableMap univ r) :
    0 < ofFun (l := l) r hr ↔ ∀ᶠ t in l, 0 < r t := by
  have hZero : S.DefinableMap univ (fun _ : Rn m => (0 : ℝ)) := S.definable_const _ 0 S.definable_univ
  change ofFun (l := l) _ hZero < ofFun r hr ↔ _
  exact ofFun_lt_iff

variable [DefinableRealField S]

private theorem ofFun_abs_sub_lt_iff {f g r : Rn m → ℝ} (hf : S.DefinableMap univ f)
    (hg : S.DefinableMap univ g) (hr : S.DefinableMap univ r) :
    |ofFun (l := l) g hg - ofFun f hf| < ofFun r hr ↔ ∀ᶠ t in l, |g t - f t| < r t := by
  rw [abs_lt]
  have hSub := OMinStructure.definableMap_sub hg hf
  have hNeg := OMinStructure.definableMap_neg hr
  change (ofFun (l := l) _ hNeg < ofFun _ hSub ∧ ofFun _ hSub < ofFun r hr) ↔ _
  rw [ofFun_lt_iff, ofFun_lt_iff, ← eventually_and]
  simp only [abs_lt]

/-- The coordinate-box inequality for germ tuples is the eventual real sup-distance inequality. -/
theorem vectorOfFun_box_iff_eventually {f g : Rn m → Rn n} {r : Rn m → ℝ}
    (hf : S.DefinableMap univ f) (hg : S.DefinableMap univ g) (hr : S.DefinableMap univ r)
    (hrPos : 0 < ofFun (l := l) r hr) :
    (∀ i : Fin n, |vectorOfFun (l := l) g hg i - vectorOfFun (l := l) f hf i| < ofFun r hr) ↔
      ∀ᶠ t in l, dist (g t) (f t) < r t := by
  simp only [vectorOfFun, ofFun_abs_sub_lt_iff, ← eventually_all]
  constructor
  · intro h
    filter_upwards [h, (ofFun_pos_iff hr).mp hrPos] with t ht htPos
    exact (dist_pi_lt_iff htPos).mpr (fun i => by simpa only [Real.dist_eq] using ht i)
  · intro h
    filter_upwards [h] with t ht
    have htPos := dist_nonneg.trans_lt ht
    intro i
    simpa only [Real.dist_eq] using (dist_pi_lt_iff htPos).mp ht i

/-- Taking generic fibers commutes with fiberwise closure of a definable family. -/
theorem genericFiber_fiberwiseClosure (hA : S.Definable A) :
    genericFiber S l (coordinateFamily (fiberwiseClosure A)) =
      closure (genericFiber S l (coordinateFamily A)) := by
  letI : l.NeBot := DecidesDefinable.neBot (S := S)
  ext x
  obtain ⟨f, hf, rfl⟩ := exists_vectorRep x
  rw [vectorOfFun_mem_genericFiber_iff, mem_closure_iff_coordinate_boxes]
  simp only [coordinateFamily, mem_setOf_eq, fin_append_mem_fiberwiseClosure]
  constructor
  · intro h ρ hρ
    obtain ⟨r, hr, rfl⟩ := exists_rep ρ
    have hHits : ∀ᶠ t in l, ∃ y, ((t, r t), y) ∈ radiusHits A f := by
      filter_upwards [h, (ofFun_pos_iff hr).mp hρ] with t ht htPos
      obtain ⟨y, hy, hDist⟩ := Metric.mem_closure_iff.mp ht (r t) htPos
      exact ⟨y, hy, by simpa only [dist_comm] using hDist⟩
    obtain ⟨g, hg, hG⟩ := S.exists_definable_witness_eventually (definable_fixed_radiusHits hA hf hr) hHits
    refine ⟨vectorOfFun g hg, (vectorOfFun_mem_genericFiber_iff hg).mpr (hG.mono fun _ ht => ht.1),
      (vectorOfFun_box_iff_eventually hf hg hr hρ).mpr (hG.mono fun _ ht => ht.2)⟩
  · intro h
    by_contra hNot
    have hDef := definable_parameters_mem (definable_coordinateFamily (S.definableFiberwiseClosure hA)) hf
    have hBad : ∀ᶠ t in l, f t ∉ closure (coordinateFiber t A) := by
      have hBad' := (DecidesDefinable.mem_or_compl_mem (l := l) hDef).resolve_left (by
        simpa only [coordinateFamily, mem_setOf_eq, fin_append_mem_fiberwiseClosure] using hNot)
      simpa only [mem_compl_iff, coordinateFamily, mem_setOf_eq, fin_append_mem_fiberwiseClosure] using hBad'
    have hAvoid : ∀ᶠ t in l, ∃ r : ℝ, 0 < r ∧ ¬ ∃ y, ((t, r), y) ∈ radiusHits A f := by
      filter_upwards [hBad] with t ht
      rw [Metric.mem_closure_iff] at ht
      push Not at ht
      obtain ⟨r, hr, hR⟩ := ht
      refine ⟨r, hr, ?_⟩
      rintro ⟨y, hy, hDist⟩
      exact (not_lt_of_ge (hR y hy)) (by simpa only [dist_comm] using hDist)
    obtain ⟨r, hr, hR⟩ := S.exists_definable_witness_eventually (definable_empty_radius hA hf) hAvoid
    have hPos : 0 < ofFun (l := l) r hr := (ofFun_pos_iff hr).mpr (hR.mono fun _ ht => ht.1)
    obtain ⟨y, hy, hNear⟩ := h (ofFun r hr) hPos
    obtain ⟨g, hg, rfl⟩ := exists_vectorRep y
    have hMem := (vectorOfFun_mem_genericFiber_iff hg).mp hy
    have hDist := (vectorOfFun_box_iff_eventually hf hg hr hPos).mp hNear
    have hImpossible : ∀ᶠ _ in l, False := by
      filter_upwards [hR, hMem, hDist] with t hRt hMt hDt
      exact hRt.2 ⟨g t, hMt, hDt⟩
    exact hImpossible.exists.choose_spec

theorem genericFiber_fiberClosureFamily {X : Set (Rn m × Rn n)}
    (hX : DefinableSetOf S.Definable X) :
    genericFiber S l (fiberClosureFamily X) = closure (genericFiber S l X) := by
  have he : fiberClosureFamily X = coordinateFamily (fiberwiseClosure (encodeSet _ X)) := by
    rw [← encodeSet_fiberClosureFamily, coordinateFamily_encodeSet]
  rw [he, genericFiber_fiberwiseClosure hX, coordinateFamily_encodeSet]

theorem vectorOfFun_mem_closure_genericFiber_iff {X : Set (Rn m × Rn n)}
    (hX : DefinableSetOf S.Definable X) {f : Rn m → Rn n} (hf : S.DefinableMap univ f) :
    vectorOfFun (l := l) f hf ∈ closure (genericFiber S l X) ↔
      ∀ᶠ t in l, f t ∈ closure {x | (t, x) ∈ X} := by
  rw [← genericFiber_fiberClosureFamily hX, vectorOfFun_mem_genericFiber_iff]
  rfl

/-- Relative closedness in a generic fiber is equivalent to relative closedness
of the real fibers on a large set of parameters. -/
theorem genericFiber_isClosed_subtype_preimage_iff_eventually {B : Set (Rn (m + n))}
    (hA : S.Definable A) (hB : S.Definable B) (hAB : A ⊆ B) :
    IsClosed ((Subtype.val : genericFiber S l (coordinateFamily B) → Fin n → DefinableGerm S l) ⁻¹'
      genericFiber S l (coordinateFamily A)) ↔
    ∀ᶠ t in l, IsClosed ((Subtype.val : coordinateFiber t B → Rn n) ⁻¹' coordinateFiber t A) := by
  have hGenSub : genericFiber S l (coordinateFamily A) ⊆ genericFiber S l (coordinateFamily B) :=
    genericFiber_mono (fun _ hx => hAB hx)
  rw [isClosed_subtype_preimage_iff hGenSub, ← genericFiber_fiberwiseClosure hA,
    ← genericFiber_inter, ← coordinateFamily_inter]
  have hDef := definable_coordinateFamily (S.definable_inter (S.definableFiberwiseClosure hA) hB)
  refine (genericFiber_subset_iff_eventually hDef (definable_coordinateFamily hA)).trans ?_
  apply eventually_congr
  exact Eventually.of_forall fun t => by
    rw [isClosed_subtype_preimage_iff (show coordinateFiber t A ⊆ coordinateFiber t B from
      fun _ hy => hAB hy)]
    simp only [coordinateFamily, mem_setOf_eq, mem_inter_iff, fin_append_mem_fiberwiseClosure,
      Set.subset_def, coordinateFiber]

end DefinableGerm

end LeanOMIN
