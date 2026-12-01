import LeanOMIN.Chapter4.SimplexFaces
import LeanOMIN.Chapter5.TypeGerms
import LeanOMIN.Ominimal.LinearAlgebra

/-!
# Extension of definable sets and polyhedra

Coste, §5.4. A definable subset of real coordinate space extends to the
field of germs by taking the generic fiber of its constant family.
-/

open Set Filter Function Geometry
open scoped BigOperators

namespace LeanOMIN.DefinableType

variable {S : OMinStructure} {m n : ℕ}

/-- The extension of a real set to the germ field at `p`. -/
def extend (p : DefinableType S m) (A : Set (Rn n)) : Set (Fin n → p.GermField) :=
  p.fiber (univ ×ˢ A)

/-- Embed a real coordinate vector in the corresponding space over the germ field. -/
def realVector (p : DefinableType S m) (x : Rn n) : Fin n → p.GermField :=
  fun i => DefinableGerm.ofReal S p.toFilter (x i)

theorem realVector_injective (p : DefinableType S m) :
    Injective (p.realVector : Rn n → Fin n → p.GermField) := by
  letI := p.toFilter_neBot
  intro x y he
  funext i
  exact DefinableGerm.ofReal_injective (congrFun he i)

/-- Coste, Exercise 5.12. Extension recovers the original set on real points. -/
@[simp] theorem realVector_mem_extend_iff (p : DefinableType S m) (x : Rn n)
    (A : Set (Rn n)) : p.realVector x ∈ p.extend A ↔ x ∈ A := by
  letI := p.toFilter_neBot
  have hf : S.DefinableMap univ (fun _ : Rn m => x) := S.definable_const _ x S.definable_univ
  change DefinableGerm.vectorOfFun (l := p.toFilter) _ hf ∈
    DefinableGerm.genericFiber S p.toFilter (univ ×ˢ A) ↔ _
  rw [DefinableGerm.vectorOfFun_mem_genericFiber_iff]
  simp

private theorem definable_constantFamily (S : OMinStructure) {A : Set (Rn n)}
    (hA : S.Definable A) : DefinableSetOf S.Definable ((univ : Set (Rn m)) ×ˢ A) := by
  change S.Definable (encodeSet _ _)
  exact S.definable_prod S.definable_univ hA

@[simp] theorem extend_empty (p : DefinableType S m) :
    p.extend (∅ : Set (Rn n)) = ∅ := by
  letI := p.toFilter_neBot
  ext x
  obtain ⟨f, hf, rfl⟩ := DefinableGerm.exists_vectorRep x
  change (DefinableGerm.vectorOfFun (l := p.toFilter) f hf ∈
    DefinableGerm.genericFiber S p.toFilter (univ ×ˢ (∅ : Set (Rn n)))) ↔ _
  rw [DefinableGerm.vectorOfFun_mem_genericFiber_iff]
  simpa using Filter.neBot_iff.mp p.toFilter_neBot

theorem extend_union (p : DefinableType S m) {A B : Set (Rn n)} (hA : S.Definable A)
    (hB : S.Definable B) : p.extend (A ∪ B) = p.extend A ∪ p.extend B := by
  rw [extend, extend, extend, prod_union]
  exact DefinableGerm.genericFiber_union (definable_constantFamily S hA)
    (definable_constantFamily S hB)

theorem extend_inter (p : DefinableType S m) (A B : Set (Rn n)) :
    p.extend (A ∩ B) = p.extend A ∩ p.extend B := by
  rw [extend, extend, extend, prod_inter]
  exact DefinableGerm.genericFiber_inter _ _

theorem extend_mono (p : DefinableType S m) {A B : Set (Rn n)} (h : A ⊆ B) :
    p.extend A ⊆ p.extend B :=
  DefinableGerm.genericFiber_mono (fun _ hx => ⟨hx.1, h hx.2⟩)

private theorem definable_biUnion (S : OMinStructure) {ι : Type*} (I : Finset ι)
    (A : ι → Set (Rn n)) (hA : ∀ i ∈ I, S.Definable (A i)) :
    S.Definable (⋃ i ∈ I, A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using S.definable_empty (n := n)
  | insert i I hi ih =>
      rw [Finset.set_biUnion_insert]
      exact S.definable_union (hA i (Finset.mem_insert_self _ _))
        (ih fun j hj => hA j (Finset.mem_insert_of_mem hj))

/-- Extension commutes with finite unions of definable sets. -/
theorem extend_biUnion (p : DefinableType S m) {ι : Type*} (I : Finset ι)
    (A : ι → Set (Rn n)) (hA : ∀ i ∈ I, S.Definable (A i)) :
    p.extend (⋃ i ∈ I, A i) = ⋃ i ∈ I, p.extend (A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
      have hTail j (hj : j ∈ I) := hA j (Finset.mem_insert_of_mem hj)
      rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert,
        p.extend_union (hA i (Finset.mem_insert_self _ _)) (definable_biUnion S I A hTail),
        ih hTail]

private def admissibleWeight {𝕜 : Type*} [Zero 𝕜] [Preorder 𝕜] (strict : Bool) (a : 𝕜) : Prop :=
  if strict then 0 < a else 0 ≤ a

private def weightedVector {𝕜 : Type*} [Semiring 𝕜] {d n : ℕ}
    (v : Fin d → Fin n → 𝕜) (w : Fin d → 𝕜) : Fin n → 𝕜 :=
  fun j => ∑ i, w i * v i j

/-- Barycentric realization over an ordered scalar ring. Strictly positive
weights give the open simplex, including the zero-dimensional case. -/
def barycentricSimplex {𝕜 : Type*} [Semiring 𝕜] [Preorder 𝕜] {d n : ℕ}
    (strict : Bool) (v : Fin d → Fin n → 𝕜) : Set (Fin n → 𝕜) :=
  {x | ∃ w : Fin d → 𝕜, (∀ i, admissibleWeight strict (w i)) ∧ ∑ i, w i = 1 ∧
    weightedVector v w = x}

private def barycentricRelation {𝕜 : Type*} [Semiring 𝕜] [Preorder 𝕜] {d n : ℕ}
    (strict : Bool) (v : Fin d → Fin n → 𝕜) : Set (Fin (n + d) → 𝕜) :=
  {z | (∀ i : Fin d, admissibleWeight strict (z (Fin.natAdd n i))) ∧
    (∑ i : Fin d, z (Fin.natAdd n i)) = 1 ∧
    ∀ j : Fin n, (∑ i : Fin d, z (Fin.natAdd n i) * v i j) = z (Fin.castAdd d j)}

private theorem mem_barycentricSimplex_iff {𝕜 : Type*} [Semiring 𝕜] [Preorder 𝕜] {d : ℕ}
    {strict : Bool} {v : Fin d → Fin n → 𝕜} {x : Fin n → 𝕜} :
    x ∈ barycentricSimplex strict v ↔
      ∃ w : Fin d → 𝕜, Fin.append x w ∈ barycentricRelation strict v := by
  simp only [barycentricSimplex, barycentricRelation, weightedVector, mem_setOf_eq,
    Fin.append_left, Fin.append_right, funext_iff]

private theorem definable_barycentricRelation (S : OMinStructure) {d : ℕ}
    (strict : Bool) (v : Fin d → Rn n) : S.Definable (barycentricRelation strict v) := by
  let Z := Rn (n + d)
  have hUniv : DefinableSetOf S.Definable (univ : Set Z) := S.definable_univ
  have hCoord (i : Fin d) : S.DefinableMap (univ : Set Z) (fun z => z (Fin.natAdd n i)) :=
    S.definableCoordinateEval _
  have hZero : S.DefinableMap (univ : Set Z) (fun _ => (0 : ℝ)) := S.definable_const _ 0 hUniv
  have hOne : S.DefinableMap (univ : Set Z) (fun _ => (1 : ℝ)) := S.definable_const _ 1 hUniv
  have hBound (i : Fin d) : S.Definable {z : Z | admissibleWeight strict (z (Fin.natAdd n i))} := by
    cases strict
    · have h := S.definable_compl (S.definable_lt_of_definableMaps (hCoord i) hZero)
      change S.Definable {z : Z | ¬ (z ∈ (univ : Set Z) ∧ z (Fin.natAdd n i) < 0)} at h
      simpa only [admissibleWeight, Bool.false_eq_true, if_false, mem_univ, true_and, not_lt] using h
    · simpa only [admissibleWeight, if_true, mem_univ, true_and] using
        S.definable_lt_of_definableMaps hZero (hCoord i)
  have hSumMap : S.DefinableMap (univ : Set Z) (fun z => ∑ i : Fin d, z (Fin.natAdd n i)) :=
    OMinStructure.definableMap_finset_sum hUniv Finset.univ fun i _ => hCoord i
  have hSum : S.Definable {z : Z | (∑ i : Fin d, z (Fin.natAdd n i)) = 1} := by
    simpa only [mem_univ, true_and] using S.definable_eq_of_definableMaps hSumMap hOne
  have hCoordinate (j : Fin n) :
      S.Definable {z : Z | (∑ i : Fin d, z (Fin.natAdd n i) * v i j) = z (Fin.castAdd d j)} := by
    have hLinear : S.DefinableMap (univ : Set Z)
        (fun z => ∑ i : Fin d, z (Fin.natAdd n i) * v i j) :=
      OMinStructure.definableMap_finset_sum hUniv Finset.univ fun i _ =>
        OMinStructure.definableMap_mul (hCoord i) (S.definable_const _ _ hUniv)
    simpa only [mem_univ, true_and] using
      S.definable_eq_of_definableMaps hLinear (S.definableCoordinateEval (Fin.castAdd d j))
  exact S.definable_inter (S.definable_setOf_forall hBound)
    (S.definable_inter hSum (S.definable_setOf_forall hCoordinate))

theorem definable_barycentricSimplex (S : OMinStructure) {d : ℕ}
    (strict : Bool) (v : Fin d → Rn n) : S.Definable (barycentricSimplex strict v) := by
  have he : barycentricSimplex strict v = prefixProjection n d (barycentricRelation strict v) := by
    ext x
    exact mem_barycentricSimplex_iff.trans mem_prefixProjection.symm
  rw [he]
  exact S.definable_projection (definable_barycentricRelation S strict v)

private theorem ofFun_finset_sum {ι : Type*} {l : Filter (Rn m)}
    (I : Finset ι) (f : ι → Rn m → ℝ) (hf : ∀ i, S.DefinableMap univ (f i)) :
    DefinableGerm.ofFun (l := l) (fun t => ∑ i ∈ I, f i t)
      (OMinStructure.definableMap_finset_sum
        (show DefinableSetOf S.Definable (univ : Set (Rn m)) from S.definable_univ) I
        fun i _ => hf i) =
        ∑ i ∈ I, DefinableGerm.ofFun (l := l) (f i) (hf i) := by
  apply Subtype.ext
  change (Germ.coeRingHom l) (fun t => ∑ i ∈ I, f i t) =
    (definableGermRing S l).subtype (∑ i ∈ I, DefinableGerm.ofFun (f i) (hf i))
  have he : (fun t => ∑ i ∈ I, f i t) = ∑ i ∈ I, f i := by
    funext t
    exact (Finset.sum_apply t I f).symm
  rw [he, map_sum, map_sum]
  rfl

private theorem extend_barycentricRelation (p : DefinableType S m) {d : ℕ}
    (strict : Bool) (v : Fin d → Rn n) :
    p.extend (barycentricRelation strict v) = barycentricRelation strict (fun i => p.realVector (v i)) := by
  let l := p.toFilter
  let E := DefinableGerm S l
  letI : DecidesDefinable S l := inferInstanceAs (DecidesDefinable S p.toFilter)
  ext z
  obtain ⟨f, hf, rfl⟩ := DefinableGerm.exists_vectorRep z
  let g (j : Fin (n + d)) (t : Rn m) : ℝ := f t j
  have hg (j : Fin (n + d)) : S.DefinableMap univ (g j) := S.definableMap_coordinate hf j
  have hZero : S.DefinableMap (univ : Set (Rn m)) (fun _ => (0 : ℝ)) :=
    S.definable_const _ 0 S.definable_univ
  have hOne : S.DefinableMap (univ : Set (Rn m)) (fun _ => (1 : ℝ)) :=
    S.definable_const _ 1 S.definable_univ
  have hBound (i : Fin d) :
      admissibleWeight strict (DefinableGerm.ofFun (l := l) (g (Fin.natAdd n i)) (hg _)) ↔
        ∀ᶠ t in l, admissibleWeight strict (g (Fin.natAdd n i) t) := by
    cases strict
    · change DefinableGerm.ofFun (l := l) _ hZero ≤ DefinableGerm.ofFun (g (Fin.natAdd n i)) (hg _) ↔ _
      exact DefinableGerm.ofFun_le_iff
    · change DefinableGerm.ofFun (l := l) _ hZero < DefinableGerm.ofFun (g (Fin.natAdd n i)) (hg _) ↔ _
      exact DefinableGerm.ofFun_lt_iff
  have hSum : (∑ i : Fin d, DefinableGerm.ofFun (l := l) (g (Fin.natAdd n i)) (hg _)) = (1 : E) ↔
      ∀ᶠ t in l, (∑ i : Fin d, g (Fin.natAdd n i) t) = 1 := by
    rw [← ofFun_finset_sum Finset.univ _ (fun i : Fin d => hg (Fin.natAdd n i))]
    change DefinableGerm.ofFun (l := l) _ _ = DefinableGerm.ofFun _ hOne ↔ _
    exact DefinableGerm.ofFun_eq_iff
  have hCoordinate (j : Fin n) :
      (∑ i : Fin d, DefinableGerm.ofFun (l := l) (g (Fin.natAdd n i)) (hg _) *
        DefinableGerm.ofReal S l (v i j)) = DefinableGerm.ofFun (g (Fin.castAdd d j)) (hg _) ↔
      ∀ᶠ t in l, (∑ i : Fin d, g (Fin.natAdd n i) t * v i j) = g (Fin.castAdd d j) t := by
    let F (i : Fin d) (t : Rn m) := g (Fin.natAdd n i) t * v i j
    have hF (i : Fin d) : S.DefinableMap univ (F i) := OMinStructure.definableMap_mul
      (hg (Fin.natAdd n i)) (S.definable_const _ _ S.definable_univ)
    change (∑ i : Fin d, DefinableGerm.ofFun (l := l) (F i) (hF i)) =
      DefinableGerm.ofFun (g (Fin.castAdd d j)) (hg _) ↔ _
    rw [← ofFun_finset_sum Finset.univ F hF]
    exact DefinableGerm.ofFun_eq_iff
  change DefinableGerm.vectorOfFun (l := l) f hf ∈
    DefinableGerm.genericFiber S l (univ ×ˢ barycentricRelation strict v) ↔ _
  rw [DefinableGerm.vectorOfFun_mem_genericFiber_iff]
  simp only [mem_prod, mem_univ, true_and, barycentricRelation, mem_setOf_eq]
  change (∀ᶠ t in l, (∀ i : Fin d, admissibleWeight strict (g (Fin.natAdd n i) t)) ∧
    (∑ i : Fin d, g (Fin.natAdd n i) t) = 1 ∧
    ∀ j : Fin n, (∑ i : Fin d, g (Fin.natAdd n i) t * v i j) = g (Fin.castAdd d j) t) ↔ _
  simp only [DefinableGerm.vectorOfFun, realVector]
  change _ ↔ (∀ i : Fin d, admissibleWeight strict (DefinableGerm.ofFun (l := l) (g (Fin.natAdd n i)) (hg _))) ∧
    (∑ i : Fin d, DefinableGerm.ofFun (l := l) (g (Fin.natAdd n i)) (hg _)) = (1 : E) ∧
    ∀ j : Fin n, (∑ i : Fin d, DefinableGerm.ofFun (l := l) (g (Fin.natAdd n i)) (hg _) *
      DefinableGerm.ofReal S l (v i j)) = DefinableGerm.ofFun (g (Fin.castAdd d j)) (hg _)
  simp only [hBound, hSum, hCoordinate, eventually_and, eventually_all]

/-- Base-field extension of a barycentric simplex agrees with its realization
using germ-valued weights and the same vertices as constants. -/
theorem extend_barycentricSimplex (p : DefinableType S m) {d : ℕ}
    (strict : Bool) (v : Fin d → Rn n) :
    p.extend (barycentricSimplex strict v) = barycentricSimplex strict (fun i => p.realVector (v i)) := by
  have hFamily : (univ : Set (Rn m)) ×ˢ barycentricSimplex strict v =
      DefinableGerm.genericFiberPrefix ((univ : Set (Rn m)) ×ˢ barycentricRelation strict v) := by
    ext t
    simp only [mem_prod, mem_univ, true_and, DefinableGerm.genericFiberPrefix, mem_setOf_eq]
    exact mem_barycentricSimplex_iff
  ext x
  rw [extend, hFamily, DefinableGerm.mem_genericFiberPrefix_iff
    (definable_constantFamily S (definable_barycentricRelation S strict v)), mem_barycentricSimplex_iff]
  change (∃ w, Fin.append x w ∈ p.extend (barycentricRelation strict v)) ↔ _
  rw [p.extend_barycentricRelation]

private theorem weightedVector_eq_sum_smul {𝕜 : Type*} [Semiring 𝕜] {d : ℕ}
    (v : Fin d → Fin n → 𝕜) (w : Fin d → 𝕜) :
    weightedVector v w = ∑ i, w i • v i := by
  funext j
  simp only [weightedVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The realization with nonnegative barycentric weights is the convex hull. -/
theorem convexHull_range_eq_barycentricSimplex {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {d : ℕ} (v : Fin d → Fin n → 𝕜) :
    convexHull 𝕜 (range v) = barycentricSimplex false v := by
  classical
  ext x
  constructor
  · intro hx
    rw [convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨I, w, hPos, hSum, hComb⟩ := hx
    let w' := Set.indicator (I : Set (Fin d)) w
    have hPos' (i : Fin d) : 0 ≤ w' i := by
      by_cases hi : i ∈ I
      · simpa only [w', indicator_of_mem hi] using hPos i hi
      · simp only [w', indicator_of_notMem hi, le_refl]
    have hSum' : ∑ i, w' i = 1 := by
      simpa only [w', Finset.sum_indicator_subset w I.subset_univ] using hSum
    refine ⟨w', hPos', hSum', ?_⟩
    rw [weightedVector_eq_sum_smul, ← Finset.affineCombination_eq_linear_combination _ _ _ hSum']
    exact (Finset.affineCombination_indicator_subset w v I.subset_univ).symm.trans hComb
  · rintro ⟨w, hPos, hSum, hComb⟩
    rw [weightedVector_eq_sum_smul] at hComb
    exact mem_convexHull_of_exists_fintype w v hPos hSum (fun i => mem_range_self i) hComb

private theorem intrinsicInterior_real_convexHull_eq_barycentricSimplex {d : ℕ}
    (s : Finset (Rn n)) (hs : s.Nonempty) (hi : AffineIndependent ℝ ((↑) : s → Rn n))
    (v : Fin d → Rn n) (hv : AffineIndependent ℝ v) (hRange : range v = (s : Set (Rn n))) :
    intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn n))) = barycentricSimplex true v := by
  classical
  ext x
  constructor
  · intro hx
    have hHull := intrinsicInterior_subset hx
    rw [← hRange, convexHull_range_eq_barycentricSimplex] at hHull
    obtain ⟨w, hNonneg, hSum, hComb⟩ := hHull
    refine ⟨w, ?_, hSum, hComb⟩
    intro i
    change 0 < w i
    by_contra! hNot
    have hZero : w i = 0 := le_antisymm hNot (hNonneg i)
    let I := Finset.univ.erase i
    let t := I.image v
    have htSub : t ⊆ s := by
      intro a ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
      change v j ∈ (s : Set (Rn n))
      exact hRange ▸ mem_range_self j
    have htMissing : v i ∉ t := by
      intro hMem
      obtain ⟨j, hj, hjEq⟩ := Finset.mem_image.mp hMem
      exact Finset.ne_of_mem_erase hj (hv.injective hjEq)
    have hiS : v i ∈ (s : Set (Rn n)) := hRange ▸ mem_range_self i
    have htStrict : t ⊂ s := Finset.ssubset_iff_subset_ne.mpr
      ⟨htSub, fun he => htMissing (he.symm ▸ hiS)⟩
    have hSumI : ∑ j ∈ I, w j = 1 := by
      have he := Finset.sum_erase_add (s := Finset.univ) (f := w) (Finset.mem_univ i)
      simpa only [I, hZero, add_zero, hSum] using he
    have hCombI : ∑ j ∈ I, w j • v j = x := by
      rw [weightedVector_eq_sum_smul] at hComb
      have he := Finset.sum_erase_add (s := Finset.univ) (f := fun j => w j • v j) (Finset.mem_univ i)
      simpa only [I, hZero, zero_smul, add_zero, hComb] using he
    have hXt : x ∈ convexHull ℝ (t : Set (Rn n)) := by
      have h := I.centerMass_mem_convexHull (fun j _ => hNonneg j)
        (hSumI.symm ▸ zero_lt_one) (z := v) (s := (t : Set (Rn n)))
        (fun j hj => Finset.mem_image_of_mem v hj)
      simpa only [Finset.centerMass_eq_of_sum_1 _ _ hSumI, hCombI] using h
    exact disjoint_left.mp (disjoint_intrinsicInterior_simplex_proper_face hs hi htStrict) hx hXt
  · rintro ⟨w, hPos, hSum, hComb⟩
    have hX : x ∈ convexHull ℝ (s : Set (Rn n)) := by
      rw [← hRange, convexHull_range_eq_barycentricSimplex]
      exact ⟨w, fun i => le_of_lt (hPos i), hSum, hComb⟩
    by_contra hNot
    obtain ⟨t, ht, hXt⟩ := exists_proper_face_of_not_mem_intrinsicInterior hs hi hX hNot
    have hNotSub : ¬ s ⊆ t := fun h => (Finset.ssubset_iff_subset_ne.mp ht).2
      (Finset.Subset.antisymm ht.subset h)
    obtain ⟨a, ha, hat⟩ := Finset.not_subset.mp hNotSub
    have hARange : a ∈ range v := hRange.symm ▸ ha
    obtain ⟨i, rfl⟩ := hARange
    let T := v ⁻¹' (t : Set (Rn n))
    have hT : v '' T = (t : Set (Rn n)) := by
      rw [image_preimage_eq_of_subset]
      exact hRange.symm ▸ Finset.coe_subset.mpr ht.subset
    have hAff : Finset.univ.affineCombination ℝ v w ∈ affineSpan ℝ (v '' T) := by
      rw [hT, Finset.affineCombination_eq_linear_combination _ _ _ hSum,
        ← weightedVector_eq_sum_smul, hComb]
      exact convexHull_subset_affineSpan _ hXt
    have hZero := hv.eq_zero_of_affineCombination_mem_affineSpan hSum hAff (Finset.mem_univ i) hat
    exact (ne_of_gt (hPos i)) hZero

private noncomputable def finsetVertices (s : Finset (Rn n)) :
    Fin (Fintype.card ↥s) → Rn n :=
  fun i => ((Fintype.equivFin ↥s).symm i).val

private theorem range_finsetVertices (s : Finset (Rn n)) :
    range (finsetVertices s) = (s : Set (Rn n)) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ((Fintype.equivFin ↥s).symm i).property
  · intro hx
    refine ⟨Fintype.equivFin ↥s ⟨x, hx⟩, ?_⟩
    simp only [finsetVertices, Equiv.symm_apply_apply]

private theorem affineIndependent_faceVertices {K : SimplicialComplex ℝ (Rn n)}
    (s : SimplexFace K) : AffineIndependent ℝ (finsetVertices s.val) :=
  (K.indep s.property).comp_embedding (Fintype.equivFin ↥s.val).symm.toEmbedding

/-- A face realized over the germ field, with positive coefficients for its open part. -/
noncomputable def extendedFace (p : DefinableType S m) {K : SimplicialComplex ℝ (Rn n)}
    (strict : Bool) (s : SimplexFace K) : Set (Fin n → p.GermField) :=
  barycentricSimplex strict (fun i => p.realVector (finsetVertices s.val i))

theorem extend_faceHull (p : DefinableType S m) {K : SimplicialComplex ℝ (Rn n)}
    (s : SimplexFace K) : p.extend s.hull = p.extendedFace false s := by
  change p.extend (convexHull ℝ (s.val : Set (Rn n))) = _
  rw [← range_finsetVertices s.val, convexHull_range_eq_barycentricSimplex]
  exact p.extend_barycentricSimplex false (finsetVertices s.val)

theorem extend_faceInterior (p : DefinableType S m) {K : SimplicialComplex ℝ (Rn n)}
    (s : SimplexFace K) : p.extend s.interior = p.extendedFace true s := by
  change p.extend (intrinsicInterior ℝ (convexHull ℝ (s.val : Set (Rn n)))) = _
  rw [intrinsicInterior_real_convexHull_eq_barycentricSimplex s.val (K.nonempty_of_mem_faces s.property)
    (K.indep s.property) (finsetVertices s.val) (affineIndependent_faceVertices s)
    (range_finsetVertices s.val)]
  exact p.extend_barycentricSimplex true (finsetVertices s.val)

/-- The realization of the faces of a real simplicial complex over the germ field. -/
noncomputable def extendedPolyhedron (p : DefinableType S m) (K : SimplicialComplex ℝ (Rn n)) :
    Set (Fin n → p.GermField) := ⋃ s : SimplexFace K, p.extendedFace false s

/-- Coste, Lemma 5.11, for the realization of a finite simplicial complex. -/
theorem extend_polyhedron (p : DefinableType S m) (K : SimplicialComplex ℝ (Rn n))
    (hFinite : K.faces.Finite) : p.extend K.space = p.extendedPolyhedron K := by
  classical
  letI : Fintype (SimplexFace K) := hFinite.fintype
  have hSpace : K.space = ⋃ s : SimplexFace K, s.hull := by
    ext x
    rw [K.mem_space_iff, mem_iUnion]
    exact ⟨fun ⟨s, hs, hx⟩ => ⟨⟨s, hs⟩, hx⟩, fun ⟨s, hx⟩ => ⟨s.val, s.property, hx⟩⟩
  have hUnion := p.extend_biUnion (Finset.univ : Finset (SimplexFace K))
    (fun s => s.hull) (fun s _ => s.definable_hull S)
  simpa only [Finset.mem_univ, iUnion_true, extend_faceHull, extendedPolyhedron, ← hSpace]
    using hUnion

/-- Coste, Lemma 5.11, for a union of finitely many open simplices. -/
theorem extend_openFaces (p : DefinableType S m) {K : SimplicialComplex ℝ (Rn n)}
    (I : Finset (SimplexFace K)) :
    p.extend (⋃ s ∈ I, s.interior) = ⋃ s ∈ I, p.extendedFace true s := by
  rw [p.extend_biUnion I _ (fun s _ => s.definable_interior S)]
  simp only [extend_faceInterior]

/-- Real affine independence remains true after extension to the germ field. -/
theorem affineIndependent_realVector (p : DefinableType S m) {ι : Type*}
    {v : ι → Rn n} (hv : AffineIndependent ℝ v) :
    AffineIndependent p.GermField (fun i => p.realVector (v i)) := by
  rw [affineIndependent_iff]
  intro I w hSum hComb i hi
  choose f hf he using fun j => DefinableGerm.exists_rep (w j)
  have hZero : S.DefinableMap (univ : Set (Rn m)) (fun _ => (0 : ℝ)) :=
    S.definable_const _ 0 S.definable_univ
  have hRealSum : ∀ᶠ t in p.toFilter, (∑ j ∈ I, f j t) = 0 := by
    simp only [← he] at hSum
    rw [← ofFun_finset_sum I f hf] at hSum
    exact DefinableGerm.ofFun_eq_iff.mp (show _ = DefinableGerm.ofFun _ hZero from hSum)
  have hCoordinate (q : Fin n) :
      ∀ᶠ t in p.toFilter, (∑ j ∈ I, f j t * v j q) = 0 := by
    have hQ := congrFun hComb q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, realVector, ← he] at hQ
    let F (j : ι) (t : Rn m) : ℝ := f j t * v j q
    have hF (j : ι) : S.DefinableMap univ (F j) := OMinStructure.definableMap_mul
      (hf j) (S.definable_const _ _ S.definable_univ)
    change (∑ j ∈ I, DefinableGerm.ofFun (l := p.toFilter) (F j) (hF j)) =
      DefinableGerm.ofFun _ hZero at hQ
    rw [← ofFun_finset_sum I F hF] at hQ
    exact DefinableGerm.ofFun_eq_iff.mp hQ
  have hRealComb : ∀ᶠ t in p.toFilter, (∑ j ∈ I, f j t • v j) = 0 := by
    filter_upwards [eventually_all.mpr hCoordinate] with t ht
    funext q
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using ht q
  have hRealZero : ∀ᶠ t in p.toFilter, f i t = 0 := by
    filter_upwards [hRealSum, hRealComb] with t hSumT hCombT
    exact hv.eq_zero_of_sum_eq_zero hSumT hCombT i hi
  rw [← he i]
  change DefinableGerm.ofFun (f i) (hf i) = DefinableGerm.ofFun _ hZero
  exact DefinableGerm.ofFun_eq_iff.mpr hRealZero

/-- The coordinate embedding of the real space into the germ field. -/
def realVectorEmbedding (p : DefinableType S m) : Rn n ↪ (Fin n → p.GermField) :=
  ⟨p.realVector, p.realVector_injective⟩

/-- Extending a finite convex hull agrees with forming the convex hull of the
embedded vertices over the germ field. -/
theorem extend_convexHull_finset (p : DefinableType S m) (s : Finset (Rn n)) :
    p.extend (convexHull ℝ (s : Set (Rn n))) =
      convexHull p.GermField (↑(s.map p.realVectorEmbedding) : Set (Fin n → p.GermField)) := by
  have hRange : range (fun i => p.realVector (finsetVertices s i)) =
      (↑(s.map p.realVectorEmbedding) : Set (Fin n → p.GermField)) := by
    rw [show (fun i => p.realVector (finsetVertices s i)) = p.realVector ∘ finsetVertices s from rfl,
      range_comp, range_finsetVertices, Finset.coe_map]
    rfl
  rw [← range_finsetVertices s, convexHull_range_eq_barycentricSimplex, p.extend_barycentricSimplex,
    ← convexHull_range_eq_barycentricSimplex, hRange]

/-- The simplicial complex obtained by embedding the real vertices into the germ field. -/
noncomputable def extendedSimplicialComplex (p : DefinableType S m)
    (K : SimplicialComplex ℝ (Rn n)) : SimplicialComplex p.GermField (Fin n → p.GermField) := by
  classical
  let e : Rn n ↪ (Fin n → p.GermField) := p.realVectorEmbedding
  refine {
    faces := Finset.map e '' K.faces
    isRelLowerSet_faces := ?_
    indep := ?_
    inter_subset_convexHull := ?_ }
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨(K.nonempty_of_mem_faces hs).map, ?_⟩
    intro t ht hNe
    let u := s.filter fun x => e x ∈ t
    have he : u.map e = t := by
      ext z
      constructor
      · rintro hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
        exact (Finset.mem_filter.mp hx).2
      · intro hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (ht hz)
        exact Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hz⟩, rfl⟩
    exact ⟨u, K.down_closed hs (Finset.filter_subset _ _)
      (Finset.map_nonempty.mp (he.symm ▸ hNe)), he⟩
  · rintro _ ⟨s, hs, rfl⟩
    have hInd := (p.affineIndependent_realVector (K.indep hs)).range
    have hRange : range (fun i : ↥s => p.realVector i.val) =
        (↑(s.map e) : Set (Fin n → p.GermField)) := by
      rw [show (fun i : ↥s => p.realVector i.val) = p.realVector ∘ Subtype.val from rfl,
        range_comp, Subtype.range_val, Finset.coe_map]
      rfl
    change AffineIndependent p.GermField
      (Subtype.val : (↑(s.map e) : Set (Fin n → p.GermField)) → _)
    rwa [← hRange]
  · rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    change convexHull p.GermField (↑(s.map e) : Set (Fin n → p.GermField)) ∩
      convexHull p.GermField (↑(t.map e) : Set (Fin n → p.GermField)) ⊆
      convexHull p.GermField ((↑(s.map e) : Set (Fin n → p.GermField)) ∩
        (↑(t.map e) : Set (Fin n → p.GermField)))
    rw [← Finset.coe_inter, ← Finset.map_inter, ← p.extend_convexHull_finset,
      ← p.extend_convexHull_finset, ← p.extend_convexHull_finset, ← p.extend_inter]
    exact p.extend_mono (by simpa only [Finset.coe_inter] using K.inter_subset_convexHull hs ht)

@[simp] theorem extendedSimplicialComplex_faces (p : DefinableType S m)
    (K : SimplicialComplex ℝ (Rn n)) :
    (p.extendedSimplicialComplex K).faces = Finset.map p.realVectorEmbedding '' K.faces := rfl

theorem extendedSimplicialComplex_finite (p : DefinableType S m)
    {K : SimplicialComplex ℝ (Rn n)} (hFinite : K.faces.Finite) :
    (p.extendedSimplicialComplex K).faces.Finite :=
  hFinite.image _

theorem extendedSimplicialComplex_space (p : DefinableType S m)
    (K : SimplicialComplex ℝ (Rn n)) :
    (p.extendedSimplicialComplex K).space = p.extendedPolyhedron K := by
  ext x
  rw [SimplicialComplex.mem_space_iff, extendedSimplicialComplex_faces, extendedPolyhedron, mem_iUnion]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hx⟩
    let t : SimplexFace K := ⟨s, hs⟩
    exact ⟨t, p.extend_faceHull t ▸ (p.extend_convexHull_finset s).symm ▸ hx⟩
  · rintro ⟨s, hs⟩
    refine ⟨s.val.map p.realVectorEmbedding, ⟨s.val, s.property, rfl⟩, ?_⟩
    exact p.extend_convexHull_finset s.val ▸ (p.extend_faceHull s).symm ▸ hs

/-- The realization of the extended finite simplicial complex is the extension
of the original realization. -/
theorem extend_space_eq_extendedSimplicialComplex (p : DefinableType S m)
    (K : SimplicialComplex ℝ (Rn n)) (hFinite : K.faces.Finite) :
    p.extend K.space = (p.extendedSimplicialComplex K).space :=
  (p.extend_polyhedron K hFinite).trans (p.extendedSimplicialComplex_space K).symm

end LeanOMIN.DefinableType
