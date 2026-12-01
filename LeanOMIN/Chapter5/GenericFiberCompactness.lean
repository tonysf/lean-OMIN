import LeanOMIN.Chapter4.CompactRelation
import LeanOMIN.Chapter5.FamilyHomeomorphism
import LeanOMIN.Ominimal.LinearAlgebra

/-!
# Closed and bounded generic fibers

A generic fiber is closed and bounded in its coordinate order iff the real
fibers are compact on a large set. This transfers the compact-image and
continuous inverse properties used in triangulation to definable maps
between generic fibers.
-/

open Set Filter Function
open scoped LeanOMIN.DefinableGerm

namespace LeanOMIN

/-- The order bound given by a positive uniform bound on the absolute values
of the coordinates. This makes sense over a non-Archimedean ordered field. -/
def HasCoordinateBound {𝕜 : Type*} [AddGroup 𝕜] [LinearOrder 𝕜] {n : ℕ}
    (A : Set (Fin n → 𝕜)) : Prop :=
  ∃ r : 𝕜, 0 < r ∧ ∀ x ∈ A, ∀ i, |x i| < r

namespace DefinableGerm

variable {S : OMinStructure} {m n : ℕ} {l : Filter (Rn m)}
  {X : Set (Rn m × Rn n)}

private def variableRadiusBox (m n : ℕ) : Set ((Rn m × ℝ) × Rn n) :=
  {q | ‖q.2‖ < q.1.2}

private theorem definable_variableRadiusBox (S : OMinStructure) (m n : ℕ) :
    DefinableSetOf S.Definable (variableRadiusBox m n) := by
  have hy := S.definableMap_prod_snd (Rn m × ℝ) (Rn n)
  have hp := S.definableMap_prod_fst (Rn m × ℝ) (Rn n)
  have ht := S.definable_comp hp (S.definableMap_prod_snd (Rn m) ℝ) (mapsTo_univ _ _)
  simpa only [variableRadiusBox, mem_univ, true_and] using
    S.definable_lt_of_definableMaps (S.definableMap_norm hy) ht

private def radiusBox (r : Rn m → ℝ) : Set (Rn m × Rn n) :=
  {p | ‖p.2‖ < r p.1}

private theorem definable_radiusBox {r : Rn m → ℝ} (hr : S.DefinableMap univ r) :
    DefinableSetOf S.Definable (radiusBox (n := n) r) := by
  have hy := S.definableMap_prod_snd (Rn m) (Rn n)
  have ht := S.definableMap_prod_fst (Rn m) (Rn n)
  have hR := S.definable_comp ht hr (mapsTo_univ _ _)
  simpa only [radiusBox, mem_univ, true_and] using
    S.definable_lt_of_definableMaps (S.definableMap_norm hy) hR

private def boundsFiber (X : Set (Rn m × Rn n)) : Set (Rn m × ℝ) :=
  {p | 0 < p.2 ∧ ¬ ∃ x, (p.1, x) ∈ X ∧ ((p.1, p.2), x) ∉ variableRadiusBox m n}

private theorem definable_boundsFiber (hX : DefinableSetOf S.Definable X) :
    DefinableSetOf S.Definable (boundsFiber X) := by
  let P := Rn m × ℝ
  have hy := S.definableMap_prod_snd P (Rn n)
  have hp := S.definableMap_prod_fst P (Rn n)
  have ht := S.definable_comp hp (S.definableMap_prod_fst (Rn m) ℝ) (mapsTo_univ _ _)
  have hIn : DefinableSetOf S.Definable {q : P × Rn n | (q.1.1, q.2) ∈ X} := by
    simpa only [mem_univ, true_and] using S.definable_preimageOn (S.definableMap_prodMk ht hy) hX
  have hPos : DefinableSetOf S.Definable {q : P | 0 < q.2} := by
    simpa only [mem_univ, true_and] using S.definable_preimageOn
      (S.definableMap_prod_snd (Rn m) ℝ) (S.definableIoi 0)
  have hBad : DefinableSetOf S.Definable {p : P | ∃ x, (p.1, x) ∈ X ∧ (p, x) ∉ variableRadiusBox m n} :=
    S.definable_existsLast (S.definable_inter hIn (S.definable_compl (definable_variableRadiusBox S m n)))
  exact S.definable_inter hPos (S.definable_compl hBad)

variable [DecidesDefinable S l]

private theorem mem_genericFiber_radiusBox_iff [DefinableRealField S]
    {r : Rn m → ℝ} (hr : S.DefinableMap univ r) (hPos : 0 < ofFun (l := l) r hr)
    (x : Fin n → DefinableGerm S l) :
    x ∈ genericFiber S l (radiusBox r) ↔ ∀ i, |x i| < ofFun r hr := by
  obtain ⟨f, hf, rfl⟩ := exists_vectorRep x
  have hZero : S.DefinableMap (univ : Set (Rn m)) (fun _ => (0 : Rn n)) :=
    S.definable_const _ 0 S.definable_univ
  have he : vectorOfFun (l := l) (fun _ => (0 : Rn n)) hZero = 0 := rfl
  have hBox := vectorOfFun_box_iff_eventually hZero hf hr hPos
  rw [vectorOfFun_mem_genericFiber_iff]
  simpa only [he, Pi.zero_apply, sub_zero, dist_zero_right, radiusBox, mem_setOf_eq] using hBox.symm

/-- Order boundedness of the generic fiber is equivalent to boundedness of
almost all real fibers in the filter. The witnessing radii may depend on the parameter. -/
theorem genericFiber_bounded_iff_eventually [DefinableRealField S]
    (hX : DefinableSetOf S.Definable X) : HasCoordinateBound (genericFiber S l X) ↔
      ∀ᶠ t in l, Bornology.IsBounded {u | (t, u) ∈ X} := by
  constructor
  · rintro ⟨ρ, hPos, hBound⟩
    obtain ⟨r, hr, rfl⟩ := exists_rep ρ
    have hSub : genericFiber S l X ⊆ genericFiber S l (radiusBox r) := fun x hx =>
      (mem_genericFiber_radiusBox_iff hr hPos x).mpr (hBound x hx)
    have hNear := (genericFiber_subset_iff_eventually hX (definable_radiusBox hr)).mp hSub
    refine hNear.mono fun t ht => (Metric.isBounded_ball (x := (0 : Rn n)) (r := r t)).subset ?_
    intro u hu
    exact (Metric.mem_ball).mpr (by simpa only [dist_zero_right] using ht u hu)
  · intro h
    have hRadius : ∀ᶠ t in l, ∃ r : ℝ, (t, r) ∈ boundsFiber X := by
      refine h.mono fun t ht => ?_
      obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : Rn n)).mp ht
      refine ⟨max r 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
      rintro ⟨u, hu, hBad⟩
      apply hBad
      have hd : dist u (0 : Rn n) < r := Metric.mem_ball.mp (hr hu)
      exact (by simpa only [dist_zero_right] using hd.trans_le (le_max_left r 1) : ‖u‖ < max r 1)
    obtain ⟨r, hr, hR⟩ := S.exists_definable_witness_eventually (definable_boundsFiber hX) hRadius
    have hPos : 0 < ofFun (l := l) r hr := (ofFun_pos_iff hr).mpr (hR.mono fun _ ht => ht.1)
    have hSub : genericFiber S l X ⊆ genericFiber S l (radiusBox r) := by
      apply (genericFiber_subset_iff_eventually hX (definable_radiusBox hr)).mpr
      refine hR.mono fun t ht u hu => ?_
      by_contra hn
      exact ht.2 ⟨u, hu, hn⟩
    exact ⟨ofFun r hr, hPos, fun x hx => (mem_genericFiber_radiusBox_iff hr hPos x).mp (hSub hx)⟩

/-- Closedness of a generic fiber reflects to closedness of the real fibers. -/
theorem genericFiber_isClosed_iff_eventually [DefinableRealField S]
    (hX : DefinableSetOf S.Definable X) : IsClosed (genericFiber S l X) ↔
      ∀ᶠ t in l, IsClosed {u | (t, u) ∈ X} := by
  rw [← closure_eq_iff_isClosed, ← genericFiber_fiberClosureFamily hX,
    genericFiber_eq_iff_eventually (definable_fiberClosureFamily hX) hX]
  apply eventually_congr
  exact Eventually.of_forall fun t => by
    rw [← closure_eq_iff_isClosed, Set.ext_iff]
    rfl

/-- Generic closed boundedness transfers to and from ordinary compactness of the real fibers. -/
theorem genericFiber_closed_bounded_iff_eventually_isCompact [DefinableRealField S]
    (hX : DefinableSetOf S.Definable X) :
    (IsClosed (genericFiber S l X) ∧ HasCoordinateBound (genericFiber S l X)) ↔
      ∀ᶠ t in l, IsCompact {u | (t, u) ∈ X} := by
  rw [genericFiber_isClosed_iff_eventually hX, genericFiber_bounded_iff_eventually hX, ← eventually_and]
  exact eventually_congr (Eventually.of_forall fun _ => ⟨fun h =>
    Metric.isCompact_of_isClosed_isBounded h.1 h.2, fun h => ⟨h.isClosed, h.isBounded⟩⟩)

end DefinableGerm

namespace DefinableFamilyMap

open DefinableGerm

variable {S : OMinStructure} [DefinableRealField S] {m n k : ℕ} {l : Filter (Rn m)}
  [DecidesDefinable S l] {X : Set (Rn m × Rn n)} {Y : Set (Rn m × Rn k)}

/-- A continuous definable map sends a closed bounded generic fiber to a closed bounded image. -/
theorem genericFiber_imageFamily_isClosed_bounded (f : DefinableFamilyMap S X Y)
    (hClosed : IsClosed (genericFiber S l X)) (hBound : HasCoordinateBound (genericFiber S l X))
    (hCont : Continuous (f.genericMap l)) :
    IsClosed (genericFiber S l (f.imageFamily X)) ∧ HasCoordinateBound (genericFiber S l (f.imageFamily X)) := by
  apply (genericFiber_closed_bounded_iff_eventually_isCompact
    (f.definable_imageFamily f.definable_domain Subset.rfl)).mpr
  have hK := (genericFiber_closed_bounded_iff_eventually_isCompact f.definable_domain).mp ⟨hClosed, hBound⟩
  have hC := (f.genericMap_continuous_iff_eventually).mp hCont
  filter_upwards [hK, hC] with t ht htC
  have hEq : {v | (t, v) ∈ f.imageFamily X} = (fun u => f.toFun (t, u)) '' {u | (t, u) ∈ X} := rfl
  rw [hEq]
  exact ht.image_of_continuousOn htC

/-- The definable inverse of a continuous bijection from a closed bounded
generic fiber is continuous. -/
theorem genericMap_continuous_inverse_of_isClosed_bounded (f : DefinableFamilyMap S X Y)
    (g : DefinableFamilyMap S Y X) (hClosed : IsClosed (genericFiber S l X))
    (hBound : HasCoordinateBound (genericFiber S l X)) (hCont : Continuous (f.genericMap l))
    (hLeft : LeftInverse (g.genericMap l) (f.genericMap l))
    (hRight : RightInverse (g.genericMap l) (f.genericMap l)) : Continuous (g.genericMap l) := by
  let idX := identityMap f.definable_domain
  let idY := identityMap g.definable_domain
  have hl : (g.comp f).genericMap l = idX.genericMap l := by
    rw [genericMap_comp, genericMap_identityMap]
    exact funext hLeft
  have hr : (f.comp g).genericMap l = idY.genericMap l := by
    rw [genericMap_comp, genericMap_identityMap]
    exact funext hRight
  have hK := (genericFiber_closed_bounded_iff_eventually_isCompact f.definable_domain).mp ⟨hClosed, hBound⟩
  have hFc := (f.genericMap_continuous_iff_eventually).mp hCont
  have hLi := (genericMap_eq_iff_eventually_eq (g.comp f) idX).mp hl
  have hRi := (genericMap_eq_iff_eventually_eq (f.comp g) idY).mp hr
  apply (g.genericMap_continuous_iff_eventually).mpr
  filter_upwards [hK, hFc, hLi, hRi] with t ht htF htL htR
  let A := {u | (t, u) ∈ X}
  let B := {v | (t, v) ∈ Y}
  let F (u : Rn n) := f.toFun (t, u)
  let G (v : Rn k) := g.toFun (t, v)
  have hInv : InvOn G F A B := ⟨fun u hu => htL u hu, fun v hv => htR v hv⟩
  have hFMap : MapsTo F A B := fun u hu => f.mapsInto (t, u) hu
  have hGMap : MapsTo G B A := fun v hv => g.mapsInto (t, v) hv
  have hBij := hInv.bijOn hFMap hGMap
  have hI := continuousOn_invFunOn_of_compact_bijOn ht htF hBij
  change ContinuousOn G B
  apply hI.congr
  intro v hv
  have hHit := hBij.surjOn.rightInvOn_invFunOn hv
  have hPre := hBij.surjOn.mapsTo_invFunOn hv
  exact (congrArg G hHit.symm).trans (hInv.1 hPre)

end DefinableFamilyMap

end LeanOMIN
