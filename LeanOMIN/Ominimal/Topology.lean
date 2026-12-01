import LeanOMIN.Chapter2.CoordinateEval
import LeanOMIN.Ominimal.RealField

open Set

namespace LeanOMIN

/-- The encoded relation `(x,r,y)` with `dist y x < r`. -/
def variableBallRelation (m : ℕ) : Set (Rn (m + 1 + m)) :=
  encodeSet ((Rn m × ℝ) × Rn m)
    {p : (Rn m × ℝ) × Rn m | dist p.2 p.1.1 < p.1.2}

@[simp] theorem fin_append_mem_variableBallRelation {m : ℕ}
    {x y : Rn m} {r : Rn 1} :
    Fin.append (Fin.append x r) y ∈ variableBallRelation m ↔ dist y x < rn1ToScalar r := by
  let p := splitAtEquiv (m + 1) m (Fin.append (Fin.append x r) y)
  let q := splitAtEquiv m 1 p.1
  change dist p.2 q.1 < rn1ToScalar q.2 ↔ _
  simp [p, q]

private theorem definable_coordinate_pos (S : OMinStructure) {n : ℕ} (i : Fin n) :
    S.Definable {x : Rn n | 0 < x i} := by
  have hzero : S.DefinableMap (Set.univ : Set (Rn n)) (fun _ => (0 : ℝ)) :=
    S.definable_const _ 0 S.definable_univ
  have h := S.definable_lt_of_definableMaps hzero (S.definableCoordinateEval i)
  change S.Definable {x : Rn n | x ∈ (Set.univ : Set (Rn n)) ∧ 0 < x i} at h
  simpa only [Set.mem_univ, true_and] using h

namespace OMinStructure

/-- Metric balls with both their centers and their radii varying in a definable family. -/
theorem definableVariableBallRelation (S : OMinStructure) [DefinableRealField S] (m : ℕ) :
    S.Definable (variableBallRelation m) := by
  let x (i : Fin m) : Fin (m + 1 + m) := Fin.castAdd m (Fin.castAdd 1 i)
  let y (i : Fin m) : Fin (m + 1 + m) := Fin.natAdd (m + 1) i
  let r : Fin (m + 1 + m) := Fin.castAdd m (Fin.last m)
  have hpos : S.Definable {z : Rn (m + 1 + m) | 0 < z r} := definable_coordinate_pos S r
  have hcoord (i : Fin m) : S.Definable {z : Rn (m + 1 + m) | |z (y i) - z (x i)| < z r} := by
    have hsub : S.DefinableMap (Set.univ : Set (Rn (m + 1 + m))) (fun z => z (y i) - z (x i)) :=
      definableMap_sub (S.definableCoordinateEval (y i)) (S.definableCoordinateEval (x i))
    have habs : S.DefinableMap (Set.univ : Set (Rn (m + 1 + m))) (fun z => |z (y i) - z (x i)|) :=
      S.definable_comp hsub S.definableAbs (fun _ _ => Set.mem_univ _)
    have h := S.definable_lt_of_definableMaps habs (S.definableCoordinateEval r)
    change S.Definable {z : Rn (m + 1 + m) | z ∈ (Set.univ : Set (Rn (m + 1 + m))) ∧
      |z (y i) - z (x i)| < z r} at h
    simpa only [Set.mem_univ, true_and] using h
  have h := S.definable_inter hpos (S.definable_setOf_forall hcoord)
  convert h using 1
  ext z
  change dist (fun i => z (y i)) (fun i => z (x i)) < z r ↔
    0 < z r ∧ ∀ i : Fin m, |z (y i) - z (x i)| < z r
  constructor
  · intro hd
    have hr := dist_nonneg.trans_lt hd
    exact ⟨hr, fun i => by simpa only [Real.dist_eq] using (dist_pi_lt_iff hr).mp hd i⟩
  · rintro ⟨hr, hdist⟩
    apply (dist_pi_lt_iff hr).mpr
    intro i
    simpa only [Real.dist_eq] using hdist i

/-- Closure of a definable subset of `Rn m` is definable. -/
theorem definableClosure (S : OMinStructure) [DefinableRealField S] {m : ℕ}
    {A : Set (Rn m)} (hA : S.Definable A) : S.Definable (closure A) := by
  let hits := rawProdSet (m + 1) m Set.univ A ∩ variableBallRelation m
  let nonemptyBalls := prefixProjection (m + 1) m hits
  let emptyPositiveBalls := {z : Rn (m + 1) | 0 < z (Fin.last m)} ∩ nonemptyBallsᶜ
  have hhit : S.Definable hits :=
    S.definable_inter (S.definable_prod S.definable_univ hA) (S.definableVariableBallRelation m)
  have hempty : S.Definable emptyPositiveBalls :=
    S.definable_inter (definable_coordinate_pos S _) (S.definable_compl (S.definable_projection hhit))
  convert S.definable_compl (S.definable_projection (m := m) (n := 1) hempty) using 1
  ext x
  have hnear (r : Rn 1) : Fin.append x r ∈ nonemptyBalls ↔
      ∃ y ∈ A, dist y x < rn1ToScalar r := by
    simp only [nonemptyBalls, hits, mem_prefixProjection, mem_inter_iff, mem_rawProdSet,
      splitAtEquiv_fin_append, Set.mem_univ, true_and, fin_append_mem_variableBallRelation]
  have hempty' (r : Rn 1) : Fin.append x r ∈ emptyPositiveBalls ↔
      0 < rn1ToScalar r ∧ ¬ ∃ y ∈ A, dist y x < rn1ToScalar r := by
    change 0 < Fin.append x r (Fin.natAdd m (0 : Fin 1)) ∧
      Fin.append x r ∉ nonemptyBalls ↔ _
    rw [Fin.append_right, hnear]
    rfl
  rw [Metric.mem_closure_iff, mem_compl_iff, mem_prefixProjection]
  constructor
  · rintro hx ⟨r, hr⟩
    obtain ⟨hrpos, hrnone⟩ := (hempty' r).mp hr
    obtain ⟨y, hy, hd⟩ := hx (rn1ToScalar r) hrpos
    exact hrnone ⟨y, hy, by simpa only [dist_comm] using hd⟩
  · intro hx r hr
    by_contra hn
    apply hx
    refine ⟨scalarToRn1 r, (hempty' _).mpr ?_⟩
    simp only [rn1ToScalar_scalarToRn1]
    exact ⟨hr, fun ⟨y, hy, hd⟩ => hn ⟨y, hy, by simpa only [dist_comm] using hd⟩⟩

theorem definableInterior (S : OMinStructure) [DefinableRealField S] {m : ℕ}
    {A : Set (Rn m)} (hA : S.Definable A) : S.Definable (interior A) := by
  rw [interior_eq_compl_closure_compl]
  exact S.definable_compl (S.definableClosure (S.definable_compl hA))

theorem definableFrontier (S : OMinStructure) [DefinableRealField S] {m : ℕ}
    {A : Set (Rn m)} (hA : S.Definable A) : S.Definable (frontier A) := by
  rw [frontier_eq_closure_inter_closure]
  exact S.definable_inter (S.definableClosure hA) (S.definableClosure (S.definable_compl hA))

end OMinStructure

end LeanOMIN
