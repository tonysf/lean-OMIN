import LeanOMIN.Chapter2.PiecewiseContinuityStep
import LeanOMIN.Chapter2.SplitStacks

open Set

namespace LeanOMIN

/-- Every gap between strictly ordered cuts has a point, including the two unbounded gaps. -/
theorem cutGap_nonempty {k : ℕ} {cut : Fin k → ℝ} (hcut : StrictMono cut)
    (i : Fin (k + 1)) : (cutGap cut i).Nonempty := by
  by_cases hL : 0 < i.val <;> by_cases hR : i.val < k
  · let l : Fin k := ⟨i.val - 1, by omega⟩
    let r : Fin k := ⟨i.val, hR⟩
    have hlr : l < r := show i.val - 1 < i.val by omega
    obtain ⟨t, hlt, htr⟩ := exists_between (hcut hlr)
    exact ⟨t, fun j hj => (hcut.monotone (show j ≤ l from show j.val ≤ i.val - 1 by omega)).trans_lt hlt,
      fun j hj => htr.trans_le (hcut.monotone hj)⟩
  · let l : Fin k := ⟨i.val - 1, by have := i.isLt; omega⟩
    refine ⟨cut l + 1, fun j hj => ?_, fun j hj => ?_⟩
    · have h := hcut.monotone (show j ≤ l from show j.val ≤ i.val - 1 by omega)
      linarith
    · have := j.isLt
      omega
  · let r : Fin k := ⟨i.val, hR⟩
    refine ⟨cut r - 1, fun j hj => ?_, fun j hj => ?_⟩
    · omega
    · have h := hcut.monotone (show r ≤ j from hj)
      linarith
  · refine ⟨0, fun j hj => ?_, fun j hj => ?_⟩
    · omega
    · have := j.isLt
      omega

/-- Each cell of a stack projects onto its whole base cell. -/
theorem SplitStack.prefixProjection_eq_base {S : OMinStructure} {m k : ℕ}
    {C : CellOf S.Definable m} {f : Fin k → Rn m → ℝ} (D : SplitStack C f)
    (hmono : ∀ x ∈ C.carrier, StrictMono (fun j => f j x))
    {c : SplitCellOf S.Definable m 1} (hc : c ∈ D.cells) :
    prefixProjection m 1 c.core.carrier = C.carrier := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    exact D.base_mem hc (by simpa using hy : Fin.append x (scalarToRn1 (rn1ToScalar y)) ∈ c.core.carrier)
  · intro hx
    rcases D.mem_cells_iff.mp hc with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨scalarToRn1 (f i x), (D.mem_graph i x (f i x)).mpr ⟨hx, rfl⟩⟩
    · obtain ⟨t, ht⟩ := cutGap_nonempty (hmono x hx) i
      exact ⟨scalarToRn1 t, (D.mem_gap i x t).mpr ⟨hx, ht⟩⟩

/-- A decomposition has shared prefixes if all cells project onto cells of one common
decomposition at the preceding coordinate level, recursively. -/
inductive CdcdOf.HasSharedPrefixes {Def : ∀ {m : ℕ}, Set (Rn m) → Prop} :
    {m : ℕ} → CdcdOf Def m → Prop where
  | zero (D : CdcdOf Def 0) : D.HasSharedPrefixes
  | succ {m : ℕ} {B : CdcdOf Def m} {D : CdcdOf Def (m + 1)}
      (hBase : B.HasSharedPrefixes)
      (hProj : ∀ c ∈ D.cells, ∃ b ∈ B.cells, prefixProjection m 1 c.carrier = b.carrier) :
      D.HasSharedPrefixes

/-- If each cell projects onto a base cell, every base cell occurs as a projection. -/
theorem CdcdOf.exists_prefixProjection_eq {Def : ∀ {m : ℕ}, Set (Rn m) → Prop}
    {m : ℕ} {B : CdcdOf Def m} {D : CdcdOf Def (m + 1)}
    (hProj : ∀ c ∈ D.cells, ∃ b ∈ B.cells, prefixProjection m 1 c.carrier = b.carrier)
    {b : CellOf Def m} (hb : b ∈ B.cells) :
    ∃ c ∈ D.cells, prefixProjection m 1 c.carrier = b.carrier := by
  obtain ⟨x, hx⟩ := b.isConnected.1
  obtain ⟨c, hc, hxc⟩ := D.cover (Fin.append x (scalarToRn1 0))
  obtain ⟨b', hb', heq⟩ := hProj c hc
  have hx' : x ∈ b'.carrier := heq ▸ ⟨scalarToRn1 0, hxc⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hb'
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (disjoint_left.mp (B.disjoint.rel_get_of_lt hij) hx hx').elim
  · exact ⟨c, hc, heq⟩
  · exact (disjoint_left.mp (B.disjoint.rel_get_of_lt hji) hx' hx).elim

/-- Projecting away an empty suffix leaves the set unchanged. -/
@[simp] theorem prefixProjection_zero {m : ℕ} (A : Set (Rn m)) :
    prefixProjection m 0 A = A := by
  ext x
  simp only [mem_prefixProjection]
  constructor
  · rintro ⟨y, hy⟩
    have he : y = Fin.elim0 := funext fun i => i.elim0
    simpa [he] using hy
  · intro hx
    exact ⟨Fin.elim0, by simpa using hx⟩

/-- A trailing block projection splits into the last-coordinate projection
followed by the projection along the rest of the block. -/
theorem prefixProjection_step {m n : ℕ} (A : Set (Rn (m + (n + 1)))) :
    prefixProjection m n (prefixProjection (m + n) 1 A) = prefixProjection m (n + 1) A := by
  symm
  ext x
  simp only [mem_prefixProjection]
  have hAssoc (y : Rn n) (t : Rn 1) :
      Fin.append (Fin.append x y) t = Fin.append x (Fin.append y t) := by
    simpa using Fin.append_assoc x y t
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨⟨u, t⟩, rfl⟩ := (splitAtEquiv n 1).symm.surjective y
    rw [splitAtEquiv_symm_apply, ← hAssoc] at hy
    exact ⟨u, t, hy⟩
  · rintro ⟨u, t, ht⟩
    exact ⟨Fin.append u t, hAssoc u t ▸ ht⟩

/-- The projections along any trailing block are exactly the cells of a common
decomposition that also has shared prefixes. -/
theorem CdcdOf.HasSharedPrefixes.exists_prefixDecomposition
    {Def : ∀ {m : ℕ}, Set (Rn m) → Prop} {m n : ℕ}
    {D : CdcdOf Def (m + n)} (h : D.HasSharedPrefixes) :
    ∃ B : CdcdOf Def m, B.HasSharedPrefixes ∧
      (∀ c ∈ D.cells, ∃ b ∈ B.cells, prefixProjection m n c.carrier = b.carrier) ∧
      (∀ b ∈ B.cells, ∃ c ∈ D.cells, prefixProjection m n c.carrier = b.carrier) := by
  induction n with
  | zero =>
    exact ⟨D, h, fun c hc => ⟨c, hc, prefixProjection_zero _⟩,
      fun b hb => ⟨b, hb, prefixProjection_zero _⟩⟩
  | succ n ih =>
    cases h with
    | succ hBase hProj =>
      obtain ⟨B, hB, hForward, hBackward⟩ := ih hBase
      refine ⟨B, hB, ?_, ?_⟩
      · intro c hc
        obtain ⟨b, hb, hcb⟩ := hProj c hc
        obtain ⟨a, ha, hba⟩ := hForward b hb
        change prefixProjection (m + n) 1 c.carrier = b.carrier at hcb
        exact ⟨a, ha, by rw [← prefixProjection_step, hcb, hba]⟩
      · intro a ha
        obtain ⟨b, hb, hba⟩ := hBackward a ha
        obtain ⟨c, hc, hcb⟩ := CdcdOf.exists_prefixProjection_eq hProj hb
        change prefixProjection (m + n) 1 c.carrier = b.carrier at hcb
        exact ⟨c, hc, by rw [← prefixProjection_step, hcb, hba]⟩

/-- Every finite list of definable sets has an adapted decomposition with
recursive cylindrical cells and a common decomposition at every prefix level. -/
def OMinStructure.HasSharedPrefixCellDecomposition (S : OMinStructure) (m : ℕ) : Prop :=
  ∀ sets : List (Set (Rn m)), (∀ A ∈ sets, S.Definable A) →
    ∃ D : CdcdOf S.Definable m, D.AdaptedTo sets ∧
      (∀ c ∈ D.cells, IsCylindricalCell S c) ∧ D.HasSharedPrefixes

/-- Forget the requirement on the common prefix decompositions. -/
theorem OMinStructure.HasSharedPrefixCellDecomposition.toRecursive {S : OMinStructure} {m : ℕ}
    (hCD : S.HasSharedPrefixCellDecomposition m) : S.HasRecursiveCellDecomposition m := by
  intro sets hsets
  obtain ⟨D, hAdapt, hCells, _⟩ := hCD sets hsets
  exact ⟨D, hAdapt, hCells⟩

/-- The zero-dimensional decomposition has no proper prefix levels. -/
theorem OMinStructure.hasSharedPrefixCellDecomposition_zero (S : OMinStructure) :
    S.HasSharedPrefixCellDecomposition 0 := by
  intro sets hsets
  obtain ⟨D, hAdapt, hCells⟩ := S.hasRecursiveCellDecomposition_zero sets hsets
  exact ⟨D, hAdapt, hCells, .zero D⟩

end LeanOMIN
