import LeanOMIN.Chapter3.DefinableInvariance
import LeanOMIN.Chapter3.Dimension
import Mathlib.Data.Nat.Lattice

open Set

namespace LeanOMIN.OMinStructure

/-- Coste's dimension is the supremum of the dimensions of definable injections.
The empty supremum is `⊥`, representing negative infinity. -/
noncomputable def dim (S : OMinStructure) {n : ℕ} (A : Set (Rn n)) : WithBot ℕ :=
  sSup ((fun d : ℕ => (d : WithBot ℕ)) '' {d | S.InjectsRn d A})

variable {S : OMinStructure} {m n d : ℕ} {A B : Set (Rn n)}

@[simp]
theorem dim_empty (S : OMinStructure) (n : ℕ) : S.dim (∅ : Set (Rn n)) = ⊥ := by
  have hEmpty : {d | S.InjectsRn d (∅ : Set (Rn n))} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    exact (injectsRn_zero_iff.mp (hd.of_le (Nat.zero_le d))).ne_empty rfl
  rw [dim, hEmpty, image_empty, WithBot.sSup_empty]

/-- Coste's Corollary 3.16 bounds injections by their target's ambient dimension. -/
theorem InjectsRn.le_ambient [DefinableRealField S] (h : S.InjectsRn d A) : d ≤ n := by
  obtain ⟨φ, hφ, hInj, _⟩ := h
  exact S.le_of_definable_injOn_univ hφ hInj

variable [DefinableRealField S]

private theorem bounded_injectionDimensions
    (A : Set (Rn n)) : BddAbove {d | S.InjectsRn d A} :=
  ⟨n, fun _ hd => (show S.InjectsRn _ A from hd).le_ambient⟩

private theorem bounded_dimensionSpectrum
    (A : Set (Rn n)) :
    BddAbove ((fun d : ℕ => (d : WithBot ℕ)) '' {d | S.InjectsRn d A}) := by
  refine ⟨(n : WithBot ℕ), ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  exact WithBot.coe_le_coe.mpr (show S.InjectsRn _ A from hd).le_ambient

/-- A nonempty set attains its supremum once its injection dimensions are bounded. -/
theorem exists_dim_eq (hne : A.Nonempty) :
    ∃ k : ℕ, S.dim A = k ∧ S.InjectsRn k A := by
  let D := {d | S.InjectsRn d A}
  have hDne : D.Nonempty := ⟨0, injectsRn_zero_iff.mpr hne⟩
  have hBdd : BddAbove D := bounded_injectionDimensions A
  have hInj : S.InjectsRn (sSup D) A := Nat.sSup_mem hDne hBdd
  have hGreatest : IsGreatest ((fun d : ℕ => (d : WithBot ℕ)) '' D) (↑(sSup D)) := by
    refine ⟨⟨sSup D, hInj, rfl⟩, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact WithBot.coe_le_coe.mpr (le_csSup hBdd hk)
  exact ⟨sSup D, hGreatest.csSup_eq, hInj⟩

theorem dim_eq_bot_iff : S.dim A = ⊥ ↔ A = ∅ := by
  constructor
  · intro h
    by_contra hA
    obtain ⟨k, hk, _⟩ := exists_dim_eq (S := S) (nonempty_iff_ne_empty.mpr hA)
    rw [hk] at h
    exact WithBot.coe_ne_bot h
  · rintro rfl
    exact dim_empty S n

/-- A natural number is at most the dimension exactly when it is attained
by a definable injection. -/
theorem coe_le_dim_iff :
    (d : WithBot ℕ) ≤ S.dim A ↔ S.InjectsRn d A := by
  constructor
  · intro h
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp at h
    · obtain ⟨k, hk, hInj⟩ := exists_dim_eq (S := S) hA
      rw [hk] at h
      exact hInj.of_le (WithBot.coe_le_coe.mp h)
  · intro h
    exact le_csSup (bounded_dimensionSpectrum (S := S) A) ⟨d, h, rfl⟩

theorem dim_le_iff {a : WithBot ℕ} :
    S.dim A ≤ a ↔ ∀ d : ℕ, S.InjectsRn d A → (d : WithBot ℕ) ≤ a := by
  constructor
  · intro h d hd
    exact (coe_le_dim_iff.mpr hd).trans h
  · intro h
    rcases A.eq_empty_or_nonempty with rfl | hA
    · rw [dim_empty]
      exact bot_le
    · obtain ⟨k, hk, hInj⟩ := exists_dim_eq (S := S) hA
      rw [hk]
      exact h k hInj

theorem dim_le_ambient : S.dim A ≤ (n : WithBot ℕ) :=
  dim_le_iff.mpr fun _ hd => WithBot.coe_le_coe.mpr hd.le_ambient

theorem dim_mono (hAB : A ⊆ B) : S.dim A ≤ S.dim B :=
  dim_le_iff.mpr fun _ hd => coe_le_dim_iff.mpr (hd.mono hAB)

theorem dim_univ (S : OMinStructure) [DefinableRealField S] (n : ℕ) :
    S.dim (univ : Set (Rn n)) = (n : WithBot ℕ) :=
  le_antisymm dim_le_ambient (coe_le_dim_iff.mpr (S.injectsRn_univ n))

theorem dim_image_le
    {f : Rn n → Rn m} (hf : S.DefinableMap A f) : S.dim (f '' A) ≤ S.dim A :=
  dim_le_iff.mpr fun _ hd => coe_le_dim_iff.mpr (hd.of_image hf)

theorem dim_image_eq
    {f : Rn n → Rn m} (hf : S.DefinableMap A f) (hinj : InjOn f A) :
    S.dim (f '' A) = S.dim A := by
  apply le_antisymm (dim_image_le hf)
  exact dim_le_iff.mpr fun _ hd => coe_le_dim_iff.mpr (hd.image hf hinj)

theorem dim_union
    (hA : S.Definable A) (hB : S.Definable B) : S.dim (A ∪ B) = max (S.dim A) (S.dim B) := by
  refine le_antisymm (dim_le_iff.mpr ?_) (max_le
    (dim_mono subset_union_left) (dim_mono subset_union_right))
  intro d hd
  rcases hd.union hA hB with hd | hd
  · exact (coe_le_dim_iff.mpr hd).trans (le_max_left _ _)
  · exact (coe_le_dim_iff.mpr hd).trans (le_max_right _ _)

/-- Bounding the dimension of a finite union amounts to bounding each member. -/
theorem dim_sUnion_list_le_iff {sets : List (Set (Rn n))} {a : WithBot ℕ}
    (hSets : ∀ B ∈ sets, S.Definable B) :
    S.dim (⋃₀ {B | B ∈ sets}) ≤ a ↔ ∀ B ∈ sets, S.dim B ≤ a := by
  constructor
  · intro h B hB
    exact (dim_mono (subset_sUnion_of_mem hB)).trans h
  · intro h
    apply dim_le_iff.mpr
    intro d hd
    obtain ⟨B, hB, hdB⟩ := (injectsRn_sUnion_list_iff hSets).mp hd
    exact (coe_le_dim_iff.mpr hdB).trans (h B hB)

/-- The dimension of a finite definable union is its largest member dimension. -/
theorem dim_sUnion_list {sets : List (Set (Rn n))} (hSets : ∀ B ∈ sets, S.Definable B) :
    S.dim (⋃₀ {B | B ∈ sets}) = (sets.map (S.dim (n := n))).foldr max ⊥ := by
  have hFold (L : List (Set (Rn n))) (a : WithBot ℕ) :
      (L.map (S.dim (n := n))).foldr max ⊥ ≤ a ↔ ∀ B ∈ L, S.dim B ≤ a := by
    induction L with
    | nil => simp
    | cons C L ih => simp only [List.map_cons, List.foldr_cons, max_le_iff, ih, List.forall_mem_cons]
  exact le_antisymm ((dim_sUnion_list_le_iff hSets).mpr ((hFold _ _).mp le_rfl))
    ((hFold _ _).mpr ((dim_sUnion_list_le_iff hSets).mp le_rfl))

theorem dim_eq_zero_iff
    (hA : S.Definable A) : S.dim A = (0 : WithBot ℕ) ↔ A.Nonempty ∧ A.Finite := by
  constructor
  · intro hd
    refine ⟨injectsRn_zero_iff.mp (coe_le_dim_iff.mp hd.ge), ?_⟩
    by_contra hInf
    have hBad := coe_le_dim_iff.mpr ((injectsRn_one_iff_infinite hA).mpr hInf)
    rw [hd] at hBad
    exact (by decide : ¬ (1 : ℕ) ≤ 0) (WithBot.coe_le_coe.mp hBad)
  · rintro ⟨hne, hfin⟩
    obtain ⟨k, hk, hInj⟩ := exists_dim_eq (S := S) hne
    have hZero : k = 0 := by
      by_contra hNe
      exact (injectsRn_one_iff_infinite hA).mp (hInj.of_le (Nat.pos_of_ne_zero hNe)) hfin
    simpa [hZero] using hk

end LeanOMIN.OMinStructure

namespace LeanOMIN

/-- The supremum definition agrees with the recursive dimension of a cell. -/
theorem IsCylindricalCell.dim_eq {S : OMinStructure} [DefinableRealField S]
    {n : ℕ} {c : CellOf S.Definable n}
    (hc : IsCylindricalCell S c) : S.dim c.carrier = (c.shape.dim : WithBot ℕ) := by
  obtain ⟨φ, hφ, hBij⟩ := hc.exists_definableBijection
  rw [← hBij.image_eq, OMinStructure.dim_image_eq hφ hBij.injOn]
  exact OMinStructure.dim_univ S _

namespace OMinStructure

variable {S : OMinStructure} [DefinableRealField S] {n d : ℕ} {A : Set (Rn n)}

/-- In any adapted decomposition, a dimension is attained exactly when a cell
contained in the set has at least that dimension. -/
theorem coe_le_dim_iff_exists_cell (D : CdcdOf S.Definable n) (hAdapt : D.AdaptedTo [A])
    (hCells : ∀ c ∈ D.cells, IsCylindricalCell S c) :
    (d : WithBot ℕ) ≤ S.dim A ↔ ∃ c ∈ D.cells, c.carrier ⊆ A ∧ d ≤ c.shape.dim := by
  classical
  let contained := D.cells.filter (fun c => decide (c.carrier ⊆ A))
  let sets := contained.map CellOf.carrier
  have hCellsIn {c : CellOf S.Definable n} (hc : c ∈ contained) :
      c ∈ D.cells ∧ c.carrier ⊆ A := by
    have h := List.mem_filter.mp hc
    exact ⟨h.1, of_decide_eq_true h.2⟩
  have hSets (B : Set (Rn n)) (hB : B ∈ sets) : S.Definable B := by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hB
    exact c.definable
  have hUnion : ⋃₀ {B | B ∈ sets} = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨B, hB, hBx⟩ := mem_sUnion.mp hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hB
      exact (hCellsIn hc).2 hBx
    · intro hx
      obtain ⟨c, hc, hxc⟩ := D.cover x
      have hSub : c.carrier ⊆ A := (hAdapt A (by simp) c hc).resolve_right
        (fun hdis => disjoint_left.mp hdis hxc hx)
      exact mem_sUnion.mpr ⟨c.carrier, List.mem_map.mpr
        ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true hSub⟩, rfl⟩, hxc⟩
  constructor
  · intro h
    have hInj := coe_le_dim_iff.mp h
    rw [← hUnion] at hInj
    obtain ⟨B, hB, hInj⟩ := (injectsRn_sUnion_list_iff hSets).mp hInj
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hB
    obtain ⟨hcD, hcA⟩ := hCellsIn hc
    have hDim := coe_le_dim_iff.mpr hInj
    rw [(hCells c hcD).dim_eq] at hDim
    exact ⟨c, hcD, hcA, WithBot.coe_le_coe.mp hDim⟩
  · rintro ⟨c, hc, hcA, hd⟩
    exact coe_le_dim_iff.mpr (((hCells c hc).injectsRn.of_le hd).mono hcA)

/-- The largest cell dimension in an adapted decomposition is the dimension
of a nonempty definable set. -/
theorem exists_dim_eq_cell (D : CdcdOf S.Definable n) (hAdapt : D.AdaptedTo [A])
    (hCells : ∀ c ∈ D.cells, IsCylindricalCell S c) (hA : A.Nonempty) :
    ∃ c ∈ D.cells, c.carrier ⊆ A ∧ S.dim A = (c.shape.dim : WithBot ℕ) := by
  obtain ⟨k, hk, hInj⟩ := exists_dim_eq (S := S) hA
  obtain ⟨c, hc, hSub, hDim⟩ :=
    (coe_le_dim_iff_exists_cell D hAdapt hCells).mp (coe_le_dim_iff.mpr hInj)
  refine ⟨c, hc, hSub, le_antisymm ?_ ?_⟩
  · rw [hk]
    exact WithBot.coe_le_coe.mpr hDim
  · rw [← (hCells c hc).dim_eq]
    exact dim_mono hSub

theorem dim_eq_ambient_iff (hA : S.Definable A) :
    S.dim A = (n : WithBot ℕ) ↔ (interior A).Nonempty := by
  constructor
  · intro hd
    obtain ⟨D, hAdapt, hCells⟩ := (S.chapter2 n).2.2.1 [A] (by simpa using hA)
    obtain ⟨c, hc, hSub, hDim⟩ := (coe_le_dim_iff_exists_cell D hAdapt hCells).mp hd.ge
    have hCyl := hCells c hc
    have hOpen := hCyl.isOpen_iff_dimension_eq.mpr (hCyl.injectsRn.le_ambient.antisymm hDim)
    exact c.isConnected.1.mono (interior_maximal hSub hOpen)
  · intro h
    exact le_antisymm dim_le_ambient (coe_le_dim_iff.mpr (injectsRn_of_interior_nonempty h))

theorem dim_lt_ambient_iff (hA : S.Definable A) :
    S.dim A < (n : WithBot ℕ) ↔ interior A = ∅ := by
  rw [lt_iff_le_and_ne, and_iff_right dim_le_ambient, ne_eq, dim_eq_ambient_iff hA,
    not_nonempty_iff_eq_empty]

end OMinStructure

end LeanOMIN
