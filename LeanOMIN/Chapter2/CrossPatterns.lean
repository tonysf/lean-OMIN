import LeanOMIN.Chapter2.Monotonicity

open Set

namespace LeanOMIN

/-! ### Definability of Coste's crossing patterns -/

/-- A coordinate permutation which moves source coordinates `0` and `1` to the distinct
target coordinates `i` and `j`. -/
def pairCoordPerm {k : ℕ} (i j : Fin (2 + k)) : Equiv.Perm (Fin (2 + k)) :=
  let e := Equiv.swap 0 i
  e.trans (Equiv.swap (e 1) j)

@[simp] theorem pairCoordPerm_apply_zero {k : ℕ} {i j : Fin (2 + k)} (hij : i ≠ j) :
    pairCoordPerm i j 0 = i := by
  have hi : i ≠ Equiv.swap (0 : Fin (2 + k)) i 1 := by
    have hbound : 1 < 2 + k := by
      rw [Nat.add_comm]
      exact Nat.one_lt_succ_succ k
    have honeval : ((1 : Fin (2 + k))).val = 1 := Nat.mod_eq_of_lt hbound
    have h10 : (1 : Fin (2 + k)) ≠ 0 := by
      intro h
      have hval := congrArg Fin.val h
      rw [honeval] at hval
      exact Nat.one_ne_zero hval
    by_cases hi1 : i = 1
    · subst i
      simpa using h10
    · have hswap : Equiv.swap (0 : Fin (2 + k)) i 1 = 1 :=
        Equiv.swap_apply_of_ne_of_ne h10 (Ne.symm hi1)
      simpa [hswap] using hi1
  simp only [pairCoordPerm, Equiv.trans_apply, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne hi hij

@[simp] theorem pairCoordPerm_apply_one {k : ℕ} (i j : Fin (2 + k)) :
    pairCoordPerm i j 1 = j := by
  simp [pairCoordPerm]

/-- Lift a binary raw-coordinate relation to two selected coordinates of a larger ambient
space. -/
def liftPairSet {k : ℕ} (i j : Fin (2 + k)) (A : Set (Rn 2)) : Set (Rn (2 + k)) :=
  reindexSet (pairCoordPerm i j)
    (rawProdSet 2 k A (Set.univ : Set (Rn k)))

@[simp] theorem mem_liftPairSet_iff {k : ℕ} {i j : Fin (2 + k)} (hij : i ≠ j)
    {A : Set (Rn 2)} {z : Rn (2 + k)} :
    z ∈ liftPairSet i j A ↔
      Fin.append (scalarToRn1 (z i)) (scalarToRn1 (z j)) ∈ A := by
  rw [liftPairSet, mem_reindexSet, mem_rawProdSet]
  simp only [Set.mem_univ, and_true]
  have hcoords :
      (splitAtEquiv 2 k ((reindexRn (pairCoordPerm i j)).symm z)).1 =
        Fin.append (scalarToRn1 (z i)) (scalarToRn1 (z j)) := by
    funext r
    fin_cases r
    · have hcast : Fin.castAdd k (0 : Fin 2) = (0 : Fin (2 + k)) := Fin.ext rfl
      simp [splitAtEquiv, hcast, pairCoordPerm_apply_zero hij]
      rfl
    · have hbound : 1 < 2 + k := by
        rw [Nat.add_comm]
        exact Nat.one_lt_succ_succ k
      have honeval : ((1 : Fin (2 + k))).val = 1 := Nat.mod_eq_of_lt hbound
      have hcast : Fin.castAdd k (1 : Fin 2) = (1 : Fin (2 + k)) :=
        Fin.ext honeval.symm
      simp [splitAtEquiv, hcast, pairCoordPerm_apply_one]
      rfl
  rw [hcoords]

/-- Selected-coordinate lifting preserves raw definability. -/
theorem definable_liftPairSet {S : OMinStructure} {k : ℕ} {i j : Fin (2 + k)}
    {A : Set (Rn 2)} (hA : S.Definable A) :
    S.Definable (liftPairSet i j A) :=
  S.definableReindex (pairCoordPerm i j) (S.definable_prod hA S.definable_univ)

/-- The raw strict-order relation on two real coordinates. -/
def rawLtSet : Set (Rn 2) :=
  encodeSet (ℝ × ℝ) {p : ℝ × ℝ | p.1 < p.2}

@[simp] theorem fin_append_mem_rawLtSet {u v : Rn 1} :
    Fin.append u v ∈ rawLtSet ↔ rn1ToScalar u < rn1ToScalar v := by
  change Fin.append u v ∈
    encodeSet (ℝ × ℝ) {p : ℝ × ℝ | p.1 < p.2} ↔
      rn1ToScalar u < rn1ToScalar v
  exact fin_append_mem_ltPairSet

/-- Pairs of endpoints which both belong to the ambient interval. -/
def ambientEndpointPairSet (a b : ℝ) : Set (Rn 2) :=
  rawProdSet 1 1
    (encodeSet ℝ (Set.Ioo a b))
    (encodeSet ℝ (Set.Ioo a b))

@[simp] theorem fin_append_mem_ambientEndpointPairSet {a b : ℝ} {p q : Rn 1} :
    Fin.append p q ∈ ambientEndpointPairSet a b ↔
      rn1ToScalar p ∈ Set.Ioo a b ∧ rn1ToScalar q ∈ Set.Ioo a b := by
  rw [ambientEndpointPairSet, mem_rawProdSet, splitAtEquiv_fin_append,
    mem_encodeSet_real, mem_encodeSet_real]

/-- Raw endpoint triples `(x,p,q)` with `p,q ∈ (a,b)` and `p < x < q`. -/
def crossEndpointCoreSet (a b : ℝ) : Set (Rn 3) :=
  liftPairSet (k := 1) 1 2 (ambientEndpointPairSet a b) ∩
    liftPairSet (k := 1) 1 0 rawLtSet ∩
    liftPairSet (k := 1) 0 2 rawLtSet

@[simp] theorem fin_append_triple_mem_crossEndpointCoreSet
    {a b : ℝ} {x p q : Rn 1} :
    Fin.append (Fin.append x p) q ∈ crossEndpointCoreSet a b ↔
      rn1ToScalar p ∈ Set.Ioo a b ∧
      rn1ToScalar q ∈ Set.Ioo a b ∧
      rn1ToScalar p < rn1ToScalar x ∧
      rn1ToScalar x < rn1ToScalar q := by
  rw [crossEndpointCoreSet, mem_inter_iff, mem_inter_iff]
  rw [mem_liftPairSet_iff (k := 1) (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)]
  rw [mem_liftPairSet_iff (k := 1) (i := (1 : Fin 3)) (j := (0 : Fin 3)) (by decide)]
  rw [mem_liftPairSet_iff (k := 1) (i := (0 : Fin 3)) (j := (2 : Fin 3)) (by decide)]
  change
    (((rn1ToScalar p ∈ Set.Ioo a b ∧ rn1ToScalar q ∈ Set.Ioo a b) ∧
        rn1ToScalar p < rn1ToScalar x) ∧ rn1ToScalar x < rn1ToScalar q) ↔ _
  simp only [and_assoc]

/-- The endpoint core is definable. -/
theorem definable_crossEndpointCoreSet {S : OMinStructure} (a b : ℝ) :
    S.Definable (crossEndpointCoreSet a b) := by
  have hIoo : S.Definable (encodeSet ℝ (Set.Ioo a b)) := by
    simpa [DefinableSetOf] using S.definableIoo a b
  have hEndpoints : S.Definable (ambientEndpointPairSet a b) :=
    S.definable_prod hIoo hIoo
  have hLt : S.Definable rawLtSet := by
    simpa [rawLtSet, DefinableSetOf] using S.definableLt
  exact S.definable_inter
    (S.definable_inter
      (definable_liftPairSet (k := 1) (i := (1 : Fin 3)) (j := (2 : Fin 3)) hEndpoints)
      (definable_liftPairSet (k := 1) (i := (1 : Fin 3)) (j := (0 : Fin 3)) hLt))
    (definable_liftPairSet (k := 1) (i := (0 : Fin 3)) (j := (2 : Fin 3)) hLt)

/-- Raw quintuples `(x,p,q,t,u)` in which `t,u` are a left-right pair inside `(p,q)`
belonging to the binary relation `P`. -/
def crossViolationQuintupleSet (P : Set (Rn 2)) : Set (Rn 5) :=
  liftPairSet (k := 3) 1 3 rawLtSet ∩
    liftPairSet (k := 3) 3 0 rawLtSet ∩
    liftPairSet (k := 3) 0 4 rawLtSet ∩
    liftPairSet (k := 3) 4 2 rawLtSet ∩
    liftPairSet (k := 3) 3 4 P

@[simp] theorem fin_append_quintuple_mem_crossViolationQuintupleSet
    {P : Set (Rn 2)} {x p q t u : Rn 1} :
    Fin.append (Fin.append (Fin.append x p) q) (Fin.append t u) ∈
        crossViolationQuintupleSet P ↔
      rn1ToScalar p < rn1ToScalar t ∧
      rn1ToScalar t < rn1ToScalar x ∧
      rn1ToScalar x < rn1ToScalar u ∧
      rn1ToScalar u < rn1ToScalar q ∧
      Fin.append t u ∈ P := by
  rw [crossViolationQuintupleSet, mem_inter_iff, mem_inter_iff, mem_inter_iff,
    mem_inter_iff]
  rw [mem_liftPairSet_iff (k := 3) (i := (1 : Fin 5)) (j := (3 : Fin 5)) (by decide)]
  rw [mem_liftPairSet_iff (k := 3) (i := (3 : Fin 5)) (j := (0 : Fin 5)) (by decide)]
  rw [mem_liftPairSet_iff (k := 3) (i := (0 : Fin 5)) (j := (4 : Fin 5)) (by decide)]
  rw [mem_liftPairSet_iff (k := 3) (i := (4 : Fin 5)) (j := (2 : Fin 5)) (by decide)]
  rw [mem_liftPairSet_iff (k := 3) (i := (3 : Fin 5)) (j := (4 : Fin 5)) (by decide)]
  change
    (((((rn1ToScalar p < rn1ToScalar t ∧ rn1ToScalar t < rn1ToScalar x) ∧
          rn1ToScalar x < rn1ToScalar u) ∧ rn1ToScalar u < rn1ToScalar q) ∧
        Fin.append (scalarToRn1 (rn1ToScalar t))
          (scalarToRn1 (rn1ToScalar u)) ∈ P)) ↔ _
  simp only [scalarToRn1_rn1ToScalar, and_assoc]

/-- The raw endpoint triples admitting a violating left-right pair. -/
def crossViolationEndpointSet (P : Set (Rn 2)) : Set (Rn 3) :=
  prefixProjection 3 2 (crossViolationQuintupleSet P)

@[simp] theorem fin_append_triple_mem_crossViolationEndpointSet
    {P : Set (Rn 2)} {x p q : Rn 1} :
    Fin.append (Fin.append x p) q ∈ crossViolationEndpointSet P ↔
      ∃ t u : ℝ,
        rn1ToScalar p < t ∧
        t < rn1ToScalar x ∧
        rn1ToScalar x < u ∧
        u < rn1ToScalar q ∧
        Fin.append (scalarToRn1 t) (scalarToRn1 u) ∈ P := by
  constructor
  · rintro ⟨w, hw⟩
    let t : Rn 1 := ((splitAtEquiv 1 1) w).1
    let u : Rn 1 := ((splitAtEquiv 1 1) w).2
    have hwEq : w = Fin.append t u := by
      calc
        w = (splitAtEquiv 1 1).symm
              (((splitAtEquiv 1 1) w).1, ((splitAtEquiv 1 1) w).2) :=
          (Equiv.symm_apply_apply (splitAtEquiv 1 1) w).symm
        _ = Fin.append t u :=
          splitAtEquiv_symm_apply
            ((splitAtEquiv 1 1 w).1) ((splitAtEquiv 1 1 w).2)
    have hw' :
        Fin.append (Fin.append (Fin.append x p) q) (Fin.append t u) ∈
          crossViolationQuintupleSet P := by
      simpa [crossViolationEndpointSet, hwEq] using hw
    rcases (fin_append_quintuple_mem_crossViolationQuintupleSet
      (P := P) (x := x) (p := p) (q := q) (t := t) (u := u)).mp hw' with
      ⟨hpt, htx, hxu, huq, htu⟩
    exact ⟨rn1ToScalar t, rn1ToScalar u, hpt, htx, hxu, huq,
      by simpa using htu⟩
  · rintro ⟨t, u, hpt, htx, hxu, huq, htu⟩
    refine ⟨Fin.append (scalarToRn1 t) (scalarToRn1 u), ?_⟩
    exact (fin_append_quintuple_mem_crossViolationQuintupleSet
      (P := P) (x := x) (p := p) (q := q)
      (t := scalarToRn1 t) (u := scalarToRn1 u)).2
      ⟨by simpa using hpt, by simpa using htx, by simpa using hxu, by simpa using huq, htu⟩

/-- Violating endpoint triples are definable whenever the underlying binary relation is. -/
theorem definable_crossViolationQuintupleSet {S : OMinStructure} {P : Set (Rn 2)}
    (hP : S.Definable P) :
    S.Definable (crossViolationQuintupleSet P) := by
  have hLt : S.Definable rawLtSet := by
    simpa [rawLtSet, DefinableSetOf] using S.definableLt
  exact S.definable_inter
    (S.definable_inter
      (S.definable_inter
        (S.definable_inter
          (definable_liftPairSet (k := 3) (i := (1 : Fin 5)) (j := (3 : Fin 5)) hLt)
          (definable_liftPairSet (k := 3) (i := (3 : Fin 5)) (j := (0 : Fin 5)) hLt))
        (definable_liftPairSet (k := 3) (i := (0 : Fin 5)) (j := (4 : Fin 5)) hLt))
      (definable_liftPairSet (k := 3) (i := (4 : Fin 5)) (j := (2 : Fin 5)) hLt))
    (definable_liftPairSet (k := 3) (i := (3 : Fin 5)) (j := (4 : Fin 5)) hP)

theorem definable_crossViolationEndpointSet {S : OMinStructure} {P : Set (Rn 2)}
    (hP : S.Definable P) :
    S.Definable (crossViolationEndpointSet P) :=
  S.definable_projection (definable_crossViolationQuintupleSet (S := S) hP)

/-- Endpoint neighborhoods witnessing `Ψ+,−`: no non-falling pair crosses the center. -/
def crossPMEndpointSet (f : ℝ → ℝ) (a b : ℝ) : Set (Rn 3) :=
  crossEndpointCoreSet a b ∩
    (crossViolationEndpointSet (nonFallPairSet f a b))ᶜ

/-- Endpoint neighborhoods witnessing `Ψ−,+`: no non-rising pair crosses the center. -/
def crossMPEndpointSet (f : ℝ → ℝ) (a b : ℝ) : Set (Rn 3) :=
  crossEndpointCoreSet a b ∩
    (crossViolationEndpointSet (nonRisePairSet f a b))ᶜ

@[simp] theorem fin_append_triple_mem_crossPMEndpointSet
    {f : ℝ → ℝ} {a b : ℝ} {x p q : Rn 1} :
    Fin.append (Fin.append x p) q ∈ crossPMEndpointSet f a b ↔
      rn1ToScalar p ∈ Set.Ioo a b ∧
      rn1ToScalar q ∈ Set.Ioo a b ∧
      rn1ToScalar p < rn1ToScalar x ∧
      rn1ToScalar x < rn1ToScalar q ∧
      ∀ t u : ℝ,
        rn1ToScalar p < t → t < rn1ToScalar x →
        rn1ToScalar x < u → u < rn1ToScalar q → f u < f t := by
  constructor
  · rintro ⟨hcore, hbad⟩
    rcases (fin_append_triple_mem_crossEndpointCoreSet
      (a := a) (b := b) (x := x) (p := p) (q := q)).mp hcore with
      ⟨hp, hq, hpx, hxq⟩
    refine ⟨hp, hq, hpx, hxq, ?_⟩
    intro t u hpt htx hxu huq
    by_contra hnot
    apply hbad
    refine (fin_append_triple_mem_crossViolationEndpointSet
      (P := nonFallPairSet f a b) (x := x) (p := p) (q := q)).2
      ⟨t, u, hpt, htx, hxu, huq, ?_⟩
    exact (fin_append_mem_nonFallPairSet
      (f := f) (a := a) (b := b) (x := scalarToRn1 t) (y := scalarToRn1 u)).2
      ⟨⟨hp.1.trans hpt, (htx.trans hxq).trans hq.2⟩,
        ⟨hp.1.trans (hpt.trans (htx.trans hxu)), huq.trans hq.2⟩,
        htx.trans hxu, hnot⟩
  · rintro ⟨hp, hq, hpx, hxq, hcross⟩
    refine ⟨(fin_append_triple_mem_crossEndpointCoreSet
      (a := a) (b := b) (x := x) (p := p) (q := q)).2 ⟨hp, hq, hpx, hxq⟩, ?_⟩
    intro hbad
    rcases (fin_append_triple_mem_crossViolationEndpointSet
      (P := nonFallPairSet f a b) (x := x) (p := p) (q := q)).mp hbad with
      ⟨t, u, hpt, htx, hxu, huq, htu⟩
    have hnonfall := (fin_append_mem_nonFallPairSet
      (f := f) (a := a) (b := b) (x := scalarToRn1 t) (y := scalarToRn1 u)).mp htu
    exact hnonfall.2.2.2 (hcross t u hpt htx hxu huq)

@[simp] theorem fin_append_triple_mem_crossMPEndpointSet
    {f : ℝ → ℝ} {a b : ℝ} {x p q : Rn 1} :
    Fin.append (Fin.append x p) q ∈ crossMPEndpointSet f a b ↔
      rn1ToScalar p ∈ Set.Ioo a b ∧
      rn1ToScalar q ∈ Set.Ioo a b ∧
      rn1ToScalar p < rn1ToScalar x ∧
      rn1ToScalar x < rn1ToScalar q ∧
      ∀ t u : ℝ,
        rn1ToScalar p < t → t < rn1ToScalar x →
        rn1ToScalar x < u → u < rn1ToScalar q → f t < f u := by
  constructor
  · rintro ⟨hcore, hbad⟩
    rcases (fin_append_triple_mem_crossEndpointCoreSet
      (a := a) (b := b) (x := x) (p := p) (q := q)).mp hcore with
      ⟨hp, hq, hpx, hxq⟩
    refine ⟨hp, hq, hpx, hxq, ?_⟩
    intro t u hpt htx hxu huq
    by_contra hnot
    apply hbad
    refine (fin_append_triple_mem_crossViolationEndpointSet
      (P := nonRisePairSet f a b) (x := x) (p := p) (q := q)).2
      ⟨t, u, hpt, htx, hxu, huq, ?_⟩
    exact (fin_append_mem_nonRisePairSet
      (f := f) (a := a) (b := b) (x := scalarToRn1 t) (y := scalarToRn1 u)).2
      ⟨⟨hp.1.trans hpt, (htx.trans hxq).trans hq.2⟩,
        ⟨hp.1.trans (hpt.trans (htx.trans hxu)), huq.trans hq.2⟩,
        htx.trans hxu, hnot⟩
  · rintro ⟨hp, hq, hpx, hxq, hcross⟩
    refine ⟨(fin_append_triple_mem_crossEndpointCoreSet
      (a := a) (b := b) (x := x) (p := p) (q := q)).2 ⟨hp, hq, hpx, hxq⟩, ?_⟩
    intro hbad
    rcases (fin_append_triple_mem_crossViolationEndpointSet
      (P := nonRisePairSet f a b) (x := x) (p := p) (q := q)).mp hbad with
      ⟨t, u, hpt, htx, hxu, huq, htu⟩
    have hnonrise := (fin_append_mem_nonRisePairSet
      (f := f) (a := a) (b := b) (x := scalarToRn1 t) (y := scalarToRn1 u)).mp htu
    exact hnonrise.2.2.2 (hcross t u hpt htx hxu huq)

theorem definable_crossPMEndpointSet {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    S.Definable (crossPMEndpointSet f a b) :=
  S.definable_inter (definable_crossEndpointCoreSet (S := S) a b)
    (S.definable_compl <| definable_crossViolationEndpointSet (S := S) <|
      definable_nonFallPairSet (S := S) (f := f) (a := a) (b := b) hf)

theorem definable_crossMPEndpointSet {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    S.Definable (crossMPEndpointSet f a b) :=
  S.definable_inter (definable_crossEndpointCoreSet (S := S) a b)
    (S.definable_compl <| definable_crossViolationEndpointSet (S := S) <|
      definable_nonRisePairSet (S := S) (f := f) (a := a) (b := b) hf)

/-- Raw centers admitting endpoint witnesses for `Ψ+,−`. -/
def crossPatternPMPointSet (f : ℝ → ℝ) (a b : ℝ) : Set (Rn 1) :=
  prefixProjection 1 2 (crossPMEndpointSet f a b)

/-- Raw centers admitting endpoint witnesses for `Ψ−,+`. -/
def crossPatternMPPointSet (f : ℝ → ℝ) (a b : ℝ) : Set (Rn 1) :=
  prefixProjection 1 2 (crossMPEndpointSet f a b)

theorem definable_crossPatternPMPointSet {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    S.Definable (crossPatternPMPointSet f a b) :=
  S.definable_projection (definable_crossPMEndpointSet (S := S) hf)

theorem definable_crossPatternMPPointSet {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    S.Definable (crossPatternMPPointSet f a b) :=
  S.definable_projection (definable_crossMPEndpointSet (S := S) hf)

/-- A symmetric `Ψ+,−` neighborhood is equivalent to an asymmetric pair of endpoints. -/
theorem crossPattern_pm_iff_exists_endpoints {f : ℝ → ℝ} {a b x : ℝ} :
    crossPattern_pm f a b x ↔
      ∃ p q : ℝ,
        p ∈ Set.Ioo a b ∧ q ∈ Set.Ioo a b ∧ p < x ∧ x < q ∧
        ∀ t u : ℝ, p < t → t < x → x < u → u < q → f u < f t := by
  constructor
  · rintro ⟨ε, hε, hsub, hcross⟩
    refine ⟨x - ε / 2, x + ε / 2, ?_, ?_, by linarith, by linarith, ?_⟩
    · apply hsub
      constructor <;> linarith
    · apply hsub
      constructor <;> linarith
    · intro t u hpt htx hxu huq
      exact hcross t u (by linarith) htx hxu (by linarith)
  · rintro ⟨p, q, hp, hq, hpx, hxq, hcross⟩
    let ε : ℝ := min (x - p) (q - x)
    have hε : 0 < ε := by
      dsimp [ε]
      exact lt_min (sub_pos.mpr hpx) (sub_pos.mpr hxq)
    have hεleft : ε ≤ x - p := min_le_left _ _
    have hεright : ε ≤ q - x := min_le_right _ _
    refine ⟨ε, hε, ?_, ?_⟩
    · intro y hy
      have hpy : p < y := by linarith [hy.1, hεleft]
      have hyq : y < q := by linarith [hy.2, hεright]
      exact ⟨hp.1.trans hpy, hyq.trans hq.2⟩
    · intro t u ht htx hxu hu
      exact hcross t u (by linarith) htx hxu (by linarith)

/-- A symmetric `Ψ−,+` neighborhood is equivalent to an asymmetric pair of endpoints. -/
theorem crossPattern_mp_iff_exists_endpoints {f : ℝ → ℝ} {a b x : ℝ} :
    crossPattern_mp f a b x ↔
      ∃ p q : ℝ,
        p ∈ Set.Ioo a b ∧ q ∈ Set.Ioo a b ∧ p < x ∧ x < q ∧
        ∀ t u : ℝ, p < t → t < x → x < u → u < q → f t < f u := by
  constructor
  · rintro ⟨ε, hε, hsub, hcross⟩
    refine ⟨x - ε / 2, x + ε / 2, ?_, ?_, by linarith, by linarith, ?_⟩
    · apply hsub
      constructor <;> linarith
    · apply hsub
      constructor <;> linarith
    · intro t u hpt htx hxu huq
      exact hcross t u (by linarith) htx hxu (by linarith)
  · rintro ⟨p, q, hp, hq, hpx, hxq, hcross⟩
    let ε : ℝ := min (x - p) (q - x)
    have hε : 0 < ε := by
      dsimp [ε]
      exact lt_min (sub_pos.mpr hpx) (sub_pos.mpr hxq)
    have hεleft : ε ≤ x - p := min_le_left _ _
    have hεright : ε ≤ q - x := min_le_right _ _
    refine ⟨ε, hε, ?_, ?_⟩
    · intro y hy
      have hpy : p < y := by linarith [hy.1, hεleft]
      have hyq : y < q := by linarith [hy.2, hεright]
      exact ⟨hp.1.trans hpy, hyq.trans hq.2⟩
    · intro t u ht htx hxu hu
      exact hcross t u (by linarith) htx hxu (by linarith)

@[simp] theorem scalarToRn1_mem_crossPatternPMPointSet
    {f : ℝ → ℝ} {a b x : ℝ} :
    scalarToRn1 x ∈ crossPatternPMPointSet f a b ↔ crossPattern_pm f a b x := by
  constructor
  · rintro ⟨w, hw⟩
    let p : Rn 1 := ((splitAtEquiv 1 1) w).1
    let q : Rn 1 := ((splitAtEquiv 1 1) w).2
    have hwEq : w = Fin.append p q := by
      calc
        w = (splitAtEquiv 1 1).symm
              (((splitAtEquiv 1 1) w).1, ((splitAtEquiv 1 1) w).2) :=
          (Equiv.symm_apply_apply (splitAtEquiv 1 1) w).symm
        _ = Fin.append p q :=
          splitAtEquiv_symm_apply
            ((splitAtEquiv 1 1 w).1) ((splitAtEquiv 1 1 w).2)
    have hw' :
        Fin.append (Fin.append (scalarToRn1 x) p) q ∈ crossPMEndpointSet f a b := by
      simpa [crossPatternPMPointSet, hwEq, fin_append_assoc_rn1] using hw
    rcases (fin_append_triple_mem_crossPMEndpointSet
      (f := f) (a := a) (b := b) (x := scalarToRn1 x) (p := p) (q := q)).mp hw' with
      ⟨hp, hq, hpx, hxq, hcross⟩
    exact crossPattern_pm_iff_exists_endpoints.mpr
      ⟨rn1ToScalar p, rn1ToScalar q, hp, hq, hpx, hxq, hcross⟩
  · intro hpat
    rcases crossPattern_pm_iff_exists_endpoints.mp hpat with
      ⟨p, q, hp, hq, hpx, hxq, hcross⟩
    refine ⟨Fin.append (scalarToRn1 p) (scalarToRn1 q), ?_⟩
    have hw := (fin_append_triple_mem_crossPMEndpointSet
      (f := f) (a := a) (b := b) (x := scalarToRn1 x)
      (p := scalarToRn1 p) (q := scalarToRn1 q)).2
      ⟨hp, hq, hpx, hxq, hcross⟩
    simpa [crossPatternPMPointSet, fin_append_assoc_rn1] using hw

@[simp] theorem scalarToRn1_mem_crossPatternMPPointSet
    {f : ℝ → ℝ} {a b x : ℝ} :
    scalarToRn1 x ∈ crossPatternMPPointSet f a b ↔ crossPattern_mp f a b x := by
  constructor
  · rintro ⟨w, hw⟩
    let p : Rn 1 := ((splitAtEquiv 1 1) w).1
    let q : Rn 1 := ((splitAtEquiv 1 1) w).2
    have hwEq : w = Fin.append p q := by
      calc
        w = (splitAtEquiv 1 1).symm
              (((splitAtEquiv 1 1) w).1, ((splitAtEquiv 1 1) w).2) :=
          (Equiv.symm_apply_apply (splitAtEquiv 1 1) w).symm
        _ = Fin.append p q :=
          splitAtEquiv_symm_apply
            ((splitAtEquiv 1 1 w).1) ((splitAtEquiv 1 1 w).2)
    have hw' :
        Fin.append (Fin.append (scalarToRn1 x) p) q ∈ crossMPEndpointSet f a b := by
      simpa [crossPatternMPPointSet, hwEq, fin_append_assoc_rn1] using hw
    rcases (fin_append_triple_mem_crossMPEndpointSet
      (f := f) (a := a) (b := b) (x := scalarToRn1 x) (p := p) (q := q)).mp hw' with
      ⟨hp, hq, hpx, hxq, hcross⟩
    exact crossPattern_mp_iff_exists_endpoints.mpr
      ⟨rn1ToScalar p, rn1ToScalar q, hp, hq, hpx, hxq, hcross⟩
  · intro hpat
    rcases crossPattern_mp_iff_exists_endpoints.mp hpat with
      ⟨p, q, hp, hq, hpx, hxq, hcross⟩
    refine ⟨Fin.append (scalarToRn1 p) (scalarToRn1 q), ?_⟩
    have hw := (fin_append_triple_mem_crossMPEndpointSet
      (f := f) (a := a) (b := b) (x := scalarToRn1 x)
      (p := scalarToRn1 p) (q := scalarToRn1 q)).2
      ⟨hp, hq, hpx, hxq, hcross⟩
    simpa [crossPatternMPPointSet, fin_append_assoc_rn1] using hw

/-- The set of real points satisfying Coste's `Ψ+,−` pattern is definable. -/
theorem definable_crossPatternPMSet {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    DefinableSetOf S.Definable {x : ℝ | crossPattern_pm f a b x} := by
  have hRaw : S.Definable (crossPatternPMPointSet f a b) :=
    definable_crossPatternPMPointSet (S := S) (f := f) (a := a) (b := b) hf
  have hEq :
      crossPatternPMPointSet f a b = encodeSet ℝ {x : ℝ | crossPattern_pm f a b x} := by
    ext x
    simpa [mem_encodeSet_real, scalarToRn1_rn1ToScalar] using
      (scalarToRn1_mem_crossPatternPMPointSet
        (f := f) (a := a) (b := b) (x := rn1ToScalar x))
  simpa [DefinableSetOf, hEq] using hRaw

/-- The set of real points satisfying Coste's `Ψ−,+` pattern is definable. -/
theorem definable_crossPatternMPSet {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    DefinableSetOf S.Definable {x : ℝ | crossPattern_mp f a b x} := by
  have hRaw : S.Definable (crossPatternMPPointSet f a b) :=
    definable_crossPatternMPPointSet (S := S) (f := f) (a := a) (b := b) hf
  have hEq :
      crossPatternMPPointSet f a b = encodeSet ℝ {x : ℝ | crossPattern_mp f a b x} := by
    ext x
    simpa [mem_encodeSet_real, scalarToRn1_rn1ToScalar] using
      (scalarToRn1_mem_crossPatternMPPointSet
        (f := f) (a := a) (b := b) (x := rn1ToScalar x))
  simpa [DefinableSetOf, hEq] using hRaw

end LeanOMIN
