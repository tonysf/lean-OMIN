import LeanOMIN.Chapter2.CrossPatterns

open Set

namespace LeanOMIN

/-! ### The definable locus of local constancy -/

/-- A point has a neighborhood inside `(a,b)` on which `f` is constant. -/
def LocallyConstantOnIooAt (f : ℝ → ℝ) (a b x : ℝ) : Prop :=
  ∃ p q : ℝ,
    p ∈ Set.Ioo a b ∧ q ∈ Set.Ioo a b ∧ p < x ∧ x < q ∧
      ∀ t ∈ Set.Ioo p q, f t = f x

/-- The points of `(a,b)` at which `f` is locally constant. -/
def localConstantLocus (f : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  {x : ℝ | LocallyConstantOnIooAt f a b x}

@[simp] theorem mem_localConstantLocus {f : ℝ → ℝ} {a b x : ℝ} :
    x ∈ localConstantLocus f a b ↔ LocallyConstantOnIooAt f a b x :=
  Iff.rfl

/-- Raw triples `(x,t,y)` witnessing that `x,t ∈ (a,b)` and `f x = y = f t`. -/
def sameFiberDomainPairWitnessSet (f : ℝ → ℝ) (a b : ℝ) : Set (Rn 3) :=
  liftPairSet (k := 1) (2 : Fin 3) (0 : Fin 3) (pairFiberRel f a b) ∩
    liftPairSet (k := 1) (2 : Fin 3) (1 : Fin 3) (pairFiberRel f a b)

@[simp] theorem fin_append_triple_mem_sameFiberDomainPairWitnessSet
    {f : ℝ → ℝ} {a b : ℝ} {x t y : Rn 1} :
    Fin.append (Fin.append x t) y ∈ sameFiberDomainPairWitnessSet f a b ↔
      rn1ToScalar x ∈ Set.Ioo a b ∧
      rn1ToScalar t ∈ Set.Ioo a b ∧
      rn1ToScalar y = f (rn1ToScalar x) ∧
      rn1ToScalar y = f (rn1ToScalar t) := by
  rw [sameFiberDomainPairWitnessSet, mem_inter_iff]
  rw [mem_liftPairSet_iff (k := 1) (i := (2 : Fin 3)) (j := (0 : Fin 3)) (by decide)]
  rw [mem_liftPairSet_iff (k := 1) (i := (2 : Fin 3)) (j := (1 : Fin 3)) (by decide)]
  rw [fin_append_mem_pairFiberRel, fin_append_mem_pairFiberRel]
  constructor
  · rintro ⟨⟨hx, hyx⟩, ht, hyt⟩
    exact ⟨hx, ht, hyx, hyt⟩
  · rintro ⟨hx, ht, hyx, hyt⟩
    exact ⟨⟨hx, hyx⟩, ht, hyt⟩

/-- The raw domain-pair relation `(x,t)` saying that `x` and `t` have the same `f`-value. -/
def sameFiberDomainPairSet (f : ℝ → ℝ) (a b : ℝ) : Set (Rn 2) :=
  prefixProjection 2 1 (sameFiberDomainPairWitnessSet f a b)

@[simp] theorem fin_append_mem_sameFiberDomainPairSet
    {f : ℝ → ℝ} {a b : ℝ} {x t : Rn 1} :
    Fin.append x t ∈ sameFiberDomainPairSet f a b ↔
      rn1ToScalar x ∈ Set.Ioo a b ∧
      rn1ToScalar t ∈ Set.Ioo a b ∧
      f (rn1ToScalar t) = f (rn1ToScalar x) := by
  rw [sameFiberDomainPairSet, mem_prefixProjection]
  constructor
  · rintro ⟨y, hy⟩
    rcases (fin_append_triple_mem_sameFiberDomainPairWitnessSet
      (f := f) (a := a) (b := b) (x := x) (t := t) (y := y)).mp hy with
      ⟨hx, ht, hyx, hyt⟩
    exact ⟨hx, ht, hyt.symm.trans hyx⟩
  · rintro ⟨hx, ht, htx⟩
    refine ⟨scalarToRn1 (f (rn1ToScalar x)), ?_⟩
    exact (fin_append_triple_mem_sameFiberDomainPairWitnessSet
      (f := f) (a := a) (b := b) (x := x) (t := t)
      (y := scalarToRn1 (f (rn1ToScalar x)))).2
      ⟨hx, ht, by simp, by simpa using htx.symm⟩

/-- The raw same-fiber witness relation is definable for a definable scalar map. -/
theorem definable_sameFiberDomainPairWitnessSet
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    S.Definable (sameFiberDomainPairWitnessSet f a b) := by
  have hFiber : S.Definable (pairFiberRel f a b) :=
    definable_pairFiberRel (S := S) (f := f) (a := a) (b := b) hf
  exact S.definable_inter
    (definable_liftPairSet (k := 1) (i := (2 : Fin 3)) (j := (0 : Fin 3)) hFiber)
    (definable_liftPairSet (k := 1) (i := (2 : Fin 3)) (j := (1 : Fin 3)) hFiber)

/-- The raw same-fiber domain-pair relation is definable. -/
theorem definable_sameFiberDomainPairSet
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    S.Definable (sameFiberDomainPairSet f a b) :=
  S.definable_projection (definable_sameFiberDomainPairWitnessSet (S := S) hf)

/-- Domain pairs `(x,t)` on which `f` takes different values. -/
def differentFiberDomainPairSet (f : ℝ → ℝ) (a b : ℝ) : Set (Rn 2) :=
  ambientEndpointPairSet a b ∩ (sameFiberDomainPairSet f a b)ᶜ

@[simp] theorem fin_append_mem_differentFiberDomainPairSet
    {f : ℝ → ℝ} {a b : ℝ} {x t : Rn 1} :
    Fin.append x t ∈ differentFiberDomainPairSet f a b ↔
      rn1ToScalar x ∈ Set.Ioo a b ∧
      rn1ToScalar t ∈ Set.Ioo a b ∧
      f (rn1ToScalar t) ≠ f (rn1ToScalar x) := by
  rw [differentFiberDomainPairSet, mem_inter_iff,
    fin_append_mem_ambientEndpointPairSet, mem_compl_iff,
    fin_append_mem_sameFiberDomainPairSet]
  constructor
  · rintro ⟨⟨hx, ht⟩, hnot⟩
    exact ⟨hx, ht, fun heq => hnot ⟨hx, ht, heq⟩⟩
  · rintro ⟨hx, ht, hne⟩
    exact ⟨⟨hx, ht⟩, fun hsame => hne hsame.2.2⟩

/-- The raw different-fiber domain-pair relation is definable. -/
theorem definable_differentFiberDomainPairSet
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    S.Definable (differentFiberDomainPairSet f a b) := by
  have hIoo : S.Definable (encodeSet ℝ (Set.Ioo a b)) := by
    simpa [DefinableSetOf] using S.definableIoo a b
  have hDomainPairs : S.Definable (ambientEndpointPairSet a b) := by
    simpa [ambientEndpointPairSet] using S.definable_prod hIoo hIoo
  exact S.definable_inter hDomainPairs
    (S.definable_compl (definable_sameFiberDomainPairSet (S := S) hf))

/-- Raw quadruples `(x,p,q,t)` with `p < t < q` and `f t ≠ f x`. -/
def localConstantViolationQuadrupleSet
    (f : ℝ → ℝ) (a b : ℝ) : Set (Rn 4) :=
  liftPairSet (k := 2) (1 : Fin 4) (3 : Fin 4) rawLtSet ∩
    liftPairSet (k := 2) (3 : Fin 4) (2 : Fin 4) rawLtSet ∩
    liftPairSet (k := 2) (0 : Fin 4) (3 : Fin 4)
      (differentFiberDomainPairSet f a b)

@[simp] theorem fin_append_quadruple_mem_localConstantViolationQuadrupleSet
    {f : ℝ → ℝ} {a b : ℝ} {x p q t : Rn 1} :
    Fin.append (Fin.append (Fin.append x p) q) t ∈
        localConstantViolationQuadrupleSet f a b ↔
      rn1ToScalar p < rn1ToScalar t ∧
      rn1ToScalar t < rn1ToScalar q ∧
      rn1ToScalar x ∈ Set.Ioo a b ∧
      rn1ToScalar t ∈ Set.Ioo a b ∧
      f (rn1ToScalar t) ≠ f (rn1ToScalar x) := by
  have hzero :
      Fin.append (Fin.append (Fin.append x p) q) t (0 : Fin 4) = rn1ToScalar x := by
    rfl
  have hone :
      Fin.append (Fin.append (Fin.append x p) q) t (1 : Fin 4) = rn1ToScalar p := by
    rfl
  have htwo :
      Fin.append (Fin.append (Fin.append x p) q) t (2 : Fin 4) = rn1ToScalar q := by
    rfl
  have hthree :
      Fin.append (Fin.append (Fin.append x p) q) t (3 : Fin 4) = rn1ToScalar t := by
    rfl
  rw [localConstantViolationQuadrupleSet, mem_inter_iff, mem_inter_iff]
  rw [mem_liftPairSet_iff (k := 2) (i := (1 : Fin 4)) (j := (3 : Fin 4)) (by decide)]
  rw [mem_liftPairSet_iff (k := 2) (i := (3 : Fin 4)) (j := (2 : Fin 4)) (by decide)]
  rw [mem_liftPairSet_iff (k := 2) (i := (0 : Fin 4)) (j := (3 : Fin 4)) (by decide)]
  rw [fin_append_mem_rawLtSet, fin_append_mem_rawLtSet,
    fin_append_mem_differentFiberDomainPairSet]
  simp only [rn1ToScalar_scalarToRn1]
  rw [hzero, hone, htwo, hthree]
  simp only [and_assoc]

/-- The raw local-constancy violation relation is definable. -/
theorem definable_localConstantViolationQuadrupleSet
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    S.Definable (localConstantViolationQuadrupleSet f a b) := by
  have hLt : S.Definable rawLtSet := by
    simpa [rawLtSet, DefinableSetOf] using S.definableLt
  have hDifferent : S.Definable (differentFiberDomainPairSet f a b) :=
    definable_differentFiberDomainPairSet (S := S) hf
  exact S.definable_inter
    (S.definable_inter
      (definable_liftPairSet (k := 2) (i := (1 : Fin 4)) (j := (3 : Fin 4)) hLt)
      (definable_liftPairSet (k := 2) (i := (3 : Fin 4)) (j := (2 : Fin 4)) hLt))
    (definable_liftPairSet (k := 2) (i := (0 : Fin 4)) (j := (3 : Fin 4)) hDifferent)

/-- Endpoint triples `(x,p,q)` admitting a point where local constancy fails. -/
def localConstantViolationEndpointSet
    (f : ℝ → ℝ) (a b : ℝ) : Set (Rn 3) :=
  prefixProjection 3 1 (localConstantViolationQuadrupleSet f a b)

@[simp] theorem fin_append_triple_mem_localConstantViolationEndpointSet
    {f : ℝ → ℝ} {a b : ℝ} {x p q : Rn 1} :
    Fin.append (Fin.append x p) q ∈ localConstantViolationEndpointSet f a b ↔
      ∃ t : ℝ,
        rn1ToScalar p < t ∧ t < rn1ToScalar q ∧
        rn1ToScalar x ∈ Set.Ioo a b ∧ t ∈ Set.Ioo a b ∧
        f t ≠ f (rn1ToScalar x) := by
  rw [localConstantViolationEndpointSet, mem_prefixProjection]
  constructor
  · rintro ⟨t, ht⟩
    rcases (fin_append_quadruple_mem_localConstantViolationQuadrupleSet
      (f := f) (a := a) (b := b) (x := x) (p := p) (q := q) (t := t)).mp ht with
      ⟨hpt, htq, hx, htmem, hne⟩
    exact ⟨rn1ToScalar t, hpt, htq, hx, htmem, hne⟩
  · rintro ⟨t, hpt, htq, hx, htmem, hne⟩
    refine ⟨scalarToRn1 t, ?_⟩
    exact (fin_append_quadruple_mem_localConstantViolationQuadrupleSet
      (f := f) (a := a) (b := b) (x := x) (p := p) (q := q)
      (t := scalarToRn1 t)).2
      ⟨by simpa using hpt, by simpa using htq, hx, by simpa using htmem, by simpa using hne⟩

/-- Violating endpoint triples are definable. -/
theorem definable_localConstantViolationEndpointSet
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    S.Definable (localConstantViolationEndpointSet f a b) :=
  S.definable_projection (definable_localConstantViolationQuadrupleSet (S := S) hf)

/-- Endpoint neighborhoods on which `f` is constant with value `f x`. -/
def localConstantEndpointSet (f : ℝ → ℝ) (a b : ℝ) : Set (Rn 3) :=
  crossEndpointCoreSet a b ∩ (localConstantViolationEndpointSet f a b)ᶜ

@[simp] theorem fin_append_triple_mem_localConstantEndpointSet
    {f : ℝ → ℝ} {a b : ℝ} {x p q : Rn 1} :
    Fin.append (Fin.append x p) q ∈ localConstantEndpointSet f a b ↔
      rn1ToScalar p ∈ Set.Ioo a b ∧
      rn1ToScalar q ∈ Set.Ioo a b ∧
      rn1ToScalar p < rn1ToScalar x ∧
      rn1ToScalar x < rn1ToScalar q ∧
      ∀ t ∈ Set.Ioo (rn1ToScalar p) (rn1ToScalar q),
        f t = f (rn1ToScalar x) := by
  constructor
  · rintro ⟨hcore, hbad⟩
    rcases (fin_append_triple_mem_crossEndpointCoreSet
      (a := a) (b := b) (x := x) (p := p) (q := q)).mp hcore with
      ⟨hp, hq, hpx, hxq⟩
    refine ⟨hp, hq, hpx, hxq, ?_⟩
    intro t ht
    by_contra hne
    apply hbad
    exact (fin_append_triple_mem_localConstantViolationEndpointSet
      (f := f) (a := a) (b := b) (x := x) (p := p) (q := q)).2
      ⟨t, ht.1, ht.2,
        ⟨hp.1.trans hpx, hxq.trans hq.2⟩,
        ⟨hp.1.trans ht.1, ht.2.trans hq.2⟩, hne⟩
  · rintro ⟨hp, hq, hpx, hxq, hconst⟩
    refine ⟨(fin_append_triple_mem_crossEndpointCoreSet
      (a := a) (b := b) (x := x) (p := p) (q := q)).2 ⟨hp, hq, hpx, hxq⟩, ?_⟩
    intro hbad
    rcases (fin_append_triple_mem_localConstantViolationEndpointSet
      (f := f) (a := a) (b := b) (x := x) (p := p) (q := q)).mp hbad with
      ⟨t, hpt, htq, -, -, hne⟩
    exact hne (hconst t ⟨hpt, htq⟩)

/-- Endpoint witnesses for local constancy form a definable set. -/
theorem definable_localConstantEndpointSet
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    S.Definable (localConstantEndpointSet f a b) :=
  S.definable_inter (definable_crossEndpointCoreSet (S := S) a b)
    (S.definable_compl (definable_localConstantViolationEndpointSet (S := S) hf))

/-- Raw centers admitting an endpoint witness for local constancy. -/
def localConstantPointSet (f : ℝ → ℝ) (a b : ℝ) : Set (Rn 1) :=
  prefixProjection 1 2 (localConstantEndpointSet f a b)

/-- The raw point set is definable. -/
theorem definable_localConstantPointSet
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    S.Definable (localConstantPointSet f a b) :=
  S.definable_projection (definable_localConstantEndpointSet (S := S) hf)

@[simp] theorem scalarToRn1_mem_localConstantPointSet
    {f : ℝ → ℝ} {a b x : ℝ} :
    scalarToRn1 x ∈ localConstantPointSet f a b ↔
      LocallyConstantOnIooAt f a b x := by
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
        Fin.append (Fin.append (scalarToRn1 x) p) q ∈ localConstantEndpointSet f a b := by
      simpa [localConstantPointSet, hwEq, fin_append_assoc_rn1] using hw
    rcases (fin_append_triple_mem_localConstantEndpointSet
      (f := f) (a := a) (b := b) (x := scalarToRn1 x) (p := p) (q := q)).mp hw' with
      ⟨hp, hq, hpx, hxq, hconst⟩
    exact ⟨rn1ToScalar p, rn1ToScalar q, hp, hq, hpx, hxq, hconst⟩
  · rintro ⟨p, q, hp, hq, hpx, hxq, hconst⟩
    refine ⟨Fin.append (scalarToRn1 p) (scalarToRn1 q), ?_⟩
    have hw := (fin_append_triple_mem_localConstantEndpointSet
      (f := f) (a := a) (b := b) (x := scalarToRn1 x)
      (p := scalarToRn1 p) (q := scalarToRn1 q)).2
      ⟨hp, hq, hpx, hxq, hconst⟩
    simpa [localConstantPointSet, fin_append_assoc_rn1] using hw

/-- The semantic local-constant locus of a definable scalar map is definable. -/
theorem definable_localConstantLocus
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    DefinableSetOf S.Definable (localConstantLocus f a b) := by
  have hRaw : S.Definable (localConstantPointSet f a b) :=
    definable_localConstantPointSet (S := S) hf
  have hEq :
      localConstantPointSet f a b = encodeSet ℝ (localConstantLocus f a b) := by
    ext x
    simpa [mem_encodeSet_real, scalarToRn1_rn1ToScalar] using
      (scalarToRn1_mem_localConstantPointSet
        (f := f) (a := a) (b := b) (x := rn1ToScalar x))
  simpa [DefinableSetOf, hEq] using hRaw

/-- Local constancy persists throughout its witnessing interval, so its locus is open. -/
theorem isOpen_localConstantLocus (f : ℝ → ℝ) (a b : ℝ) :
    IsOpen (localConstantLocus f a b) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change LocallyConstantOnIooAt f a b x at hx
  rcases hx with ⟨p, q, hp, hq, hpx, hxq, hconst⟩
  have hxIoo : x ∈ Set.Ioo p q := ⟨hpx, hxq⟩
  apply Filter.mem_of_superset (IsOpen.mem_nhds isOpen_Ioo hxIoo)
  intro z hz
  change LocallyConstantOnIooAt f a b z
  refine ⟨p, q, hp, hq, hz.1, hz.2, ?_⟩
  intro t ht
  exact (hconst t ht).trans (hconst z hz).symm

end LeanOMIN
