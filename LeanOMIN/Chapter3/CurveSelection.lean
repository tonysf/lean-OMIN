import LeanOMIN.Chapter2.OneVariableConsequences

open Set Function

namespace LeanOMIN.OMinStructure

private def selectionTube {n : ℕ} (A : Set (Rn n)) (b : Rn n) : Set (Rn (1 + n)) :=
  rawProdSet 1 n Set.univ A ∩
    encodeSet (ℝ × Rn n) {p | dist p.2 b < p.1}

private theorem mem_selectionTube_append {n : ℕ} {A : Set (Rn n)} {b : Rn n}
    {x : Rn 1} {y : Rn n} :
    Fin.append x y ∈ selectionTube A b ↔ y ∈ A ∧ dist y b < rn1ToScalar x := by
  change ((splitAtEquiv 1 n (Fin.append x y)).1 ∈ Set.univ ∧
      (splitAtEquiv 1 n (Fin.append x y)).2 ∈ A) ∧
      dist (splitAtEquiv 1 n (Fin.append x y)).2 b <
        rn1ToScalar (splitAtEquiv 1 n (Fin.append x y)).1 ↔ _
  simp

private theorem prefixProjection_selectionTube {n : ℕ} {A : Set (Rn n)} {b : Rn n}
    (hb : b ∈ closure A) :
    prefixProjection 1 n (selectionTube A b) = encodeSet ℝ (Set.Ioi 0) := by
  ext x
  change (∃ y, Fin.append x y ∈ selectionTube A b) ↔ 0 < rn1ToScalar x
  simp only [mem_selectionTube_append]
  constructor
  · rintro ⟨y, -, hy⟩
    exact dist_nonneg.trans_lt hy
  · intro hx
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hb (rn1ToScalar x) hx
    exact ⟨y, hy, by simpa [dist_comm] using hdist⟩

/-- Coste, Theorem 3.2, from definable choice over a one-dimensional base. -/
theorem curveSelection_of_definableChoice (S : OMinStructure) {n : ℕ}
    (choose : ∀ {T : Set (Rn (1 + n))}, S.Definable T →
      ∃ g : Rn 1 → Rn n,
        S.DefinableMap (prefixProjection 1 n T) g ∧
        MapsTo (fun x => Fin.append x (g x)) (prefixProjection 1 n T) T)
    {A : Set (Rn n)} {b : Rn n} (hA : S.Definable A) (hb : b ∈ closure A) :
    ∃ γ : ℝ → Rn n,
      S.DefinableMap (Set.Ico (0 : ℝ) 1) γ ∧
      ContinuousOn γ (Set.Ico (0 : ℝ) 1) ∧
      γ 0 = b ∧
      MapsTo γ (Set.Ioo (0 : ℝ) 1) A := by
  have hTube : S.Definable (selectionTube A b) :=
    S.definable_inter (S.definable_prod S.definable_univ hA) (S.definable_metricTube b)
  obtain ⟨g, hgDef, hgTube⟩ := choose hTube
  rw [prefixProjection_selectionTube hb] at hgDef hgTube
  let f : ℝ → Rn n := fun t => g (scalarToRn1 t)
  have hfDef : S.DefinableMap (Set.Ioi (0 : ℝ)) f := by
    unfold DefinableMap DefinableMapOf DefinableSetOf at hgDef ⊢
    convert hgDef using 1
    ext z
    let p := splitAtEquiv 1 n z
    change (0 < rn1ToScalar p.1 ∧ p.2 = g (scalarToRn1 (rn1ToScalar p.1))) ↔
      (0 < rn1ToScalar p.1 ∧ p.2 = g p.1)
    rw [scalarToRn1_rn1ToScalar]
  have hfTube {t : ℝ} (ht : 0 < t) : f t ∈ A ∧ dist (f t) b < t := by
    have ht' : scalarToRn1 t ∈ encodeSet ℝ (Set.Ioi 0) := by simpa using ht
    simpa [f] using (mem_selectionTube_append.mp (hgTube ht'))
  obtain ⟨ε, hε, hfCont⟩ := S.vectorEventuallyContinuous_of_definableMap_Ioi hfDef
  simp only [zero_add] at hfCont
  let ρ : ℝ → ℝ := fun t => ε * t
  have hρMap : MapsTo ρ (Set.Ioo 0 1) (Set.Ioo 0 ε) := by
    intro t ht
    exact ⟨mul_pos hε ht.1, by simpa [ρ] using mul_lt_mul_of_pos_left ht.2 hε⟩
  have hρDef : S.DefinableMap (Set.Ioo (0 : ℝ) 1) ρ := by
    simpa only [ρ, add_zero] using S.definable_restrict (Set.subset_univ _)
      (S.definableIoo 0 1) (S.definableRealAffine ε 0)
  have hfρDef : S.DefinableMap (Set.Ioo (0 : ℝ) 1) (f ∘ ρ) :=
    S.definable_comp hρDef hfDef fun _ ht => (hρMap ht).1
  have hρCont : Continuous ρ := continuous_const.mul continuous_id
  let γ := piecewiseOn ({0} : Set ℝ) (fun _ => b) (f ∘ ρ)
  have hγZero : γ 0 = b := by simp [γ]
  have hγPos {t : ℝ} (ht : 0 < t) : γ t = f (ρ t) := by
    exact piecewiseOn_of_not_mem (by simpa using ht.ne')
  have hZeroDef : DefinableSetOf S.Definable ({0} : Set ℝ) := by
    simpa only [Set.Icc_self] using S.definableIcc 0 0
  have hDisjoint : Disjoint ({0} : Set ℝ) (Set.Ioo 0 1) := by simp
  have hUnion : ({0} : Set ℝ) ∪ Set.Ioo 0 1 = Set.Ico 0 1 := by
    simpa only [Set.insert_eq] using Set.Ioo_insert_left (zero_lt_one : (0 : ℝ) < 1)
  refine ⟨γ, ?_, ?_, hγZero, ?_⟩
  · rw [← hUnion]
    exact S.definable_piecewise hDisjoint hZeroDef (S.definableIoo 0 1)
      (S.definable_const _ b hZeroDef) hfρDef
  · have hcontPos : ContinuousOn γ (Set.Ioo (0 : ℝ) 1) :=
      (hfCont.comp hρCont.continuousOn hρMap).congr fun t ht => hγPos ht.1
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      rw [Metric.continuousWithinAt_iff]
      intro η hη
      refine ⟨η / ε, div_pos hη hε, fun u hu hdist => ?_⟩
      rw [hγZero]
      rcases hu.1.eq_or_lt with hu0 | hu0
      · subst u
        simpa [hγZero] using hη
      · have huLt : u < η / ε := by
          simpa [Real.dist_eq, abs_of_nonneg hu.1] using hdist
        rw [hγPos hu0]
        exact (hfTube (mul_pos hε hu0)).2.trans (by
          simpa [ρ, mul_comm] using (lt_div_iff₀ hε).mp huLt)
    · have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨h, ht.2⟩
      exact ((hcontPos t ht').continuousAt (isOpen_Ioo.mem_nhds ht')).continuousWithinAt
  · intro t ht
    rw [hγPos ht.1]
    exact (hfTube (hρMap ht).1).1

end LeanOMIN.OMinStructure
