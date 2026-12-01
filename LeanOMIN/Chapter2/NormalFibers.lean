import LeanOMIN.Chapter2.GoodFibers

open Set

namespace LeanOMIN

/-- A point above a base point is normal if, in a product neighborhood, the family is
empty or the graph of one continuous section contained in the vertical ball. -/
def normalFiberPoint {m : ℕ} (A : Set (Rn (m + 1))) (x : Rn m) (t : ℝ) : Prop :=
  ∃ (U : Set (Rn m)) (r : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < r ∧
    ((∀ y ∈ U, ∀ s ∈ Metric.ball t r, Fin.append y (scalarToRn1 s) ∉ A) ∨
      ∃ f : Rn m → ℝ, ContinuousOn f U ∧ MapsTo f U (Metric.ball t r) ∧
        ∀ y ∈ U, ∀ s ∈ Metric.ball t r, Fin.append y (scalarToRn1 s) ∈ A ↔ s = f y)

/-- Every height above a good point is normal for a finite-fiber family. -/
theorem normalFiberPoint_of_good {m : ℕ} {A : Set (Rn (m + 1))}
    (hfin : ∀ y : Rn m, Finite {s : ℝ // Fin.append y (scalarToRn1 s) ∈ A})
    {x : Rn m} (hxGood : x ∈ goodFiberLocus A) (t : ℝ) : normalFiberPoint A x t := by
  classical
  obtain ⟨U, hU, hxU, hcard, hcont⟩ := hxGood
  let F : Set ℝ := {s | Fin.append x (scalarToRn1 s) ∈ A}
  have hF : F.Finite := hfin x
  have hAwayClosed : IsClosed (F \ {t}) := (hF.subset diff_subset).isClosed
  have htAway : t ∈ (F \ {t})ᶜ := by simp
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hAwayClosed.isOpen_compl t htAway
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hclosed : Metric.closedBall t r ⊆ (F \ {t})ᶜ :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hball
  let V (k : Fin (fiberCard A x)) : Set ℝ :=
    if orderedFiberFunction A k x = t then Metric.ball t r else (Metric.closedBall t r)ᶜ
  have hVOpen (k : Fin (fiberCard A x)) : IsOpen (V k) := by
    by_cases h : orderedFiberFunction A k x = t
    · simpa only [V, if_pos h] using (Metric.isOpen_ball : IsOpen (Metric.ball t r))
    · simpa only [V, if_neg h] using
        (Metric.isClosed_closedBall.isOpen_compl : IsOpen (Metric.closedBall t r)ᶜ)
  have hxV (k : Fin (fiberCard A x)) : orderedFiberFunction A k x ∈ V k := by
    by_cases h : orderedFiberFunction A k x = t
    · simpa only [V, if_pos h, h] using Metric.mem_ball_self hr
    · have hmem : orderedFiberFunction A k x ∈ F :=
        (fin_append_mem_iff_exists_orderedFiberFunction (hfin x)).mpr ⟨k, k.isLt, rfl⟩
      simp only [V, if_neg h, mem_compl_iff]
      exact fun hk => hclosed hk ⟨hmem, by simpa only [mem_singleton_iff] using h⟩
  let W : Set (Rn m) := U ∩ ⋂ k : Fin (fiberCard A x),
    U ∩ (orderedFiberFunction A k) ⁻¹' V k
  have hW : IsOpen W := hU.inter <| isOpen_iInter_of_finite fun k =>
    (hcont k k.isLt).isOpen_inter_preimage hU (hVOpen k)
  have hxW : x ∈ W := ⟨hxU, mem_iInter.mpr fun k => ⟨hxU, hxV k⟩⟩
  have hWU : W ⊆ U := inter_subset_left
  have hyV {y : Rn m} (hy : y ∈ W) (k : Fin (fiberCard A x)) :
      orderedFiberFunction A k y ∈ V k := (mem_iInter.mp hy.2 k).2
  -- The only sections that can meet the vertical ball are those taking value t at x.
  have hmatch {y : Rn m} {s : ℝ} (hy : y ∈ W) (hs : s ∈ Metric.ball t r)
      (hm : Fin.append y (scalarToRn1 s) ∈ A) :
      ∃ k : Fin (fiberCard A x), s = orderedFiberFunction A k y ∧
        orderedFiberFunction A k x = t := by
    obtain ⟨k, hk, hks⟩ := (fin_append_mem_iff_exists_orderedFiberFunction (hfin y)).mp hm
    rw [hcard y (hWU hy)] at hk
    let i : Fin (fiberCard A x) := ⟨k, hk⟩
    refine ⟨i, hks, ?_⟩
    by_contra h
    have hout : orderedFiberFunction A i y ∉ Metric.closedBall t r := by
      simpa only [V, if_neg h, mem_compl_iff] using hyV hy i
    exact hout (Metric.ball_subset_closedBall (hks ▸ hs))
  refine ⟨W, r, hW, hxW, hr, ?_⟩
  by_cases ht : Fin.append x (scalarToRn1 t) ∈ A
  · obtain ⟨k, hk, hkt⟩ := (fin_append_mem_iff_exists_orderedFiberFunction (hfin x)).mp ht
    let i : Fin (fiberCard A x) := ⟨k, hk⟩
    have hi : orderedFiberFunction A i x = t := hkt.symm
    have hrank (j : Fin (fiberCard A x)) (h : orderedFiberFunction A j x = t) :
        Nat.card {s : ℝ // Fin.append x (scalarToRn1 s) ∈ A ∧ s < t} = j.val := by
      have hdom := (mem_orderedFiberDomain_iff_card (hfin x) (k := j)).mpr j.isLt
      have hgraph := orderedFiberFunction_mem_graph hdom
      rw [h] at hgraph
      exact ((fin_append_mem_orderedFiberGraph_iff_card (hfin x)).mp hgraph).2
    refine Or.inr ⟨orderedFiberFunction A k, (hcont k hk).mono hWU, ?_, ?_⟩
    · intro y hy
      simpa only [V, if_pos hi] using hyV hy i
    · intro y hy s hs
      constructor
      · intro hm
        obtain ⟨j, hjs, hj⟩ := hmatch hy hs hm
        have heq : j.val = k := (hrank j hj).symm.trans (hrank i hi)
        simpa only [heq] using hjs
      · intro hys
        exact (fin_append_mem_iff_exists_orderedFiberFunction (hfin y)).mpr
          ⟨k, (hcard y (hWU hy)).symm ▸ hk, hys⟩
  · left
    intro y hy s hs hm
    obtain ⟨k, -, hk⟩ := hmatch hy hs hm
    exact ht ((fin_append_mem_iff_exists_orderedFiberFunction (hfin x)).mpr
      ⟨k, k.isLt, hk.symm⟩)

private theorem exists_empty_slab_of_normal {m : ℕ} {A : Set (Rn (m + 1))}
    {x : Rn m} {t : ℝ} (hnormal : normalFiberPoint A x t)
    (ht : Fin.append x (scalarToRn1 t) ∉ A) :
    ∃ (U : Set (Rn m)) (r : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < r ∧
      ∀ y ∈ U, ∀ s ∈ Metric.ball t r, Fin.append y (scalarToRn1 s) ∉ A := by
  obtain ⟨U, r, hU, hx, hr, hempty | ⟨f, hcont, _, hgraph⟩⟩ := hnormal
  · exact ⟨U, r, hU, hx, hr, hempty⟩
  have hne : f x ≠ t := fun heq =>
    ht ((hgraph x hx t (Metric.mem_ball_self hr)).mpr heq.symm)
  let r' := min r (dist (f x) t / 2)
  have hpos : 0 < dist (f x) t := by
    rw [Real.dist_eq]
    exact abs_pos.mpr (sub_ne_zero.mpr hne)
  have hr' : 0 < r' := lt_min hr (half_pos hpos)
  let V := U ∩ f ⁻¹' (Metric.closedBall t r')ᶜ
  have hV : IsOpen V := hcont.isOpen_inter_preimage hU Metric.isClosed_closedBall.isOpen_compl
  have hxV : x ∈ V := ⟨hx, not_le.mpr ((min_le_right _ _).trans_lt (half_lt_self hpos))⟩
  refine ⟨V, r', hV, hxV, hr', ?_⟩
  intro y hy s hs hmem
  have hsf := (hgraph y hy.1 s (Metric.ball_subset_ball (min_le_left _ _) hs)).mp hmem
  exact hy.2 (hsf ▸ Metric.ball_subset_closedBall hs)

/-- Normal slabs over a compact height set give a common open base neighborhood and one
continuous section for every member of the fiber at its center. -/
theorem exists_local_fiberGraphs_of_normal {m : ℕ} {A : Set (Rn (m + 1))}
    {x : Rn m} (hfin : Finite {s : ℝ // Fin.append x (scalarToRn1 s) ∈ A})
    {B : Set ℝ} (hB : IsCompact B)
    (hbounded : ∀ ⦃y s⦄, Fin.append y (scalarToRn1 s) ∈ A → s ∈ B)
    (hnormal : ∀ t ∈ B, normalFiberPoint A x t) :
    ∃ (U : Set (Rn m)) (f : Fin (fiberCard A x) → Rn m → ℝ), IsOpen U ∧ x ∈ U ∧
      (∀ i, ContinuousOn (f i) U) ∧
      (∀ i, f i x = orderedFiberFunction A i x) ∧
      ∀ y ∈ U, ∀ t : ℝ, Fin.append y (scalarToRn1 t) ∈ A ↔ ∃ i, t = f i y := by
  classical
  have hGraph (i : Fin (fiberCard A x)) : ∃ (W : Set (Rn m)) (r : ℝ) (g : Rn m → ℝ),
      IsOpen W ∧ x ∈ W ∧ 0 < r ∧ ContinuousOn g W ∧
      MapsTo g W (Metric.ball (g x) r) ∧ g x = orderedFiberFunction A i x ∧
      ∀ y ∈ W, ∀ s ∈ Metric.ball (g x) r, Fin.append y (scalarToRn1 s) ∈ A ↔ s = g y := by
    let t := orderedFiberFunction A i x
    have ht : Fin.append x (scalarToRn1 t) ∈ A :=
      (fin_append_mem_iff_exists_orderedFiberFunction hfin).mpr ⟨i, i.isLt, rfl⟩
    obtain ⟨W, r, hW, hxW, hr, hcase⟩ := hnormal t (hbounded ht)
    rcases hcase with hempty | ⟨g, hg, hgmap, hgraph⟩
    · exact (hempty x hxW t (Metric.mem_ball_self hr) ht).elim
    · have hEq : g x = t := ((hgraph x hxW t (Metric.mem_ball_self hr)).mp ht).symm
      refine ⟨W, r, g, hW, hxW, hr, hg, ?_, hEq, ?_⟩
      · simpa only [hEq] using hgmap
      · simpa only [hEq] using hgraph
  choose W r g hW hxW hr hgCont hgMap hgCenter hgGraph using hGraph
  -- The closed remainder of the height set avoids the fiber at x, so its slabs can be empty.
  let C := B \ ⋃ i, Metric.ball (g i x) (r i)
  have hC : IsCompact C := hB.diff (isOpen_iUnion fun _ => Metric.isOpen_ball)
  have hAvoid (t : C) : Fin.append x (scalarToRn1 t) ∉ A := by
    intro ht
    obtain ⟨k, hk, htk⟩ := (fin_append_mem_iff_exists_orderedFiberFunction hfin).mp ht
    let i : Fin (fiberCard A x) := ⟨k, hk⟩
    have heq : t.val = g i x := htk.trans (hgCenter i).symm
    exact t.property.2 (mem_iUnion.mpr ⟨i, by
      rw [heq]
      exact Metric.mem_ball_self (hr i)⟩)
  choose V ρ hV hxV hρ hEmpty using
    (fun t : C => exists_empty_slab_of_normal (hnormal t t.property.1) (hAvoid t))
  have hcover : C ⊆ ⋃ j : C, Metric.ball j (ρ j) := by
    intro s hs
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hρ ⟨s, hs⟩)⟩
  obtain ⟨T, hT⟩ := hC.elim_finite_subcover (fun j : C => Metric.ball j (ρ j))
    (fun _ => Metric.isOpen_ball) hcover
  let U := (⋂ i, W i) ∩ ⋂ j : T, V j
  have hU : IsOpen U := (isOpen_iInter_of_finite hW).inter
    (isOpen_iInter_of_finite fun j : T => hV j)
  have hxU : x ∈ U := ⟨mem_iInter.mpr hxW, mem_iInter.mpr fun j : T => hxV j⟩
  have hyW {y} (hy : y ∈ U) (i) : y ∈ W i := mem_iInter.mp hy.1 i
  refine ⟨U, g, hU, hxU, fun i => (hgCont i).mono (fun y hy => hyW hy i), hgCenter, ?_⟩
  intro y hy t
  constructor
  · intro hm
    by_cases ht : t ∈ ⋃ i, Metric.ball (g i x) (r i)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp ht
      exact ⟨i, (hgGraph i y (hyW hy i) t hi).mp hm⟩
    · obtain ⟨j, hjT, hj⟩ := mem_iUnion₂.mp (hT ⟨hbounded hm, ht⟩)
      exact (hEmpty j y (mem_iInter.mp hy.2 ⟨j, hjT⟩) t hj hm).elim
  · rintro ⟨i, rfl⟩
    exact (hgGraph i y (hyW hy i) (g i y) (hgMap i (hyW hy i))).mpr rfl

private theorem strictMono_orderedFiberFunction {m : ℕ} {A : Set (Rn (m + 1))}
    {x : Rn m} (hfin : Finite {t : ℝ // Fin.append x (scalarToRn1 t) ∈ A}) :
    StrictMono (fun i : Fin (fiberCard A x) => orderedFiberFunction A i x) := by
  let F : Set ℝ := {t | Fin.append x (scalarToRn1 t) ∈ A}
  have hF : F.Finite := hfin
  let below (i : Fin (fiberCard A x)) : Set ℝ := {t | t ∈ F ∧ t < orderedFiberFunction A i x}
  have hcard (i : Fin (fiberCard A x)) : Nat.card (below i) = i.val := by
    have hdom := (mem_orderedFiberDomain_iff_card hfin (k := i)).mpr i.isLt
    exact ((fin_append_mem_orderedFiberGraph_iff_card hfin).mp
      (orderedFiberFunction_mem_graph hdom)).2
  intro i j hij
  by_contra! hji
  have hsub : below j ⊆ below i := fun _ h => ⟨h.1, h.2.trans_le hji⟩
  letI : Finite (below i) := hF.subset (fun _ h => h.1)
  have hle := Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
  rw [hcard j, hcard i] at hle
  exact (not_le_of_gt hij) hle

/-- Normality at every height in a compact set containing all fibers makes the base point
good: on a common neighborhood the fibers have one continuous section for each rank. -/
theorem mem_goodFiberLocus_of_normal {m : ℕ} {A : Set (Rn (m + 1))}
    (hfin : ∀ y : Rn m, Finite {t : ℝ // Fin.append y (scalarToRn1 t) ∈ A})
    {x : Rn m} {B : Set ℝ} (hB : IsCompact B)
    (hbounded : ∀ ⦃y t⦄, Fin.append y (scalarToRn1 t) ∈ A → t ∈ B)
    (hnormal : ∀ t ∈ B, normalFiberPoint A x t) : x ∈ goodFiberLocus A := by
  classical
  obtain ⟨U, f, hU, hxU, hcont, hcenter, hgraphs⟩ :=
    exists_local_fiberGraphs_of_normal (hfin x) hB hbounded hnormal
  let I := Fin (fiberCard A x)
  let P := {p : I × I // p.1 < p.2}
  let V (p : P) := U ∩ (fun y => (f p.val.1 y, f p.val.2 y)) ⁻¹' {r : ℝ × ℝ | r.1 < r.2}
  let W := U ∩ ⋂ p : P, V p
  have hW : IsOpen W := hU.inter <| isOpen_iInter_of_finite fun p =>
    ((hcont p.val.1).prodMk (hcont p.val.2)).isOpen_inter_preimage hU
      (isOpen_lt continuous_fst continuous_snd)
  have hxW : x ∈ W := by
    refine ⟨hxU, mem_iInter.mpr fun p => ⟨hxU, ?_⟩⟩
    change f p.val.1 x < f p.val.2 x
    rw [hcenter, hcenter]
    exact strictMono_orderedFiberFunction (hfin x) p.property
  have hWU : W ⊆ U := inter_subset_left
  have hmono {y : Rn m} (hy : y ∈ W) : StrictMono (fun i => f i y) :=
    fun i j hij => (mem_iInter.mp hy.2 ⟨(i, j), hij⟩).2
  have hEl {y : Rn m} (hy : y ∈ W) (i : I) : Fin.append y (scalarToRn1 (f i y)) ∈ A :=
    (hgraphs y (hWU hy) (f i y)).mpr ⟨i, rfl⟩
  let fiberEquiv (y : Rn m) (hy : y ∈ W) : I ≃ {t : ℝ // Fin.append y (scalarToRn1 t) ∈ A} :=
    Equiv.ofBijective (fun i => ⟨f i y, hEl hy i⟩) ⟨
      fun i j hij => (hmono hy).injective (congrArg Subtype.val hij), fun t => by
        obtain ⟨i, hi⟩ := (hgraphs y (hWU hy) t.val).mp t.property
        exact ⟨i, Subtype.ext hi.symm⟩⟩
  have hcard (y : Rn m) (hy : y ∈ W) : fiberCard A y = fiberCard A x :=
    (Nat.card_congr (fiberEquiv y hy)).symm.trans (Nat.card_fin _)
  refine ⟨W, hW, hxW, hcard, fun k hk => ?_⟩
  let i : I := ⟨k, hk⟩
  refine ((hcont i).mono hWU).congr fun y hy => ?_
  let e := fiberEquiv y hy
  let belowI : Fin k ≃ {j : I // j < i} := Fin.castLEquiv (Nat.le_of_lt hk)
  let restrictBelow : {j : I // j < i} ≃ {t : {s : ℝ // Fin.append y (scalarToRn1 s) ∈ A} //
      t.val < f i y} := e.subtypeEquiv fun j => (hmono hy).lt_iff_lt.symm
  let flatten := Equiv.subtypeSubtypeEquivSubtypeInter
    (fun s : ℝ => Fin.append y (scalarToRn1 s) ∈ A) (· < f i y)
  have hbelow : Nat.card {s : ℝ // Fin.append y (scalarToRn1 s) ∈ A ∧ s < f i y} = k :=
    (Nat.card_congr ((belowI.trans restrictBelow).trans flatten)).symm.trans (Nat.card_fin k)
  have hRank := (fin_append_mem_orderedFiberGraph_iff_card (hfin y)).mpr ⟨hEl hy i, hbelow⟩
  have hyk : k < fiberCard A y := by simpa only [hcard y hy] using hk
  have hDom := (mem_orderedFiberDomain_iff_card (hfin y) (k := k)).mpr hyk
  exact orderedFiberGraph_unique (hfin y) (orderedFiberFunction_mem_graph hDom) hRank

end LeanOMIN
