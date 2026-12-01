import LeanOMIN.Chapter4.FiniteFiberExtension

open Set Function

namespace LeanOMIN

/-- On a connected set, a continuous section that takes its values among
finitely many strictly ordered continuous sections agrees with one section. -/
theorem eqOn_one_of_mem_orderedGraphs {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsConnected A) {k : ℕ} {f : Fin k → X → ℝ} {g : X → ℝ}
    (hf : ∀ i, ContinuousOn (f i) A) (hg : ContinuousOn g A)
    (hOrder : ∀ x ∈ A, StrictMono (fun i => f i x))
    (hCover : ∀ x ∈ A, ∃ i, g x = f i x) : ∃ i, EqOn g (f i) A := by
  let Z (i : Fin k) : Set A := {x | g x.val = f i x.val}
  let K := {i : Fin k // (Z i).Nonempty}
  let J (i : K) := Z i.val
  letI : PreconnectedSpace A := Subtype.preconnectedSpace hA.isPreconnected
  have hClosed (i : K) : IsClosed (J i) := isClosed_eq hg.restrict (hf i.val).restrict
  have hDisjoint : Pairwise (Disjoint on J) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    apply hij
    apply Subtype.ext
    exact (hOrder x.val x.property).injective (hxi.symm.trans hxj)
  have hAll (x : A) : ∃ i : K, x ∈ J i := by
    obtain ⟨i, hi⟩ := hCover x.val x.property
    exact ⟨⟨i, ⟨x, hi⟩⟩, hi⟩
  have hUnion : (⋃ i : K, J i) = univ := eq_univ_of_forall (fun x => mem_iUnion.mpr (hAll x))
  letI : Subsingleton K :=
    subsingleton_of_disjoint_isClosed_iUnion_eq_univ (fun i : K => i.property) hDisjoint hClosed hUnion
  obtain ⟨a, ha⟩ := hA.nonempty
  obtain ⟨i, _⟩ := hAll ⟨a, ha⟩
  refine ⟨i.val, ?_⟩
  intro x hx
  obtain ⟨j, hj⟩ := hAll ⟨x, hx⟩
  exact Subsingleton.elim j i ▸ hj

/-- A strict band over a domain closes to the closed band over its closure
when the endpoints extend continuously. The closed band allows the two
endpoints to coincide over boundary points. -/
theorem closure_band_eq_closedBand {X : Type*} [TopologicalSpace X] {A : Set X}
    {l u : X → ℝ} (hl : ContinuousOn l (closure A)) (hu : ContinuousOn u (closure A))
    (hlt : ∀ x ∈ A, l x < u x) :
    closure {p : X × ℝ | p.1 ∈ A ∧ p.2 ∈ Ioo (l p.1) (u p.1)} =
      {p : X × ℝ | p.1 ∈ closure A ∧ p.2 ∈ Icc (l p.1) (u p.1)} := by
  let B := {p : X × ℝ | p.1 ∈ A ∧ p.2 ∈ Ioo (l p.1) (u p.1)}
  let C := {p : X × ℝ | p.1 ∈ closure A ∧ p.2 ∈ Icc (l p.1) (u p.1)}
  let D : Set (X × ℝ) := Prod.fst ⁻¹' closure A
  have hD : IsClosed D := isClosed_closure.preimage continuous_fst
  have hL : ContinuousOn (l ∘ Prod.fst) D := hl.comp continuous_fst.continuousOn (fun _ hx => hx)
  have hU : ContinuousOn (u ∘ Prod.fst) D := hu.comp continuous_fst.continuousOn (fun _ hx => hx)
  have hId : ContinuousOn (@Prod.snd X ℝ) D := continuous_snd.continuousOn
  have hC : IsClosed C := by
    convert (hD.isClosed_le hL hId).inter (hD.isClosed_le hId hU) using 1
    ext ⟨x, r⟩
    simp only [C, D, mem_inter_iff, mem_setOf_eq, mem_preimage, mem_Icc, Function.comp_apply]
    tauto
  have hSub : B ⊆ C := fun _ h => ⟨subset_closure h.1, h.2.1.le, h.2.2.le⟩
  apply subset_antisymm (closure_minimal hSub hC)
  rintro ⟨x, r⟩ ⟨hx, hr⟩
  have hr' : r ∈ segment ℝ (l x) (u x) := by
    rwa [segment_eq_Icc (hr.1.trans hr.2)]
  rw [segment_eq_image] at hr'
  obtain ⟨θ, hθ, rfl⟩ := hr'
  let φ (y : X) := (y, (1 - θ) • l y + θ • u y)
  have hφ : ContinuousOn φ (closure A) :=
    continuousOn_id.prodMk ((continuousOn_const.smul hl).add (continuousOn_const.smul hu))
  have hClosed : IsClosed (closure A ∩ φ ⁻¹' closure B) :=
    hφ.preimage_isClosed_of_isClosed isClosed_closure isClosed_closure
  have hA : A ⊆ closure A ∩ φ ⁻¹' closure B := by
    intro y hy
    refine ⟨subset_closure hy, ?_⟩
    have hVertical : MapsTo (fun t => (y, t)) (Ioo (l y) (u y)) B :=
      fun _ ht => ⟨hy, ht⟩
    apply hVertical.closure (continuous_const.prodMk continuous_id)
    rw [closure_Ioo (hlt y hy).ne, ← segment_eq_Icc (hlt y hy).le, segment_eq_image]
    exact ⟨θ, hθ, rfl⟩
  exact (closure_minimal hA hClosed hx).2

/-- The closed band description in the raw Euclidean encoding. -/
theorem closure_boundedBand_eq_closedBand {n : ℕ} {A : Set (Rn n)} {l u : Rn n → ℝ}
    (hl : ContinuousOn l (closure A)) (hu : ContinuousOn u (closure A))
    (hlt : ∀ x ∈ A, l x < u x) :
    closure (boundedBand A l u) = encodeSet (Rn n × ℝ)
      {p : Rn n × ℝ | p.1 ∈ closure A ∧ p.2 ∈ Icc (l p.1) (u p.1)} := by
  rw [boundedBand, closure_encodeSet_rn_prod_real]
  exact congrArg (encodeSet (Rn n × ℝ)) (closure_band_eq_closedBand hl hu hlt)

end LeanOMIN
