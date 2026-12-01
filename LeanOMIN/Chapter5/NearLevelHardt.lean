import LeanOMIN.Chapter5.ScalarMapHardt
import LeanOMIN.Chapter5.LineTypes

open Set Function

namespace LeanOMIN

/-- Immediately to the right of any level, one piece of a finite definable
partition contains the whole open interval. -/
theorem IsDefinableLinePartition.exists_rightInterval {S : OMinStructure} {P : Set (Set ℝ)}
    (hP : IsDefinableLinePartition S univ P) (a : ℝ) :
    ∃ C ∈ P, ∃ b > a, Ioo a b ⊆ C := by
  let E := ⋃ C ∈ P, frontier C
  have hE : E.Finite := hP.finite.biUnion fun C hC => S.finiteFrontierReal (hP.definable C hC)
  obtain ⟨l, b, hab, hAvoid⟩ := exists_Ioo_disjoint_sdiff_singleton_of_finite hE a
  obtain ⟨z, hza, hzb⟩ := exists_between hab.2
  have hz : z ∈ ⋃₀ P := hP.cover.symm ▸ mem_univ z
  obtain ⟨C, hC, hzC⟩ := hz
  have hDis : Disjoint (Ioo a b) (frontier C) := by
    apply disjoint_left.mpr
    intro x hx hFront
    exact disjoint_left.mp hAvoid ⟨hab.1.trans hx.1, hx.2⟩
      ⟨mem_iUnion₂.mpr ⟨C, hC, hFront⟩, fun he => hx.1.ne' (mem_singleton_iff.mp he)⟩
  refine ⟨C, hC, b, hab.2, ?_⟩
  exact (Ioo_subset_or_subset_compl_of_disjoint_frontier hDis).resolve_right (fun h => h ⟨hza, hzb⟩ hzC)

private def attachParameterAt (S : OMinStructure) {n : ℕ} {F : Set (Rn n)}
    (hF : S.Definable F) (r : ℝ) : DefinableHomeomorph S F (({r} : Set ℝ) ×ˢ F) := by
  let U := ({r} : Set ℝ) ×ˢ F
  have hF' : DefinableSetOf S.Definable F := hF
  have hR : DefinableSetOf S.Definable ({r} : Set ℝ) := by simpa only [Icc_self] using S.definableIcc r r
  have hU : DefinableSetOf S.Definable U := S.definable_prod hR hF
  have hId : S.DefinableMap F (id : Rn n → Rn n) := S.definableMap_coordinateEmbedding (Embedding.refl _) hF
  refine ⟨fun x => (r, x), Prod.snd, fun _ hx => ⟨mem_singleton _, hx⟩, fun _ hx => hx.2,
    ⟨fun _ _ => rfl, fun p hp => Prod.ext (mem_singleton_iff.mp hp.1).symm rfl⟩,
    S.definableMap_prodMk (S.definable_const F r hF') hId,
    S.definable_restrict (subset_univ U) hU (S.definableMap_prod_snd ℝ (Rn n)),
    (continuous_const.prodMk continuous_id).continuousOn, continuous_snd.continuousOn⟩

/-- The levels just above a reference threshold have a product trivialization
with the top level, and the trivialization fixes that reference fiber. -/
theorem OMinStructure.exists_hardt_nearLevel (S : OMinStructure) {n : ℕ} {A : Set (Rn n)}
    (hA : S.Definable A) {f : Rn n → ℝ} (hf : S.DefinableMap A f) (hfc : ContinuousOn f A)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Ioo a (a + ε), let F := {x ∈ A | f x = r}
      ∃ e : DefinableHomeomorph S (Ioc a r ×ˢ F) {x ∈ A | f x ∈ Ioc a r},
        (∀ p ∈ Ioc a r ×ˢ F, f (e.forward p) = p.1) ∧ ∀ x ∈ F, e.forward (r, x) = x := by
  obtain ⟨P, hP, hEach⟩ := S.exists_scalarMapHardtTrivialization hA hf hfc [] (by simp)
  obtain ⟨C, hC, b, hab, hSub⟩ := hP.exists_rightInterval a
  obtain ⟨r, hr, hR⟩ := exists_between (lt_min hab (lt_add_of_pos_right a hε))
  have hrb : r < b := hR.trans_le (min_le_left _ _)
  have hrC : r ∈ C := hSub ⟨hr, hrb⟩
  obtain ⟨c, _, e, hLevel, _⟩ := hEach C hC
  let G := {x ∈ A | f x = c}
  let F := {x ∈ A | f x = r}
  have hG : S.Definable G := S.definable_eq_of_definableMaps hf (S.definable_const A c hA)
  have hF : S.Definable F := S.definable_eq_of_definableMaps hf (S.definable_const A r hA)
  have hRDef : DefinableSetOf S.Definable ({r} : Set ℝ) := by simpa only [Icc_self] using S.definableIcc r r
  have hRSub : ({r} : Set ℝ) ⊆ C := singleton_subset_iff.mpr hrC
  let er : DefinableHomeomorph S (({r} : Set ℝ) ×ˢ G) F := e.restrict (fun _ hp => ⟨hRSub hp.1, hp.2⟩)
    (fun _ hx => ⟨hx.1, hx.2.symm ▸ hrC⟩) (S.definable_prod hRDef hG) hF (fun p hp => by
      change (e.forward p ∈ A ∧ f (e.forward p) = r) ↔ p.1 ∈ {r} ∧ p.2 ∈ G
      rw [hLevel p hp, mem_singleton_iff]
      exact ⟨fun h => ⟨h.2, hp.2⟩, fun h => ⟨(e.maps_forward hp).1, h.1⟩⟩)
  let E := (attachParameterAt S hG r).trans er
  let J := Ioc a r
  have hJ : DefinableSetOf S.Definable J := by
    have ha : DefinableSetOf S.Definable ({a} : Set ℝ) := by simpa only [Icc_self] using S.definableIcc a a
    change DefinableSetOf S.Definable (Ioc a r)
    rw [← Icc_diff_left, diff_eq]
    exact S.definable_inter (S.definableIcc a r) (S.definable_compl ha)
  have hJC : J ⊆ C := fun _ h => hSub ⟨h.1, h.2.trans_lt hrb⟩
  let eJ : DefinableHomeomorph S (J ×ˢ G) {x ∈ A | f x ∈ J} := e.restrict
    (fun _ hp => ⟨hJC hp.1, hp.2⟩) (fun _ hz => ⟨hz.1, hJC hz.2⟩)
    (S.definable_prod hJ hG) (S.definable_preimageOn hf hJ) (fun p hp => by
      change e.forward p ∈ A ∧ f (e.forward p) ∈ J ↔ p.1 ∈ J ∧ p.2 ∈ G
      rw [hLevel p hp]
      exact ⟨fun h => ⟨h.2, hp.2⟩, fun h => ⟨(e.maps_forward hp).1, h.1⟩⟩)
  let L := (DefinableHomeomorph.refl hJ).prod E.symm
  let H := L.trans eJ
  refine ⟨r, ⟨hr, hR.trans_le (min_le_right _ _)⟩, H, ?_, ?_⟩
  · intro p hp
    have hpp := L.maps_forward hp
    exact hLevel (L.forward p) ⟨hJC hpp.1, hpp.2⟩
  · intro x hx
    exact E.invOn.2 hx

end LeanOMIN
