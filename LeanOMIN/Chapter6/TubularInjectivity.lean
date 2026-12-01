import LeanOMIN.Chapter6.NormalAddition
import LeanOMIN.Ominimal.Topology

open Set Function

namespace LeanOMIN

private def shorterCollision {n : ℕ} (B : Set (Rn n × Rn n)) (p q : Rn n × Rn n) : Prop :=
  q ∈ B ∧ ‖q.2‖ ≤ ‖p.2‖ ∧ p.1 + p.2 = q.1 + q.2 ∧ p ≠ q

private def noShorterCollision {n : ℕ} (B : Set (Rn n × Rn n)) : Set (Rn n × Rn n) :=
  {p | ¬ ∃ q, shorterCollision B p q}

private theorem definable_noShorterCollision (S : OMinStructure) {n : ℕ}
    {B : Set (Rn n × Rn n)} (hB : DefinableSetOf S.Definable B) :
    DefinableSetOf S.Definable (noShorterCollision B) := by
  let P := Rn n × Rn n
  let U : Set (P × P) := univ
  have hU : DefinableSetOf S.Definable U := S.definable_univ
  let pBlock : Fin (n + n) ↪ Fin ((n + n) + (n + n)) := Fin.castAddEmb (n + n)
  let qBlock : Fin (n + n) ↪ Fin ((n + n) + (n + n)) := Fin.natAddEmb (n + n)
  have hp₁ : S.DefinableMap U (fun z => z.1.1) :=
    S.definableMap_coordinateEmbedding ((Fin.castAddEmb n).trans pBlock) hU
  have hp₂ : S.DefinableMap U (fun z => z.1.2) :=
    S.definableMap_coordinateEmbedding ((Fin.natAddEmb n).trans pBlock) hU
  have hq₁ : S.DefinableMap U (fun z => z.2.1) :=
    S.definableMap_coordinateEmbedding ((Fin.castAddEmb n).trans qBlock) hU
  have hq₂ : S.DefinableMap U (fun z => z.2.2) :=
    S.definableMap_coordinateEmbedding ((Fin.natAddEmb n).trans qBlock) hU
  have hq := S.definable_preimageOn (S.definableMap_prodMk hq₁ hq₂) hB
  have h0 := S.definable_const U (0 : Rn n) hU
  have hpNorm : S.DefinableMap U (fun z => ‖z.1.2‖) := by
    simpa only [dist_zero_right] using OMinStructure.definableMap_dist hp₂ h0
  have hqNorm : S.DefinableMap U (fun z => ‖z.2.2‖) := by
    simpa only [dist_zero_right] using OMinStructure.definableMap_dist hq₂ h0
  have hLe := S.definable_compl (S.definable_lt_of_definableMaps hpNorm hqNorm)
  have hpSum : S.DefinableMap U (fun z => z.1.1 + z.1.2) := by
    apply OMinStructure.definableMap_of_coordinateRn hU
    intro i
    exact OMinStructure.definableMap_add (S.definableMap_coordinate hp₁ i) (S.definableMap_coordinate hp₂ i)
  have hqSum : S.DefinableMap U (fun z => z.2.1 + z.2.2) := by
    apply OMinStructure.definableMap_of_coordinateRn hU
    intro i
    exact OMinStructure.definableMap_add (S.definableMap_coordinate hq₁ i) (S.definableMap_coordinate hq₂ i)
  have hZero := S.definable_const U (0 : ℝ) hU
  have hEq := S.definable_eq_of_definableMaps (OMinStructure.definableMap_dist hpSum hqSum) hZero
  have h₁ := S.definable_eq_of_definableMaps (OMinStructure.definableMap_dist hp₁ hq₁) hZero
  have h₂ := S.definable_eq_of_definableMaps (OMinStructure.definableMap_dist hp₂ hq₂) hZero
  have hNe := S.definable_compl (S.definable_inter h₁ h₂)
  have hCollision : DefinableSetOf S.Definable {z : P × P | shorterCollision B z.1 z.2} := by
    change S.Definable (encodeSet (P × P) {z | shorterCollision B z.1 z.2})
    convert S.definable_inter hq (S.definable_inter hLe (S.definable_inter hEq hNe)) using 1
    ext z
    simp only [encodeSet, shorterCollision, U, mem_univ, true_and, mem_preimage, mem_setOf_eq,
      mem_inter_iff, mem_compl_iff, not_lt, dist_eq_zero]
    constructor
    · rintro ⟨hb, hl, hSum, hn⟩
      exact ⟨hb, hl, hSum, fun ⟨h₁, h₂⟩ => hn (Prod.ext h₁ h₂)⟩
    · rintro ⟨hb, hl, hSum, hn⟩
      exact ⟨hb, hl, hSum, fun he => hn ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩⟩
  exact S.definable_compl (S.definable_existsLast (P := shorterCollision B) hCollision)

private theorem definableInterior_pair (S : OMinStructure) {n : ℕ}
    {B : Set (Rn n × Rn n)} (hB : DefinableSetOf S.Definable B) :
    DefinableSetOf S.Definable (interior B) := by
  let e := Fin.appendHomeomorph (X := ℝ) n n
  have he : (e : Rn n × Rn n → Rn (n + n)) = RnEncoding.equiv (α := Rn n × Rn n) := by
    funext p
    exact (splitAtEquiv_symm_apply p.1 p.2).symm
  have hEncode (P : Set (Rn n × Rn n)) : encodeSet (Rn n × Rn n) P = e '' P := by
    rw [he, Equiv.image_eq_preimage_symm]
    rfl
  change S.Definable (encodeSet (Rn n × Rn n) (interior B))
  rw [hEncode (interior B), e.image_interior, ← hEncode B]
  exact S.definableInterior hB

private theorem noShorterCollision_of_mem_small_ball {n : ℕ}
    {B : Set (Rn n × Rn n)} {x : Rn n} {ε : ℝ} (hε : 0 < ε)
    (hInj : InjOn (fun p : Rn n × Rn n => p.1 + p.2) (B ∩ Metric.ball (x, 0) ε))
    {p : Rn n × Rn n} (hp : p ∈ B) (hNear : p ∈ Metric.ball (x, 0) (ε / 4)) :
    p ∈ noShorterCollision B := by
  rintro ⟨q, hq, hNormq, hSum, hNe⟩
  have hpClose : dist p.1 x < ε / 4 ∧ ‖p.2‖ < ε / 4 := by
    simpa only [Metric.mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff] using hNear
  have hDiff : q.1 - p.1 = p.2 - q.2 := by
    calc
      q.1 - p.1 = q.1 + q.2 - (p.1 + q.2) := by abel
      _ = p.1 + p.2 - (p.1 + q.2) := by rw [hSum]
      _ = p.2 - q.2 := by abel
  have hD : dist q.1 p.1 ≤ ‖p.2‖ + ‖q.2‖ := by
    rw [dist_eq_norm, hDiff]
    exact norm_sub_le _ _
  have hqClose : dist q.1 x < ε := by
    have h := dist_triangle q.1 p.1 x
    linarith [hpClose.1, hpClose.2]
  have hqBall : q ∈ Metric.ball (x, 0) ε := by
    simpa only [Metric.mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff] using
      And.intro hqClose (show ‖q.2‖ < ε by linarith [hpClose.2])
  have hpBall : p ∈ Metric.ball (x, 0) ε := Metric.ball_subset_ball (by linarith) hNear
  exact hNe (hInj ⟨hp, hpBall⟩ ⟨hq, hqBall⟩ hSum)

/-- Local injectivity of addition along the zero section gives a globally
injective definable relatively open neighborhood of that section. -/
theorem OMinStructure.exists_definable_open_normalAddition_injOn (S : OMinStructure)
    {n : ℕ} {A : Set (Rn n)} {B : Set (Rn n × Rn n)}
    (hB : DefinableSetOf S.Definable B) (hZero : ∀ x ∈ A, (x, 0) ∈ B)
    (hLocal : ∀ x ∈ A, ∃ ε > 0,
      InjOn (fun p : Rn n × Rn n => p.1 + p.2) (B ∩ Metric.ball (x, 0) ε)) :
    ∃ W : Set (Rn n × Rn n), DefinableSetOf S.Definable W ∧ IsOpen W ∧
      (∀ x ∈ A, (x, 0) ∈ B ∩ W) ∧ InjOn (fun p : Rn n × Rn n => p.1 + p.2) (B ∩ W) := by
  let W := interior (noShorterCollision B ∪ Bᶜ)
  have hW : DefinableSetOf S.Definable W :=
    definableInterior_pair S (S.definable_union (definable_noShorterCollision S hB) (S.definable_compl hB))
  refine ⟨W, hW, isOpen_interior, ?_, ?_⟩
  · intro x hx
    obtain ⟨ε, hε, hInj⟩ := hLocal x hx
    refine ⟨hZero x hx, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨ε / 4, by positivity, ?_⟩)⟩
    intro p hp
    by_cases h : p ∈ B
    · exact Or.inl (noShorterCollision_of_mem_small_ball hε hInj h hp)
    · exact Or.inr h
  · intro p hp q hq hSum
    have hP : p ∈ noShorterCollision B := (interior_subset hp.2).resolve_right (fun h => h hp.1)
    have hQ : q ∈ noShorterCollision B := (interior_subset hq.2).resolve_right (fun h => h hq.1)
    by_contra hNe
    rcases le_total ‖q.2‖ ‖p.2‖ with h | h
    · exact hP ⟨q, hq.1, h, hSum, hNe⟩
    · exact hQ ⟨p, hp.1, h, hSum.symm, fun hEq => hNe hEq.symm⟩

/-- Normal addition is globally injective on a definable relatively open
normal-bundle neighborhood of the zero section. -/
theorem SmoothCellChart.exists_definable_open_normalTube_injOn {S : OMinStructure}
    {k d n : ℕ} {A : Set (Rn n)} (T : SmoothCellChart S k d A) (hk : 1 < k) :
    ∃ W : Set (Rn n × Rn n), DefinableSetOf S.Definable W ∧ IsOpen W ∧
      (∀ x ∈ A, (x, 0) ∈ T.normalBundle ∩ W) ∧
      InjOn (fun p : Rn n × Rn n => p.1 + p.2) (T.normalBundle ∩ W) :=
  S.exists_definable_open_normalAddition_injOn (T.definable_normalBundle (by omega))
    (fun _ hx => ⟨hx, fun _ _ => by simp⟩) (fun _ hx => T.exists_injOn_normalAddition_ball hk hx)

end LeanOMIN
