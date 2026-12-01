import LeanOMIN.Chapter6.TangentSecants
import LeanOMIN.Chapter6.DefinableTangents
import LeanOMIN.Chapter6.ClosedDefinableEmbedding
import LeanOMIN.Ominimal.Topology

open Set Function Filter
open scoped Topology

namespace LeanOMIN

/-- A definable embedded manifold with local free-coordinate charts. -/
structure IsDefinableSmoothManifold (S : OMinStructure) (k d : ℕ) {n : ℕ}
    (A : Set (Rn n)) : Prop where
  definable_carrier : S.Definable A
  local_chart : ∀ x ∈ A, ∃ U : Set (Rn n), x ∈ U ∧ IsOpen U ∧
    Nonempty (SmoothCellChart S k d (A ∩ U))

namespace IsDefinableSmoothManifold

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

theorem of_chart (T : SmoothCellChart S k d A) : IsDefinableSmoothManifold S k d A := by
  refine ⟨?_, fun _ _ => ⟨univ, mem_univ _, isOpen_univ, ?_⟩⟩
  · rw [← T.bijOn_param.image_eq]
    exact S.definable_image T.definable_param
  · rw [inter_univ]
    exact ⟨T⟩

theorem isLocallyClosed (hA : IsDefinableSmoothManifold S k d A) : IsLocallyClosed A := by
  apply ((isLocallyClosed_tfae A).out 0 3).mpr
  intro x hx
  obtain ⟨U, hxU, hU, ⟨T⟩⟩ := hA.local_chart x hx
  have hLocal := ((isLocallyClosed_tfae (A ∩ U)).out 0 3).mp T.isLocallyClosed_carrier
  obtain ⟨V, hxV, hV, hSub⟩ := hLocal x ⟨hx, hxU⟩
  refine ⟨U ∩ V, ⟨hxU, hxV⟩, hU.inter hV, ?_⟩
  rintro y ⟨⟨hyU, hyV⟩, hyCl⟩
  have hFreq := (mem_closure_iff_frequently.mp hyCl).and_eventually (hU.mem_nhds hyU)
  exact (hSub ⟨hyV, hFreq.mem_closure⟩).1

end IsDefinableSmoothManifold

/-- The tangent bundle specified intrinsically by diagonal limits of scaled secants. -/
def manifoldTangentBundle {n : ℕ} (A : Set (Rn n)) : Set (Rn n × Rn n) :=
  {p | p.1 ∈ A ∧ ((p.1, p.1), p.2) ∈ closure (scaledSecants A)}

/-- The Euclidean normal bundle specified by orthogonality to the tangent bundle. -/
def manifoldNormalBundle {n : ℕ} (A : Set (Rn n)) : Set (Rn n × Rn n) :=
  {p | p.1 ∈ A ∧ ∀ w, (p.1, w) ∈ manifoldTangentBundle A → dotProduct p.2 w = 0}

theorem mem_closure_scaledSecants_inter_iff {n : ℕ} {A U : Set (Rn n)}
    {x v : Rn n} (hU : IsOpen U) (hx : x ∈ U) :
    ((x, x), v) ∈ closure (scaledSecants (A ∩ U)) ↔ ((x, x), v) ∈ closure (scaledSecants A) := by
  constructor
  · apply closure_mono
    rintro p ⟨hx, hy, hv⟩
    exact ⟨hx.1, hy.1, hv⟩
  · intro h
    have hNear : ∀ᶠ p in 𝓝 ((x, x), v),
        p.1.1 ∈ U ∧ p.1.2 ∈ U := by
      have hN : ∀ᶠ p in 𝓝 ((x, x), v), p ∈ (U ×ˢ U) ×ˢ (univ : Set (Rn n)) :=
        ((hU.prod hU).prod isOpen_univ).mem_nhds ⟨⟨hx, hx⟩, mem_univ _⟩
      exact hN.mono fun _ hp => hp.1
    apply (mem_closure_iff_frequently.mpr _)
    exact ((mem_closure_iff_frequently.mp h).and_eventually hNear).mono fun _ hp =>
      ⟨⟨hp.1.1, hp.2.1⟩, ⟨hp.1.2.1, hp.2.2⟩, hp.1.2.2⟩

namespace SmoothCellChart

theorem mem_manifoldTangentBundle_iff {S : OMinStructure} {k d n : ℕ}
    {A U : Set (Rn n)} (T : SmoothCellChart S k d (A ∩ U)) (hk : 0 < k) (hU : IsOpen U)
    {x v : Rn n} (hx : x ∈ A ∩ U) :
    (x, v) ∈ manifoldTangentBundle A ↔ v ∈ T.tangentSpace x := by
  change (x ∈ A ∧ ((x, x), v) ∈ closure (scaledSecants A)) ↔ _
  rw [← mem_closure_scaledSecants_inter_iff hU hx.2, ← T.mem_tangentSpace_iff_mem_closure_scaledSecants hk hx]
  exact and_iff_right hx.1

theorem manifoldNormalBundle_inter_eq {S : OMinStructure} {k d n : ℕ}
    {A U : Set (Rn n)} (T : SmoothCellChart S k d (A ∩ U)) (hk : 0 < k) (hU : IsOpen U) :
    manifoldNormalBundle A ∩ (U ×ˢ (univ : Set (Rn n))) = T.normalBundle := by
  ext p
  constructor
  · rintro ⟨⟨hA, hNormal⟩, hU', _⟩
    exact ⟨⟨hA, hU'⟩, fun w hw => hNormal w ((T.mem_manifoldTangentBundle_iff hk hU ⟨hA, hU'⟩).2 hw)⟩
  · rintro ⟨h, hNormal⟩
    exact ⟨⟨h.1, fun w hw => hNormal w ((T.mem_manifoldTangentBundle_iff hk hU h).1 hw)⟩, h.2, mem_univ _⟩

end SmoothCellChart

namespace OMinStructure

/-- The scaled secants of a definable set form a definable relation. -/
theorem definable_scaledSecants (S : OMinStructure) {n : ℕ} {A : Set (Rn n)} (hA : S.Definable A) :
    DefinableSetOf S.Definable (scaledSecants A) := by
  let X := (Rn n × Rn n) × Rn n
  let P := X × ℝ
  let D := (univ : Set P)
  have hD : DefinableSetOf S.Definable D := S.definable_univ
  have hx : S.DefinableMap D (fun p => p.1.1.1) :=
    S.definableMap_coordinateEmbedding
      ((Fin.castAddEmb n).trans ((Fin.castAddEmb n).trans (Fin.castAddEmb 1))) hD
  have hy : S.DefinableMap D (fun p => p.1.1.2) :=
    S.definableMap_coordinateEmbedding
      ((Fin.natAddEmb n).trans ((Fin.castAddEmb n).trans (Fin.castAddEmb 1))) hD
  have hv : S.DefinableMap D (fun p => p.1.2) :=
    S.definableMap_coordinateEmbedding ((Fin.natAddEmb (n + n)).trans (Fin.castAddEmb 1)) hD
  have hC : S.DefinableMap D Prod.snd := S.definableCoordinateEval (Fin.last (n + n + n))
  have hScaled : S.DefinableMap D (fun p => p.2 • (p.1.1.1 - p.1.1.2)) := by
    apply definableMap_of_coordinateRn hD
    intro i
    exact definableMap_mul hC (definableMap_sub (S.definableMap_coordinate hx i) (S.definableMap_coordinate hy i))
  have hEq := S.definable_eq_of_definableMaps (definableMap_dist hv hScaled)
    (S.definable_const D (0 : ℝ) hD)
  let Q (p : X) (c : ℝ) := p.1.1 ∈ A ∧ p.1.2 ∈ A ∧ p.2 = c • (p.1.1 - p.1.2)
  have hQ : DefinableSetOf S.Definable {p : P | Q p.1 p.2} := by
    simpa only [Q, D, mem_univ, true_and, dist_eq_zero] using
      S.definable_inter (S.definable_preimageOn hx hA) (S.definable_inter (S.definable_preimageOn hy hA) hEq)
  have hP := S.definable_existsLast (P := Q) hQ
  have he : scaledSecants A = {p : X | ∃ c, Q p c} := by
    ext p
    constructor
    · rintro ⟨hx, hy, c, hc⟩
      exact ⟨c, hx, hy, hc⟩
    · rintro ⟨c, hx, hy, hc⟩
      exact ⟨hx, hy, c, hc⟩
  rwa [he]

private theorem definableClosure_triple (S : OMinStructure) {n : ℕ}
    {A : Set ((Rn n × Rn n) × Rn n)} (hA : DefinableSetOf S.Definable A) :
    DefinableSetOf S.Definable (closure A) := by
  let X := (Rn n × Rn n) × Rn n
  let e : X ≃ₜ Rn (n + n + n) :=
    ((Fin.appendHomeomorph (X := ℝ) n n).prodCongr (Homeomorph.refl (Rn n))).trans
      (Fin.appendHomeomorph (X := ℝ) (n + n) n)
  have he : (e : X → Rn (n + n + n)) = RnEncoding.equiv (α := X) := by
    funext p
    change Fin.append (Fin.append p.1.1 p.1.2) p.2 =
      (splitAtEquiv (n + n) n).symm ((splitAtEquiv n n).symm p.1, p.2)
    rw [splitAtEquiv_symm_apply, splitAtEquiv_symm_apply]
  have hEncode (B : Set X) : encodeSet X B = e '' B := by
    rw [he, Equiv.image_eq_preimage_symm]
    rfl
  change S.Definable (encodeSet X (closure A))
  rw [hEncode, e.image_closure, ← hEncode A]
  exact S.definableClosure hA

/-- Diagonal secant limits give a definable tangent bundle. -/
theorem definable_manifoldTangentBundle (S : OMinStructure) {n : ℕ} {A : Set (Rn n)}
    (hA : S.Definable A) : DefinableSetOf S.Definable (manifoldTangentBundle A) := by
  let U := A ×ˢ (univ : Set (Rn n))
  have hU : DefinableSetOf S.Definable U := S.definable_prod hA S.definable_univ
  have hx : S.DefinableMap U Prod.fst := S.definableMap_coordinateEmbedding (Fin.castAddEmb n) hU
  have hv : S.DefinableMap U Prod.snd := S.definableMap_coordinateEmbedding (Fin.natAddEmb n) hU
  have hCl := definableClosure_triple S (S.definable_scaledSecants hA)
  simpa only [manifoldTangentBundle, U, mem_prod, mem_univ, and_true] using
    S.definable_preimageOn (S.definableMap_prodMk (S.definableMap_prodMk hx hx) hv) hCl

/-- Orthogonality to the definable tangent bundle gives a definable normal bundle. -/
theorem definable_manifoldNormalBundle (S : OMinStructure) {n : ℕ} {A : Set (Rn n)}
    (hA : S.Definable A) : DefinableSetOf S.Definable (manifoldNormalBundle A) := by
  let P := Rn n × Rn n
  let U := (univ : Set (P × Rn n))
  let Bad (p : P) (w : Rn n) := (p.1, w) ∈ manifoldTangentBundle A ∧ dotProduct p.2 w ≠ (0 : ℝ)
  have hU : DefinableSetOf S.Definable U := S.definable_univ
  have hx : S.DefinableMap U (fun p => p.1.1) :=
    S.definableMap_coordinateEmbedding ((Fin.castAddEmb n).trans (Fin.castAddEmb n)) hU
  have hv : S.DefinableMap U (fun p => p.1.2) :=
    S.definableMap_coordinateEmbedding ((Fin.natAddEmb n).trans (Fin.castAddEmb n)) hU
  have hw : S.DefinableMap U Prod.snd := S.definableMap_coordinateEmbedding (Fin.natAddEmb (n + n)) hU
  have hT := S.definable_preimageOn (S.definableMap_prodMk hx hw) (S.definable_manifoldTangentBundle hA)
  have hDot := definableMap_dotProduct hU hv hw
  have hZero := S.definable_const U (0 : ℝ) hU
  have hBad : DefinableSetOf S.Definable {p : P × Rn n | Bad p.1 p.2} := by
    simpa only [Bad, U, mem_univ, true_and] using
      S.definable_inter hT (S.definable_compl (S.definable_eq_of_definableMaps hDot hZero))
  have hExists := S.definable_existsLast (P := Bad) hBad
  have hCarrier : DefinableSetOf S.Definable (A ×ˢ (univ : Set (Rn n))) := S.definable_prod hA S.definable_univ
  have he : manifoldNormalBundle A = (A ×ˢ (univ : Set (Rn n))) ∩ {p | ∃ w, Bad p w}ᶜ := by
    ext p
    change (p.1 ∈ A ∧ ∀ w, (p.1, w) ∈ manifoldTangentBundle A → dotProduct p.2 w = 0) ↔
      (p.1 ∈ A ∧ True) ∧ ¬ ∃ w, (p.1, w) ∈ manifoldTangentBundle A ∧ dotProduct p.2 w ≠ 0
    simp only [and_true, not_exists, not_and, not_not]
  rw [he]
  exact S.definable_inter hCarrier (S.definable_compl hExists)

end OMinStructure

end LeanOMIN
