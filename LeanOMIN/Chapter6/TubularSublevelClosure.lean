import LeanOMIN.Chapter6.DefinableEuclideanDistance
import LeanOMIN.Chapter6.ManifoldTangentProjection

open Set Filter Function
open scoped Topology

namespace LeanOMIN.IsDefinableSmoothManifold

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

/-- The normal bundle is closed over points of the manifold. -/
theorem mem_manifoldNormalBundle_of_mem_closure
    (hM : IsDefinableSmoothManifold S k d A) (hk : 0 < k) {x v : Rn n} (hx : x ∈ A)
    (hv : (x, v) ∈ closure (manifoldNormalBundle A)) :
    (x, v) ∈ manifoldNormalBundle A := by
  obtain ⟨p, hp, hLim⟩ := mem_closure_iff_seq_limit.mp hv
  let B := A ×ˢ (univ : Set (Rn n))
  have hpB : ∀ᶠ i in atTop, p i ∈ B := .of_forall fun i => ⟨(hp i).1, mem_univ _⟩
  have hWithin : Tendsto p atTop (𝓝[B] (x, v)) := tendsto_nhdsWithin_iff.mpr ⟨hLim, hpB⟩
  have hCont := (hM.contDiffOn_manifoldTangentProjection (r := 0) hk).continuousOn
  have hProj : Tendsto (fun i => manifoldTangentProjection A (p i).1 (p i).2) atTop
      (𝓝 (manifoldTangentProjection A x v)) :=
    (hCont (x, v) ⟨hx, mem_univ _⟩).tendsto.comp hWithin
  have hZero (i : ℕ) : manifoldTangentProjection A (p i).1 (p i).2 = 0 :=
    (hM.manifoldTangentProjection_eq_zero_iff hk (hp i).1 (p i).2).mpr (hp i)
  exact (hM.manifoldTangentProjection_eq_zero_iff hk hx v).mp
    (tendsto_nhds_unique (hProj.congr hZero) tendsto_const_nhds)

/-- The closedness exercise in the proof of Coste 6.16. A normal sublevel
with bounded radius that goes to zero at the missing boundary has closed
image under normal addition after adjoining that boundary. -/
theorem isClosed_normalSublevelImage_union_missingBoundary
    (hM : IsDefinableSmoothManifold S k d A) (hk : 0 < k)
    {ε : Rn n → ℝ} (hε : ContinuousOn ε A) (hε_nonneg : ∀ x ∈ A, 0 ≤ ε x)
    (hε_bound : ∀ x ∈ A, ε x ≤ 1)
    (hε_boundary : (closure A \ A).Nonempty →
      ∀ x ∈ A, ε x ≤ euclideanDistanceTo (closure A \ A) x)
    {c : ℝ} (hc : 0 ≤ c) :
    IsClosed ((closure A \ A) ∪
      (fun p : Rn n × Rn n => p.1 + p.2) ''
        {p ∈ manifoldNormalBundle A | dotProduct p.2 p.2 ≤ c * ε p.1 ^ 2}) := by
  let B := closure A \ A
  let W := {p ∈ manifoldNormalBundle A | dotProduct p.2 p.2 ≤ c * ε p.1 ^ 2}
  let add := fun p : Rn n × Rn n => p.1 + p.2
  have hB : IsClosed B := by
    simpa only [B, coborder, compl_compl] using hM.isLocallyClosed.isOpen_coborder.isClosed_compl
  change IsClosed (B ∪ add '' W)
  apply closure_subset_iff_isClosed.mp
  intro y hy
  rw [closure_union, hB.closure_eq] at hy
  rcases hy with hy | hy
  · exact Or.inl hy
  obtain ⟨z, hz, hzLim⟩ := mem_closure_iff_seq_limit.mp hy
  choose p hp hAdd using hz
  have hBall (j : ℕ) : (p j).2 ∈ Metric.closedBall (0 : Rn n) (Real.sqrt c) := by
    have hεSq : ε (p j).1 ^ 2 ≤ 1 := by
      simpa only [one_pow] using (sq_le_sq₀ (hε_nonneg _ (hp j).1.1) zero_le_one).mpr
        (hε_bound _ (hp j).1.1)
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg c),
      Real.sq_sqrt hc]
    exact (norm_sq_le_dotProduct_self _).trans ((hp j).2.trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hεSq hc))
  obtain ⟨v, _, σ, hσ, hvLim⟩ := (isCompact_closedBall (0 : Rn n) (Real.sqrt c)).tendsto_subseq hBall
  let x := y - v
  have hXLim : Tendsto (fun j => (p (σ j)).1) atTop (𝓝 x) :=
    ((hzLim.comp hσ.tendsto_atTop).sub hvLim).congr fun j => by
      change z (σ j) - (p (σ j)).2 = (p (σ j)).1
      rw [← hAdd (σ j)]
      exact add_sub_cancel_right _ _
  have hxCl : x ∈ closure A :=
    mem_closure_of_tendsto hXLim (.of_forall fun j => (hp (σ j)).1.1)
  have hLenCont : Continuous (fun w : Rn n => dotProduct w w) :=
    (contDiff_dotProduct_self 0).continuous
  have hLenLim := hLenCont.continuousAt.tendsto.comp hvLim
  by_cases hx : x ∈ A
  · have hNormal : (x, v) ∈ manifoldNormalBundle A :=
      hM.mem_manifoldNormalBundle_of_mem_closure hk hx
        (mem_closure_of_tendsto (hXLim.prodMk_nhds hvLim) (.of_forall fun j => (hp (σ j)).1))
    have hεLim : Tendsto (fun j => ε (p (σ j)).1) atTop (𝓝 (ε x)) :=
      (hε x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hXLim, .of_forall fun j => (hp (σ j)).1.1⟩)
    have hLen : dotProduct v v ≤ c * ε x ^ 2 :=
      le_of_tendsto_of_tendsto hLenLim ((hεLim.pow 2).const_mul c)
        (.of_forall fun j => (hp (σ j)).2)
    exact Or.inr ⟨(x, v), ⟨hNormal, hLen⟩, sub_add_cancel y v⟩
  · have hxB : x ∈ B := ⟨hxCl, hx⟩
    have hDistLim : Tendsto (fun j => euclideanDistanceTo B (p (σ j)).1) atTop (𝓝 0) := by
      rw [← euclideanDistanceTo_eq_zero_of_mem hxB]
      exact (continuous_euclideanDistanceTo B).continuousAt.tendsto.comp hXLim
    have hεLim : Tendsto (fun j => ε (p (σ j)).1) atTop (𝓝 0) :=
      squeeze_zero (fun j => hε_nonneg _ (hp (σ j)).1.1)
        (fun j => hε_boundary ⟨x, hxB⟩ _ (hp (σ j)).1.1) hDistLim
    have hLen : dotProduct v v ≤ c * (0 : ℝ) ^ 2 :=
      le_of_tendsto_of_tendsto hLenLim ((hεLim.pow 2).const_mul c)
        (.of_forall fun j => (hp (σ j)).2)
    have hv : v = 0 := dotProduct_self_eq_zero.mp
      (le_antisymm (by simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using hLen)
        (dotProduct_self_nonnegative v))
    exact Or.inl (by simpa only [x, hv, sub_zero] using hxB)

/-- The closed sublevel expressed in the tubular coordinates of Coste
6.16. Taking `c = 1 / 2` gives the closed set used in the cutoff proof. -/
theorem isClosed_tubularSublevel_union_missingBoundary
    (hM : IsDefinableSmoothManifold S k d A) (hk : 0 < k)
    {ε : Rn n → ℝ} (hε : ContinuousOn ε A) (hε_pos : ∀ x ∈ A, 0 < ε x)
    (hε_bound : ∀ x ∈ A, ε x ≤ 1)
    (hε_boundary : (closure A \ A).Nonempty →
      ∀ x ∈ A, ε x ≤ euclideanDistanceTo (closure A \ A) x)
    {Ω : Set (Rn n)} {g : Rn n → Rn n × Rn n}
    (hMap : MapsTo g Ω (manifoldNormalTube A ε))
    (hBij : BijOn (fun p : Rn n × Rn n => p.1 + p.2) (manifoldNormalTube A ε) Ω)
    (hInv : InvOn g (fun p : Rn n × Rn n => p.1 + p.2) (manifoldNormalTube A ε) Ω)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    IsClosed ((closure A \ A) ∪
      {y ∈ Ω | dotProduct (g y).2 (g y).2 ≤ c * ε (g y).1 ^ 2}) := by
  let W := {p ∈ manifoldNormalBundle A | dotProduct p.2 p.2 ≤ c * ε p.1 ^ 2}
  have hSub : W ⊆ manifoldNormalTube A ε := by
    intro p hp
    have hPos := pow_pos (hε_pos _ hp.1.1) 2
    exact ⟨hp.1, hp.2.trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hc' hPos)⟩
  have hEq : (fun p : Rn n × Rn n => p.1 + p.2) '' W =
      {y ∈ Ω | dotProduct (g y).2 (g y).2 ≤ c * ε (g y).1 ^ 2} := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hBij.mapsTo (hSub hp), by rw [hInv.1 (hSub hp)]; exact hp.2⟩
    · rintro ⟨hy, hLen⟩
      exact ⟨g y, ⟨(hMap hy).1, hLen⟩, hInv.2 hy⟩
  rw [← hEq]
  exact hM.isClosed_normalSublevelImage_union_missingBoundary hk hε
    (fun x hx => (hε_pos x hx).le) hε_bound hε_boundary hc

end LeanOMIN.IsDefinableSmoothManifold
