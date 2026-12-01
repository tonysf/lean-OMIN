import LeanOMIN.Chapter6.ManifoldTubularNeighborhood
import LeanOMIN.Chapter6.NormalAdditionC1

open Set Function Filter
open scoped Topology

namespace LeanOMIN.NormalAdditionC1

/-- Even a closed definable `C^1` manifold may have no Euclidean normal
tube of any continuous positive radius on which normal addition is
injective. -/
theorem exists_closed_manifold_without_injective_normalTube (S : OMinStructure) :
    ∃ A : Set (Rn 2), IsClosed A ∧ IsDefinableSmoothManifold S 1 1 A ∧
      ∀ ε : Rn 2 → ℝ, (∀ x ∈ A, 0 < ε x) → ContinuousOn ε A →
        ¬ InjOn (fun p : Rn 2 × Rn 2 => p.1 + p.2) (manifoldNormalTube A ε) := by
  obtain ⟨A, T, _, hClosed, hZero, hFail⟩ :=
    exists_closed_graph_no_injective_zero_section_neighborhood S
  have hNormal : manifoldNormalBundle A = T.normalBundle := by
    ext p
    constructor
    · intro hp
      refine ⟨hp.1, fun w hw => hp.2 w ⟨hp.1, ?_⟩⟩
      exact (T.mem_tangentSpace_iff_mem_closure_scaledSecants (by decide) hp.1).mp hw
    · intro hp
      refine ⟨hp.1, fun w hw => hp.2 w ?_⟩
      exact (T.mem_tangentSpace_iff_mem_closure_scaledSecants (by decide) hp.1).mpr hw.2
  refine ⟨A, hClosed, IsDefinableSmoothManifold.of_chart T, fun ε hεPos hε hInj => ?_⟩
  let B := A ×ˢ (univ : Set (Rn 2))
  let p₀ : Rn 2 × Rn 2 := (0, 0)
  let len (p : Rn 2 × Rn 2) := dotProduct p.2 p.2
  let radiusSq (p : Rn 2 × Rn 2) := ε p.1 ^ 2
  have hLen : Continuous len := (contDiff_dotProduct_self 0).continuous.comp continuous_snd
  have hRadius : ContinuousOn radiusSq B :=
    (hε.comp continuous_fst.continuousOn (fun _ hp => hp.1)).pow 2
  have hP₀ : p₀ ∈ B := ⟨hZero, mem_univ _⟩
  have hLt : len p₀ < radiusSq p₀ := by
    simpa only [len, p₀, radiusSq, zero_dotProduct] using pow_pos (hεPos 0 hZero) 2
  have hNear : ∀ᶠ p in 𝓝[B] p₀, len p < radiusSq p :=
    hLen.continuousAt.continuousWithinAt.tendsto.eventually_lt (hRadius p₀ hP₀).tendsto hLt
  let W := {p | p ∈ B → len p < radiusSq p}
  have hW : W ∈ 𝓝 p₀ := eventually_nhdsWithin_iff.mp hNear
  apply hFail W hW (hInj.mono ?_)
  intro p hp
  have hpNormal : p ∈ manifoldNormalBundle A := hNormal.symm ▸ hp.1
  exact ⟨hpNormal, hp.2 ⟨hpNormal.1, mem_univ _⟩⟩

end LeanOMIN.NormalAdditionC1
