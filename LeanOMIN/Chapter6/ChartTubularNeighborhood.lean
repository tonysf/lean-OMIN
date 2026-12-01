import LeanOMIN.Chapter6.ClosedDefinableEmbedding
import LeanOMIN.Chapter6.SmoothTubularRadius

open Set Function

namespace LeanOMIN.SmoothCellChart

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

/-- Every free-coordinate chart of order `k ≥ 2` has a tubular neighborhood
with a positive definable `C^k` Euclidean radius and a `C^(k-1)` inverse. -/
theorem exists_definable_euclidean_tubularNeighborhood (T : SmoothCellChart S k d A)
    (hk : 1 < k) :
    ∃ ε : Rn n → ℝ, S.DefinableMap A ε ∧ ContDiffOn ℝ k (ε ∘ T.param) T.domain ∧
      (∀ x ∈ A, 0 < ε x) ∧
      ∃ Ω : Set (Rn n), S.Definable Ω ∧ IsOpen Ω ∧ A ⊆ Ω ∧
        ∃ g : Rn n → Rn n × Rn n, S.DefinableMap Ω g ∧ ContDiffOn ℝ (k - 1 : ℕ) g Ω ∧
          MapsTo g Ω (T.normalEuclideanTube ε) ∧
          BijOn (fun p : Rn n × Rn n => p.1 + p.2) (T.normalEuclideanTube ε) Ω ∧
          InvOn g (fun p : Rn n × Rn n => p.1 + p.2) (T.normalEuclideanTube ε) Ω := by
  obtain ⟨E⟩ := S.exists_smoothExhaustion_of_isLocallyClosed k T.definable_domain T.isOpen_domain.isLocallyClosed
  exact T.exists_definable_tubularNeighborhood_with_smooth_radius E (r := k - 1) (by omega) (by omega)

/-- Projection to the base of a normal tube gives a smooth definable
retraction with normal displacement and definable squared displacement. -/
theorem exists_definable_tubularRetraction (T : SmoothCellChart S k d A) (hk : 1 < k) :
    ∃ Ω : Set (Rn n), S.Definable Ω ∧ IsOpen Ω ∧ A ⊆ Ω ∧
      ∃ p : Rn n → Rn n, S.DefinableMap Ω p ∧ ContDiffOn ℝ (k - 1 : ℕ) p Ω ∧
        MapsTo p Ω A ∧ EqOn p id A ∧
        (∀ x ∈ Ω, (p x, x - p x) ∈ T.normalBundle) ∧
        ∃ ρ : Rn n → ℝ, S.DefinableMap Ω ρ ∧ ContDiffOn ℝ (k - 1 : ℕ) ρ Ω ∧
          (∀ x ∈ Ω, ρ x = dotProduct (x - p x) (x - p x)) ∧
          {x ∈ Ω | ρ x = 0} = A := by
  obtain ⟨_, _, _, hZero, Ω, hΩ, hOpen, hAΩ, g, hg, hgDiff, hgMap, _, hInv⟩ :=
    T.exists_definable_tubularNeighborhood (r := k - 1) (by omega) (by omega)
  let p := Prod.fst ∘ g
  have hpDef : S.DefinableMap Ω p :=
    S.definable_comp hg (S.definableMap_coordinateEmbedding (Fin.castAddEmb n) S.definable_univ)
      (mapsTo_univ _ _)
  have hpDiff : ContDiffOn ℝ (k - 1 : ℕ) p Ω := hgDiff.fst
  have hpMap : MapsTo p Ω A := fun _ hx => (hgMap hx).1.1
  have hpId : EqOn p id A := by
    intro x hx
    have h := hInv.1 (hZero x hx)
    change g (x + 0) = (x, 0) at h
    rw [add_zero] at h
    exact congrArg Prod.fst h
  have hNormal (x : Rn n) (hx : x ∈ Ω) : (p x, x - p x) ∈ T.normalBundle := by
    have hAdd := hInv.2 hx
    change (g x).1 + (g x).2 = x at hAdd
    have hSub : x - p x = (g x).2 := by
      calc
        x - p x = ((g x).1 + (g x).2) - (g x).1 := congrArg (· - (g x).1) hAdd.symm
        _ = (g x).2 := add_sub_cancel_left _ _
    rw [hSub]
    exact (hgMap hx).1
  let residual (x : Rn n) := x - p x
  let ρ (x : Rn n) := dotProduct (residual x) (residual x)
  have hResDef : S.DefinableMap Ω residual := by
    have hId : S.DefinableMap Ω id :=
      S.definableMap_coordinateEmbedding (Embedding.refl (Fin n)) hΩ
    apply OMinStructure.definableMap_of_coordinateRn (S := S) (A := Ω) hΩ
    exact fun i => OMinStructure.definableMap_sub (S.definableMap_coordinate hId i)
      (S.definableMap_coordinate hpDef i)
  have hρDef : S.DefinableMap Ω ρ :=
    OMinStructure.definableMap_dotProduct (S := S) (A := Ω) hΩ hResDef hResDef
  have hρDiff : ContDiffOn ℝ (k - 1 : ℕ) ρ Ω :=
    (contDiff_dotProduct_self (k - 1)).comp_contDiffOn (contDiffOn_id.sub hpDiff)
  refine ⟨Ω, hΩ, hOpen, hAΩ, p, hpDef, hpDiff, hpMap, hpId, hNormal, ρ, hρDef, hρDiff, fun _ _ => rfl, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hZero⟩
    have he : x = p x := sub_eq_zero.mp (dotProduct_self_eq_zero.mp hZero)
    exact he.symm ▸ hpMap hx
  · intro hx
    refine ⟨hAΩ hx, ?_⟩
    have he : p x = x := hpId hx
    simp only [ρ, residual, he, sub_self, zero_dotProduct]

end LeanOMIN.SmoothCellChart
