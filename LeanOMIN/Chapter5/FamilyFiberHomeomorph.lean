import LeanOMIN.Chapter5.FiniteFiberTypes

open Set Function

namespace LeanOMIN.DefinableHomeomorph

/-- Restrict a parameter-preserving family homeomorphism to a fiber, even
when the source and target have different ambient dimensions. -/
def fiberOfBasePreserving {S : OMinStructure} {m n k : ℕ}
    {X : Set (Rn m × Rn n)} {Z : Set (Rn m × Rn k)} (e : DefinableHomeomorph S X Z)
    (hBase : ∀ q ∈ X, (e.forward q).1 = q.1) (t : Rn m) :
    DefinableHomeomorph S (familyFiber X t) (familyFiber Z t) := by
  let r {d : ℕ} (x : Rn d) := (t, x)
  have hr (d : ℕ) : S.DefinableMap (univ : Set (Rn d)) (@r d) := S.definableMap_prodMk
    (S.definable_const _ t S.definable_univ)
    (S.definableMap_coordinateEmbedding (Embedding.refl (Fin d)) S.definable_univ)
  have hrCont (d : ℕ) : Continuous (@r d) := continuous_const.prodMk continuous_id
  have hX : DefinableSetOf S.Definable (familyFiber X t) := by
    simpa only [r, familyFiber, mem_univ, true_and] using S.definable_preimageOn (hr n) e.definable_source
  have hZ : DefinableSetOf S.Definable (familyFiber Z t) := by
    simpa only [r, familyFiber, mem_univ, true_and] using S.definable_preimageOn (hr k) e.definable_target
  have hR₁ : MapsTo (@r n) (familyFiber X t) X := fun _ h => h
  have hR₂ : MapsTo (@r k) (familyFiber Z t) Z := fun _ h => h
  let f (x : Rn n) := (e.forward (r x)).2
  let g (y : Rn k) := (e.inverse (r y)).2
  have hf {x} (hx : x ∈ familyFiber X t) : (t, f x) = e.forward (r x) := Prod.ext (hBase _ hx).symm rfl
  have hg {y} (hy : y ∈ familyFiber Z t) : (t, g y) = e.inverse (r y) := by
    have h := hBase _ (e.maps_inverse hy)
    rw [e.invOn.2 hy] at h
    exact Prod.ext h rfl
  have hDefF : S.DefinableMap (familyFiber X t) f := S.definable_comp
    (S.definable_comp (S.definable_restrict (subset_univ _) hX (hr n)) e.definable_forward hR₁)
    (S.definableMap_prod_snd (Rn m) (Rn k)) (mapsTo_univ _ _)
  have hDefG : S.DefinableMap (familyFiber Z t) g := S.definable_comp
    (S.definable_comp (S.definable_restrict (subset_univ _) hZ (hr k)) e.definable_inverse hR₂)
    (S.definableMap_prod_snd (Rn m) (Rn n)) (mapsTo_univ _ _)
  refine ⟨f, g, ?_, ?_,
    ?_, hDefF, hDefG, e.continuous_forward.snd.comp (hrCont n).continuousOn hR₁,
    e.continuous_inverse.snd.comp (hrCont k).continuousOn hR₂⟩
  · intro x hx
    change (t, f x) ∈ Z
    rw [hf hx]
    exact e.maps_forward hx
  · intro y hy
    change (t, g y) ∈ X
    rw [hg hy]
    exact e.maps_inverse hy
  · constructor
    · intro x hx
      change (e.inverse (t, f x)).2 = x
      rw [hf hx]
      exact congrArg Prod.snd (e.invOn.1 hx)
    · intro y hy
      change (e.forward (t, g y)).2 = y
      rw [hg hy]
      exact congrArg Prod.snd (e.invOn.2 hy)

end LeanOMIN.DefinableHomeomorph
