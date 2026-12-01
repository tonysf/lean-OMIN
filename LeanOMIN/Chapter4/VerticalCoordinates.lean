import LeanOMIN.Chapter4.RadialBodies
import LeanOMIN.Ominimal.ProductMaps
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Function

namespace LeanOMIN

/-- The linear Euclidean encoding of a product with one real coordinate. -/
noncomputable def appendRealLinearEquiv (n : ℕ) : (Rn n × ℝ) ≃L[ℝ] Rn (n + 1) := by
  let e : (Rn n × ℝ) ≃ₗ[ℝ] Rn (n + 1) :=
    { toEquiv := RnEncoding.equiv (α := Rn n × ℝ)
      map_add' := by
        rintro ⟨x, t⟩ ⟨y, u⟩
        change (splitAtEquiv n 1).symm (x + y, scalarToRn1 (t + u)) =
          (splitAtEquiv n 1).symm (x, scalarToRn1 t) +
            (splitAtEquiv n 1).symm (y, scalarToRn1 u)
        simp only [splitAtEquiv_symm_apply]
        funext i
        refine Fin.addCases ?_ ?_ i
        · intro j
          simp only [Fin.append_left, Pi.add_apply]
        · intro j
          simp only [Fin.append_right, Pi.add_apply, scalarToRn1]
      map_smul' := by
        rintro c ⟨x, t⟩
        change (splitAtEquiv n 1).symm (c • x, scalarToRn1 (c • t)) =
          c • (splitAtEquiv n 1).symm (x, scalarToRn1 t)
        simp only [splitAtEquiv_symm_apply]
        funext i
        refine Fin.addCases ?_ ?_ i
        · intro j
          simp only [Fin.append_left, Pi.smul_apply]
        · intro j
          simp only [Fin.append_right, Pi.smul_apply, scalarToRn1] }
  exact e.toContinuousLinearEquiv

@[simp] theorem appendRealLinearEquiv_apply {n : ℕ} (x : Rn n) (t : ℝ) :
    appendRealLinearEquiv n (x, t) = Fin.append x (scalarToRn1 t) :=
  splitAtEquiv_symm_apply _ _

theorem encodeSet_eq_image_appendRealLinearEquiv {n : ℕ} (A : Set (Rn n × ℝ)) :
    encodeSet (Rn n × ℝ) A = appendRealLinearEquiv n '' A :=
  ((appendRealLinearEquiv n).toEquiv.image_eq_preimage_symm A).symm

/-- The linear projection onto the coordinates preceding the last coordinate. -/
noncomputable def prefixLinearMap (n : ℕ) : Rn (n + 1) →ₗ[ℝ] Rn n :=
  (LinearMap.fst ℝ (Rn n) ℝ).comp (appendRealLinearEquiv n).symm.toLinearEquiv.toLinearMap

@[simp] theorem prefixLinearMap_appendReal {n : ℕ} (p : Rn n × ℝ) :
    prefixLinearMap n (appendRealLinearEquiv n p) = p.1 := by
  change ((appendRealLinearEquiv n).symm (appendRealLinearEquiv n p)).1 = p.1
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem appendRealLinearEquiv_map_conePoint {n : ℕ} (a x : Rn n × ℝ) (r : ℝ) :
    appendRealLinearEquiv n (conePoint a r x) =
      conePoint (appendRealLinearEquiv n a) r (appendRealLinearEquiv n x) := by
  simp only [conePoint, map_add, map_sub, map_smul]

theorem appendRealLinearEquiv_image_coneOver {n : ℕ} (a : Rn n × ℝ) (B : Set (Rn n × ℝ)) :
    appendRealLinearEquiv n '' coneOver a B =
      coneOver (appendRealLinearEquiv n a) (appendRealLinearEquiv n '' B) := by
  ext z
  constructor
  · rintro ⟨_, ⟨⟨r, x⟩, ⟨hr, hx⟩, rfl⟩, rfl⟩
    exact ⟨(r, appendRealLinearEquiv n x), ⟨hr, mem_image_of_mem _ hx⟩,
      (appendRealLinearEquiv_map_conePoint a x r).symm⟩
  · rintro ⟨⟨r, _⟩, ⟨hr, ⟨x, hx, rfl⟩⟩, rfl⟩
    exact ⟨conePoint a r x, ⟨(r, x), ⟨hr, hx⟩, rfl⟩, appendRealLinearEquiv_map_conePoint a x r⟩

theorem HasUniqueRays.appendRealLinearEquiv {n : ℕ} {a : Rn n × ℝ} {B : Set (Rn n × ℝ)}
    (h : HasUniqueRays a B) :
    HasUniqueRays (appendRealLinearEquiv n a) (appendRealLinearEquiv n '' B) := by
  rintro r s hr hs x y ⟨x', hx, rfl⟩ ⟨y', hy, rfl⟩ he
  rw [← appendRealLinearEquiv_map_conePoint, ← appendRealLinearEquiv_map_conePoint] at he
  obtain ⟨h₁, h₂⟩ := h hr hs hx hy ((LeanOMIN.appendRealLinearEquiv n).injective he)
  exact ⟨h₁, congrArg (LeanOMIN.appendRealLinearEquiv n) h₂⟩

theorem OMinStructure.definableMap_appendRealConjugate_iff (S : OMinStructure) {n : ℕ}
    {A : Set (Rn n × ℝ)} {f : (Rn n × ℝ) → Rn n × ℝ} :
    S.DefinableMap A f ↔ S.DefinableMap (appendRealLinearEquiv n '' A)
      ((appendRealLinearEquiv n) ∘ f ∘ (appendRealLinearEquiv n).symm) := by
  rw [← encodeSet_eq_image_appendRealLinearEquiv]
  exact S.definableMap_iff_encoded

theorem continuousOn_appendRealConjugate {n : ℕ}
    {A : Set (Rn n × ℝ)} {f : (Rn n × ℝ) → Rn n × ℝ} (hf : ContinuousOn f A) :
    ContinuousOn ((appendRealLinearEquiv n) ∘ f ∘ (appendRealLinearEquiv n).symm)
      (appendRealLinearEquiv n '' A) := by
  have hInv : MapsTo (appendRealLinearEquiv n).symm (appendRealLinearEquiv n '' A) A := by
    rintro _ ⟨p, hp, rfl⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hp
  exact (appendRealLinearEquiv n).continuous.comp_continuousOn
    (hf.comp (appendRealLinearEquiv n).symm.continuous.continuousOn hInv)

theorem bijOn_appendRealConjugate {n : ℕ}
    {A B : Set (Rn n × ℝ)} {f : (Rn n × ℝ) → Rn n × ℝ} (hf : BijOn f A B) :
    BijOn ((appendRealLinearEquiv n) ∘ f ∘ (appendRealLinearEquiv n).symm)
      (appendRealLinearEquiv n '' A) (appendRealLinearEquiv n '' B) := by
  let e := appendRealLinearEquiv n
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, hf.mapsTo hx, by simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    apply congrArg e
    apply hf.injOn hx hy
    apply e.injective
    simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using h
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, he⟩ := hf.surjOn hy
    exact ⟨e x, mem_image_of_mem _ hx, by simp only [Function.comp_apply,
      show (appendRealLinearEquiv n).symm (e x) = x from e.symm_apply_apply x, he]⟩

end LeanOMIN
