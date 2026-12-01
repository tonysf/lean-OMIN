import LeanOMIN.Chapter2.Chapter2Induction
import LeanOMIN.Ominimal.OrderedOperations
import LeanOMIN.Ominimal.ProductMaps
import Mathlib.Topology.Order.Lattice

/-!
# Coordinates for a line fiber

A finite ordered family of continuous definable sections can be aligned
with the integer sections by a continuous definable coordinate change.
Each step expands the right ray while keeping the previous sections fixed.
-/

open Set Function

namespace LeanOMIN

def lineCylinder {m : ℕ} (A : Set (Rn m)) : Set (Rn m × ℝ) :=
  A ×ˢ univ

theorem definable_lineCylinder {S : OMinStructure} {m : ℕ} {A : Set (Rn m)}
    (hA : S.Definable A) : DefinableSetOf S.Definable (lineCylinder A) :=
  S.definable_prod (m := m) (n := 1) hA S.definable_univ

/-- A definable coordinate change that acts by an increasing homeomorphism
of each line and varies continuously with its parameter. -/
structure LineFiberCoordinates (S : OMinStructure) {m : ℕ} (A : Set (Rn m)) where
  forward : Rn m × ℝ → ℝ
  inverse : Rn m × ℝ → ℝ
  definable_forward : S.DefinableMap (lineCylinder A) forward
  definable_inverse : S.DefinableMap (lineCylinder A) inverse
  continuous_forward : ContinuousOn forward (lineCylinder A)
  continuous_inverse : ContinuousOn inverse (lineCylinder A)
  left_inv : ∀ x ∈ A, ∀ t, inverse (x, forward (x, t)) = t
  right_inv : ∀ x ∈ A, ∀ t, forward (x, inverse (x, t)) = t
  strictMono_forward : ∀ x ∈ A, StrictMono (fun t => forward (x, t))

namespace LineFiberCoordinates

variable {S : OMinStructure} {m : ℕ} {A : Set (Rn m)}

private theorem definable_first (hA : S.Definable A) :
    S.DefinableMap (lineCylinder A) (Prod.fst : Rn m × ℝ → Rn m) :=
  S.definable_restrict (subset_univ _) (definable_lineCylinder hA) (S.definableMap_prod_fst _ _)

private theorem definable_second (hA : S.Definable A) :
    S.DefinableMap (lineCylinder A) (Prod.snd : Rn m × ℝ → ℝ) :=
  S.definable_restrict (subset_univ _) (definable_lineCylinder hA) (S.definableMap_prod_snd _ _)

private theorem definable_along_base (hA : S.Definable A) {f : Rn m → ℝ}
    (hf : S.DefinableMap A f) :
    S.DefinableMap (lineCylinder A) (fun p => f p.1) :=
  S.definable_comp (definable_first hA) hf (fun _ hp => hp.1)

private theorem continuous_along_base {f : Rn m → ℝ} (hf : ContinuousOn f A) :
    ContinuousOn (fun p : Rn m × ℝ => f p.1) (lineCylinder A) :=
  hf.comp continuous_fst.continuousOn (fun _ hp => hp.1)

def id (hA : S.Definable A) : LineFiberCoordinates S A where
  forward := Prod.snd
  inverse := Prod.snd
  definable_forward := definable_second hA
  definable_inverse := definable_second hA
  continuous_forward := continuous_snd.continuousOn
  continuous_inverse := continuous_snd.continuousOn
  left_inv := fun _ _ _ => rfl
  right_inv := fun _ _ _ => rfl
  strictMono_forward := fun _ _ _ _ ht => ht

def translate (hA : S.Definable A) {f : Rn m → ℝ} (hf : S.DefinableMap A f)
    (hc : ContinuousOn f A) : LineFiberCoordinates S A where
  forward p := f p.1 + p.2
  inverse p := p.2 - f p.1
  definable_forward := OMinStructure.definableMap_add (definable_along_base hA hf) (definable_second hA)
  definable_inverse := OMinStructure.definableMap_sub (definable_second hA) (definable_along_base hA hf)
  continuous_forward := (continuous_along_base hc).add continuous_snd.continuousOn
  continuous_inverse := continuous_snd.continuousOn.sub (continuous_along_base hc)
  left_inv x _ t := by simp
  right_inv x _ t := by simp
  strictMono_forward := fun _ _ _ _ ht => add_lt_add_right ht _

def comp (hA : S.Definable A) (E F : LineFiberCoordinates S A) : LineFiberCoordinates S A where
  forward p := E.forward (p.1, F.forward p)
  inverse p := F.inverse (p.1, E.inverse p)
  definable_forward := S.definable_comp
    (S.definableMap_prodMk (definable_first hA) F.definable_forward) E.definable_forward
    (fun _ hp => ⟨hp.1, mem_univ _⟩)
  definable_inverse := S.definable_comp
    (S.definableMap_prodMk (definable_first hA) E.definable_inverse) F.definable_inverse
    (fun _ hp => ⟨hp.1, mem_univ _⟩)
  continuous_forward := E.continuous_forward.comp
    (continuous_fst.continuousOn.prodMk F.continuous_forward) (fun _ hp => ⟨hp.1, mem_univ _⟩)
  continuous_inverse := F.continuous_inverse.comp
    (continuous_fst.continuousOn.prodMk E.continuous_inverse) (fun _ hp => ⟨hp.1, mem_univ _⟩)
  left_inv x hx t := by simp only [E.left_inv x hx, F.left_inv x hx]
  right_inv x hx t := by simp only [F.right_inv x hx, E.right_inv x hx]
  strictMono_forward x hx := (E.strictMono_forward x hx).comp (F.strictMono_forward x hx)

private def rescaleRay (a b t : ℝ) : ℝ :=
  a + min (t - a) 0 + b * max (t - a) 0

private theorem rescaleRay_of_le {a t : ℝ} (b : ℝ) (ht : t ≤ a) :
    rescaleRay a b t = t := by
  rw [rescaleRay, min_eq_left (sub_nonpos.mpr ht), max_eq_right (sub_nonpos.mpr ht), mul_zero]
  ring

private theorem rescaleRay_of_ge {a t : ℝ} (b : ℝ) (ht : a ≤ t) :
    rescaleRay a b t = a + b * (t - a) := by
  rw [rescaleRay, min_eq_right (sub_nonneg.mpr ht), max_eq_left (sub_nonneg.mpr ht), add_zero]

private theorem strictMono_rescaleRay {a b : ℝ} (hb : 0 < b) : StrictMono (rescaleRay a b) := by
  intro s t hst
  by_cases ht : t ≤ a
  · rw [rescaleRay_of_le _ (hst.le.trans ht), rescaleRay_of_le _ ht]
    exact hst
  · rw [rescaleRay_of_ge _ (le_of_not_ge ht)]
    by_cases hs : s ≤ a
    · rw [rescaleRay_of_le _ hs]
      exact hs.trans_lt (lt_add_of_pos_right _ (mul_pos hb (sub_pos.mpr (lt_of_not_ge ht))))
    · rw [rescaleRay_of_ge _ (le_of_not_ge hs)]
      exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hst _) hb) _

private theorem rescaleRay_inv {a b : ℝ} (hb : 0 < b) (t : ℝ) :
    rescaleRay a b⁻¹ (rescaleRay a b t) = t := by
  by_cases ht : t ≤ a
  · rw [rescaleRay_of_le _ ht, rescaleRay_of_le _ ht]
  · have hn := sub_nonneg.mpr (le_of_not_ge ht)
    rw [rescaleRay_of_ge _ (le_of_not_ge ht)]
    rw [rescaleRay_of_ge _ (le_add_of_nonneg_right (mul_nonneg hb.le hn)), add_sub_cancel_left,
      ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
    ring

private theorem definable_rescaleRay (hA : S.Definable A) (a : ℝ) {f : Rn m → ℝ}
    (hf : S.DefinableMap A f) :
    S.DefinableMap (lineCylinder A) (fun p => rescaleRay a (f p.1) p.2) := by
  have hD := definable_lineCylinder hA
  have ha := S.definable_const (lineCylinder A) a hD
  have h0 := S.definable_const (lineCylinder A) (0 : ℝ) hD
  have hT := OMinStructure.definableMap_sub (definable_second hA) ha
  exact OMinStructure.definableMap_add
    (OMinStructure.definableMap_add ha (S.definableMap_min hD hT h0))
    (OMinStructure.definableMap_mul (definable_along_base hA hf) (S.definableMap_max hD hT h0))

private theorem continuous_rescaleRay (a : ℝ) {f : Rn m → ℝ} (hf : ContinuousOn f A) :
    ContinuousOn (fun p : Rn m × ℝ => rescaleRay a (f p.1) p.2) (lineCylinder A) := by
  have hT : ContinuousOn (fun p : Rn m × ℝ => p.2 - a) (lineCylinder A) :=
    continuous_snd.continuousOn.sub continuousOn_const
  exact (continuousOn_const.add (hT.inf continuousOn_const)).add
    ((continuous_along_base hf).mul (hT.sup continuousOn_const))

private noncomputable def rescale (hA : S.Definable A) (a : ℝ) {f : Rn m → ℝ}
    (hf : S.DefinableMap A f) (hc : ContinuousOn f A) (hPos : ∀ x ∈ A, 0 < f x) :
    LineFiberCoordinates S A where
  forward p := rescaleRay a (f p.1) p.2
  inverse p := rescaleRay a (f p.1)⁻¹ p.2
  definable_forward := definable_rescaleRay hA a hf
  definable_inverse := definable_rescaleRay hA a <| by
    simpa only [one_div] using OMinStructure.definableMap_div (S.definable_const A (1 : ℝ) hA)
      hf (fun x hx => (hPos x hx).ne')
  continuous_forward := continuous_rescaleRay a hc
  continuous_inverse := continuous_rescaleRay a (hc.inv₀ (fun x hx => (hPos x hx).ne'))
  strictMono_forward x hx := strictMono_rescaleRay (hPos x hx)
  left_inv x hx := rescaleRay_inv (hPos x hx)
  right_inv x hx t := by simpa only [inv_inv] using rescaleRay_inv (inv_pos.mpr (hPos x hx)) t

/-- Choose fiber coordinates carrying each integer index to its ordered section. -/
theorem exists_aligning_cuts (hA : S.Definable A) {k : ℕ} (f : Fin k → Rn m → ℝ)
    (hf : ∀ i, S.DefinableMap A (f i)) (hC : ∀ i, ContinuousOn (f i) A)
    (hMono : ∀ x ∈ A, StrictMono (fun i => f i x)) :
    ∃ E : LineFiberCoordinates S A, ∀ i x, x ∈ A → E.forward (x, (i.val : ℝ)) = f i x := by
  induction k with
  | zero =>
      exact ⟨id hA, fun i => i.elim0⟩
  | succ k ih =>
      cases k with
      | zero =>
          refine ⟨translate hA (hf 0) (hC 0), ?_⟩
          intro i x hx
          have he : i = 0 := Fin.eq_zero i
          subst i
          simp [translate]
      | succ k =>
          obtain ⟨E, hAlign⟩ := ih (fun i => f i.castSucc) (fun i => hf _) (fun i => hC _)
            (fun x hx i j hij => hMono x hx hij)
          let a : ℝ := k
          let b := f (Fin.last (k + 1))
          let c (x : Rn m) := E.inverse (x, b x) - a
          have hAId : S.DefinableMap A (fun x : Rn m => x) :=
            S.definableMap_coordinateEmbedding (Embedding.refl (Fin m)) hA
          have hMaps : MapsTo (fun x : Rn m => (x, b x)) A (lineCylinder A) :=
            fun _ hx => ⟨hx, mem_univ _⟩
          have hcDef : S.DefinableMap A c := OMinStructure.definableMap_sub
            (S.definable_comp (S.definableMap_prodMk hAId (hf _)) E.definable_inverse hMaps)
            (S.definable_const A a hA)
          have hcCont : ContinuousOn c A :=
            (E.continuous_inverse.comp (continuous_id.continuousOn.prodMk (hC _)) hMaps).sub continuousOn_const
          have hcPos (x : Rn m) (hx : x ∈ A) : 0 < c x := by
            apply sub_pos.mpr
            by_contra! hLe
            have he := (E.strictMono_forward x hx).monotone hLe
            rw [E.right_inv x hx, show E.forward (x, a) = f (Fin.last k).castSucc x by
              simpa [a] using hAlign (Fin.last k) x hx] at he
            exact (hMono x hx (show (Fin.last k).castSucc < Fin.last (k + 1) by simp)).not_ge he
          let R := rescale hA a hcDef hcCont hcPos
          refine ⟨comp hA E R, ?_⟩
          refine Fin.lastCases ?_ ?_
          · intro x hx
            change E.forward (x, rescaleRay a (c x) (↑(Fin.last (k + 1)).val : ℝ)) = b x
            have he : (↑(Fin.last (k + 1)).val : ℝ) = a + 1 := by simp [a, Nat.cast_add]
            rw [he, rescaleRay_of_ge _ (le_add_of_nonneg_right zero_le_one), add_sub_cancel_left, mul_one]
            rw [show a + c x = E.inverse (x, b x) by dsimp [c]; ring, E.right_inv x hx]
          · intro i x hx
            change E.forward (x, rescaleRay a (c x) (i.val : ℝ)) = f i.castSucc x
            rw [rescaleRay_of_le _ (by dsimp [a]; exact_mod_cast Nat.le_of_lt_succ i.isLt)]
            exact hAlign i x hx

end LineFiberCoordinates

end LeanOMIN
