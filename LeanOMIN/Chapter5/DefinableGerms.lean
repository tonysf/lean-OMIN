import LeanOMIN.Ominimal.RealField
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Order.Filter.Germ.OrderedMonoid

/-!
# Fields of definable germs

For a proper filter deciding every definable subset of the parameter space,
the germs represented by total definable real functions form an ordered
field. Definable functions on large domains give the same germs by extension
by zero. This realizes Coste's field of definable germs inside Mathlib's
ring of filter germs.
-/

open Set Filter

namespace LeanOMIN

namespace OMinStructure

variable {S : OMinStructure}

theorem definableMap_zeroExtend {m : ℕ} {β : Type} [RnEncoding β] [Zero β]
    {A : Set (Rn m)} {f : Rn m → β}
    (hA : S.Definable A) (hf : S.DefinableMap A f) :
    S.DefinableMap univ (piecewiseOn A f (fun _ => 0)) := by
  have hC := S.definable_compl hA
  have hZero : S.DefinableMap Aᶜ (fun _ : Rn m => (0 : β)) := S.definable_const _ _ hC
  have h := S.definable_piecewise (A := A) (B := Aᶜ) disjoint_compl_right hA hC hf hZero
  rwa [union_compl_self] at h

theorem definableMap_inv_on_univ {m : ℕ} {f : Rn m → ℝ} (hf : S.DefinableMap univ f) :
    S.DefinableMap univ (fun x => (f x)⁻¹) := by
  let A : Set (Rn m) := {x | f x ≠ 0}
  have hZ : S.Definable {x : Rn m | f x = 0} := by
    simpa only [mem_univ, true_and] using
      S.definable_eq_of_definableMaps hf (S.definable_const univ (0 : ℝ) S.definable_univ)
  have hA : S.Definable A := S.definable_compl hZ
  have hInv : S.DefinableMap A (fun x => (f x)⁻¹) := by
    simpa only [one_div] using definableMap_div (S.definable_const A (1 : ℝ) hA)
      (S.definable_restrict (subset_univ A) hA hf) (fun _ hx => hx)
  have h := definableMap_zeroExtend hA hInv
  have he : piecewiseOn A (fun x => (f x)⁻¹) (fun _ => 0) = fun x => (f x)⁻¹ := by
    funext x
    by_cases hx : x ∈ A
    · exact piecewiseOn_of_mem hx
    · have hfx : f x = 0 := not_not.mp hx
      rw [piecewiseOn_of_not_mem hx, hfx, inv_zero]
  rwa [he] at h

/-- Total definable scalar functions, with their pointwise ring operations. -/
def definableScalarFunctions (S : OMinStructure) (m : ℕ) : Subring (Rn m → ℝ) where
  carrier := {f | S.DefinableMap univ f}
  zero_mem' := S.definable_const univ 0 S.definable_univ
  one_mem' := S.definable_const univ 1 S.definable_univ
  add_mem' := definableMap_add
  mul_mem' := definableMap_mul
  neg_mem' := definableMap_neg

end OMinStructure

/-- A proper filter on the parameter space that decides each definable set. -/
class DecidesDefinable (S : OMinStructure) {m : ℕ} (l : Filter (Rn m)) : Prop where
  neBot : l.NeBot
  mem_or_compl_mem : ∀ {A}, S.Definable A → A ∈ l ∨ Aᶜ ∈ l

theorem DecidesDefinable.compl_mem_iff {S : OMinStructure} {m : ℕ}
    {l : Filter (Rn m)} [DecidesDefinable S l] {A : Set (Rn m)} (hA : S.Definable A) :
    Aᶜ ∈ l ↔ A ∉ l := by
  haveI : l.NeBot := DecidesDefinable.neBot (S := S)
  refine ⟨fun hC h => ?_, fun h => (DecidesDefinable.mem_or_compl_mem (l := l) hA).resolve_left h⟩
  obtain ⟨x, hx, hxC⟩ := (show ∀ᶠ x in l, x ∈ A ∧ x ∈ Aᶜ from inter_mem h hC).exists
  exact hxC hx

/-- The definable germs, as a subring of the ring of all real germs. -/
def definableGermRing (S : OMinStructure) {m : ℕ} (l : Filter (Rn m)) :
    Subring (Germ l ℝ) := (S.definableScalarFunctions m).map (Germ.coeRingHom l)

abbrev DefinableGerm (S : OMinStructure) {m : ℕ} (l : Filter (Rn m)) :=
  ↥(definableGermRing S l)

namespace DefinableGerm

variable {S : OMinStructure} {m : ℕ} {l : Filter (Rn m)}

/-- The class of a total definable scalar function. -/
def ofFun (f : Rn m → ℝ) (hf : S.DefinableMap univ f) : DefinableGerm S l :=
  ⟨Germ.ofFun f, ⟨f, hf, rfl⟩⟩

theorem exists_rep (a : DefinableGerm S l) :
    ∃ (f : Rn m → ℝ) (hf : S.DefinableMap univ f), ofFun f hf = a := by
  obtain ⟨f, hf, he⟩ := a.property
  exact ⟨f, hf, Subtype.ext he⟩

theorem ofFun_eq_iff {f g : Rn m → ℝ} {hf : S.DefinableMap univ f} {hg : S.DefinableMap univ g} :
    ofFun (l := l) f hf = ofFun g hg ↔ f =ᶠ[l] g :=
  Subtype.ext_iff.trans Germ.coe_eq

theorem ofFun_le_iff {f g : Rn m → ℝ} {hf : S.DefinableMap univ f} {hg : S.DefinableMap univ g} :
    ofFun (l := l) f hf ≤ ofFun g hg ↔ f ≤ᶠ[l] g :=
  Germ.coe_le

/-- Real constants give a ring homomorphism into the definable germs. -/
def ofReal (S : OMinStructure) (l : Filter (Rn m)) : ℝ →+* DefinableGerm S l where
  toFun c := ofFun (fun _ => c) (S.definable_const univ c S.definable_univ)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem ofReal_injective [l.NeBot] : Function.Injective (ofReal S l) :=
  fun _ _ he => Germ.const_inj.mp (congrArg Subtype.val he)

theorem ofReal_le_iff [l.NeBot] {a b : ℝ} : ofReal S l a ≤ ofReal S l b ↔ a ≤ b :=
  Germ.const_le_iff

variable [DecidesDefinable S l]

private theorem le_total_germ (a b : DefinableGerm S l) : a ≤ b ∨ b ≤ a := by
  obtain ⟨f, hf, rfl⟩ := exists_rep a
  obtain ⟨g, hg, rfl⟩ := exists_rep b
  have hd : S.Definable {x : Rn m | f x < g x} := by
    simpa only [mem_univ, true_and] using S.definable_lt_of_definableMaps hf hg
  rcases DecidesDefinable.mem_or_compl_mem (l := l) hd with h | h
  · exact Or.inl (ofFun_le_iff.mpr (Eventually.mono h (fun _ hx => le_of_lt hx)))
  · exact Or.inr (ofFun_le_iff.mpr (Eventually.mono h (fun _ hx => le_of_not_gt hx)))

noncomputable instance : LinearOrder (DefinableGerm S l) where
  __ := (inferInstance : PartialOrder (DefinableGerm S l))
  le_total := le_total_germ
  toDecidableLE := Classical.decRel _

theorem ofFun_lt_iff {f g : Rn m → ℝ} {hf : S.DefinableMap univ f} {hg : S.DefinableMap univ g} :
    ofFun (l := l) f hf < ofFun g hg ↔ ∀ᶠ x in l, f x < g x := by
  have hd : S.Definable {x : Rn m | f x < g x} := by
    simpa only [mem_univ, true_and] using S.definable_lt_of_definableMaps hf hg
  have hC := DecidesDefinable.compl_mem_iff (l := l) hd
  rw [lt_iff_not_ge, ofFun_le_iff]
  have hEq : {x : Rn m | f x < g x}ᶜ = {x | g x ≤ f x} := by
    ext x
    change ¬ f x < g x ↔ g x ≤ f x
    exact not_lt
  change {x : Rn m | g x ≤ f x} ∉ l ↔ {x : Rn m | f x < g x} ∈ l
  rw [← hEq, hC, not_not]

theorem ofFun_ne_zero_iff {f : Rn m → ℝ} {hf : S.DefinableMap univ f} :
    ofFun (l := l) f hf ≠ 0 ↔ ∀ᶠ t in l, f t ≠ 0 := by
  have hd : S.Definable {t : Rn m | f t = 0} := by
    simpa only [mem_univ, true_and] using
      S.definable_eq_of_definableMaps hf (S.definable_const univ (0 : ℝ) S.definable_univ)
  have hZero : (0 : DefinableGerm S l) =
      ofFun (fun _ : Rn m => (0 : ℝ)) (S.definable_const univ 0 S.definable_univ) := rfl
  rw [ne_eq, hZero, ofFun_eq_iff]
  exact (DecidesDefinable.compl_mem_iff hd).symm

theorem isField : IsField (DefinableGerm S l) where
  exists_pair_ne := by
    letI : l.NeBot := DecidesDefinable.neBot (S := S)
    exact ⟨ofReal S l 0, ofReal S l 1, fun h => zero_ne_one (ofReal_injective h)⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro a ha
    obtain ⟨f, hf, rfl⟩ := exists_rep a
    have hNonzero := ofFun_ne_zero_iff.mp ha
    refine ⟨ofFun (fun x => (f x)⁻¹) (OMinStructure.definableMap_inv_on_univ hf), ?_⟩
    apply Subtype.ext
    exact Germ.coe_eq.mpr (hNonzero.mono (fun _ hx => mul_inv_cancel₀ hx))

noncomputable instance : Field (DefinableGerm S l) := (isField (S := S) (l := l)).toField

instance : IsOrderedAddMonoid (DefinableGerm S l) where
  add_le_add_left a b hab c :=
    show (a : Germ l ℝ) + (c : Germ l ℝ) ≤ (b : Germ l ℝ) + (c : Germ l ℝ)
    from IsOrderedAddMonoid.add_le_add_left (a : Germ l ℝ) (b : Germ l ℝ) hab c

instance : ZeroLEOneClass (DefinableGerm S l) where
  zero_le_one := show (0 : Germ l ℝ) ≤ 1 from Germ.const_le (zero_le_one : (0 : ℝ) ≤ 1)

instance : IsOrderedRing (DefinableGerm S l) :=
  IsOrderedRing.of_mul_nonneg fun a b ha hb => by
    obtain ⟨f, hf, rfl⟩ := exists_rep a
    obtain ⟨g, hg, rfl⟩ := exists_rep b
    change (0 : Germ l ℝ) ≤ Germ.ofFun f at ha
    change (0 : Germ l ℝ) ≤ Germ.ofFun g at hb
    change (0 : Germ l ℝ) ≤ Germ.ofFun (f * g)
    exact Germ.coe_nonneg.mpr ((Germ.coe_nonneg.mp ha).and (Germ.coe_nonneg.mp hb) |>.mono
      (fun _ h => mul_nonneg h.1 h.2))

end DefinableGerm

end LeanOMIN
