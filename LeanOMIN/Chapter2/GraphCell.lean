import LeanOMIN.Ominimal.Coordinates
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Linarith

open Set
open Filter Topology

namespace LeanOMIN

/-- The encoded graph of a map on a subset of the base space. -/
def graphCell {m n : ℕ} (A : Set (Rn m)) (f : Rn m → Rn n) : Set (Rn (m + n)) :=
  encodeSet (Rn m × Rn n) (rawGraph A f)

theorem mem_graphCell {m n : ℕ} {A : Set (Rn m)} {f : Rn m → Rn n}
    {z : Rn (m + n)} :
    z ∈ graphCell A f ↔ (splitAtEquiv m n z).1 ∈ A ∧
      (splitAtEquiv m n z).2 = f (splitAtEquiv m n z).1 :=
  Iff.rfl

@[simp] theorem fin_append_mem_graphCell {m n : ℕ} {A : Set (Rn m)} {f : Rn m → Rn n}
    {x : Rn m} {y : Rn n} :
    Fin.append x y ∈ graphCell A f ↔ x ∈ A ∧ y = f x := by
  simp [mem_graphCell]

@[simp] theorem prefixProjection_graphCell {m n : ℕ} (A : Set (Rn m))
    (f : Rn m → Rn n) : prefixProjection m n (graphCell A f) = A := by
  ext x
  simp

theorem OMinStructure.definableGraphCell {S : OMinStructure} {m n : ℕ}
    {A : Set (Rn m)} {f : Rn m → Rn n} (hf : S.DefinableMap A f) :
    S.Definable (graphCell A f) :=
  hf

/-- Selecting distinct coordinates on a definable domain has a definable graph. -/
theorem OMinStructure.definableMap_coordinateEmbedding (S : OMinStructure) {m n : ℕ}
    (e : Fin m ↪ Fin n) {A : Set (Rn n)} (hA : S.Definable A) :
    S.DefinableMap A (fun x : Rn n => x ∘ e) := by
  let D : Set (Rn (n + m)) := (fun z => z ∘ Fin.castAddEmb m) ⁻¹' A
  let E : Set (Rn (n + m)) :=
    {z | ∀ i : Fin m, z (Fin.natAdd n i) = z (Fin.castAdd m (e i))}
  have hD : S.Definable D := S.definable_preimage_coordinateEmbedding (Fin.castAddEmb m) hA
  have hE : S.Definable E :=
    S.definable_setOf_forall (fun i => S.definable_eq_coordinates _ _)
  change S.Definable (graphCell A (fun x => x ∘ e))
  convert S.definable_inter hD hE using 1
  ext z
  let p := splitAtEquiv n m z
  have hz : Fin.append p.1 p.2 = z := by
    rw [← splitAtEquiv_symm_apply]
    exact (splitAtEquiv n m).symm_apply_apply z
  rw [← hz, fin_append_mem_graphCell]
  have hfst : Fin.append p.1 p.2 ∘ Fin.castAddEmb m = p.1 := by
    funext j
    exact Fin.append_left _ _ j
  simp only [D, E, mem_inter_iff, mem_preimage, mem_setOf_eq, hfst,
    Fin.append_left, Fin.append_right]
  exact and_congr_right (fun _ => funext_iff)

theorem OMinStructure.definableMap_graphCell_proj {S : OMinStructure} {m n : ℕ}
    {A : Set (Rn m)} {f : Rn m → Rn n} (hf : S.DefinableMap A f) :
    S.DefinableMap (graphCell A f) (fun z => (splitAtEquiv m n z).1) := by
  exact S.definableMap_coordinateEmbedding (Fin.castAddEmb n) (S.definableGraphCell hf)

/-- The inverse of a definable bijection is definable by swapping the coordinate
blocks of its graph. -/
theorem OMinStructure.definableMap_inverseOn {S : OMinStructure} {m n : ℕ}
    {A : Set (Rn m)} {B : Set (Rn n)} {f : Rn m → Rn n} {g : Rn n → Rn m}
    (hf : S.DefinableMap A f) (hmap : MapsTo f A B)
    (hleft : LeftInvOn g f A) (hsurj : SurjOn f A B) : S.DefinableMap B g := by
  let flip : Fin (m + n) ≃ Fin (n + m) := finAddFlip
  change S.Definable (graphCell B g)
  convert S.definable_reindex flip (S.definableGraphCell hf) using 1
  ext w
  let p := splitAtEquiv n m w
  have hw : Fin.append p.1 p.2 = w := by
    rw [← splitAtEquiv_symm_apply]
    exact (splitAtEquiv n m).symm_apply_apply w
  have hswap :
      (reindexRn flip).symm (Fin.append p.1 p.2) = Fin.append p.2 p.1 := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [flip]
    · intro j
      simp [flip]
  rw [← hw, mem_reindexSet, hswap, fin_append_mem_graphCell, fin_append_mem_graphCell]
  constructor
  · rintro ⟨hy, hxy⟩
    obtain ⟨x, hx, hfx⟩ := hsurj hy
    have hg : g p.1 = x := hfx ▸ hleft hx
    rw [hxy, hg]
    exact ⟨hx, hfx.symm⟩
  · rintro ⟨hx, hxy⟩
    rw [hxy]
    exact ⟨hmap hx, (hleft hx).symm⟩

/-- A definable bijection has a definable inverse on its image. -/
theorem OMinStructure.definableMap_invFunOn {S : OMinStructure} {m n : ℕ}
    {A : Set (Rn m)} {B : Set (Rn n)} {f : Rn m → Rn n}
    (hf : S.DefinableMap A f) (hbij : BijOn f A B) :
    S.DefinableMap B (Function.invFunOn f A) :=
  S.definableMap_inverseOn hf hbij.mapsTo hbij.injOn.leftInvOn_invFunOn hbij.surjOn

/-- Inverting graph projection gives a definable graph section. -/
theorem OMinStructure.definableMap_graphCell_section {S : OMinStructure} {m n : ℕ}
    {A : Set (Rn m)} {f : Rn m → Rn n} (hf : S.DefinableMap A f) :
    S.DefinableMap A (fun x => Fin.append x (f x)) := by
  refine S.definableMap_inverseOn (S.definableMap_graphCell_proj hf)
    (fun _ hz => (mem_graphCell.mp hz).1) ?_ ?_
  · intro z hz
    change Fin.append (splitAtEquiv m n z).1 (f (splitAtEquiv m n z).1) = z
    rw [← (mem_graphCell.mp hz).2, ← splitAtEquiv_symm_apply, Equiv.symm_apply_apply]
  · intro x hx
    exact ⟨Fin.append x (f x), fin_append_mem_graphCell.mpr ⟨hx, rfl⟩,
      congrArg Prod.fst (splitAtEquiv_fin_append x (f x))⟩

/-- A continuous graph section makes the prefix projection a homeomorphism onto the base. -/
def graphCellHomeomorph {m n : ℕ} {A : Set (Rn m)} {f : Rn m → Rn n}
    (hf : ContinuousOn f A) : graphCell A f ≃ₜ A where
  toFun z := ⟨(splitAtEquiv m n z).1, (mem_graphCell.mp z.property).1⟩
  invFun x := ⟨Fin.append x (f x), fin_append_mem_graphCell.mpr ⟨x.property, rfl⟩⟩
  left_inv z := by
    apply Subtype.ext
    change Fin.append (splitAtEquiv m n z).1 (f (splitAtEquiv m n z).1) = z.val
    rw [← (mem_graphCell.mp z.property).2, ← splitAtEquiv_symm_apply]
    exact (splitAtEquiv m n).symm_apply_apply z.val
  right_inv x := by
    apply Subtype.ext
    exact congrArg Prod.fst (splitAtEquiv_fin_append x.val (f x))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have hcoord (z : graphCell A f) :
        (splitAtEquiv m n z).1 i = z.val (Fin.castAdd n i) := by
      simp [splitAtEquiv]
    simp only [hcoord]
    exact (continuous_apply _).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa only [Fin.append_left] using (continuous_apply j).comp
        (continuous_subtype_val : Continuous ((↑) : A → Rn m))
    · intro j
      simpa only [Fin.append_right] using (continuous_apply j).comp hf.restrict

private theorem rawGraph_height_of_mem_closure {m : ℕ} {A : Set (Rn m)} {f : Rn m → Rn 1}
    (hf : ContinuousOn f A) {x : Rn m} {t : Rn 1} (hx : x ∈ A)
    (hcl : (x, t) ∈ closure (rawGraph A f)) : t = f x := by
  let l := 𝓝[rawGraph A f] (x, t)
  letI : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hfst : Tendsto Prod.fst l (𝓝[A] x) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hz => hz.1)
  have hsnd : Tendsto Prod.snd l (𝓝 t) :=
    continuous_snd.continuousWithinAt
  have hgraph : f ∘ Prod.fst =ᶠ[l] Prod.snd := by
    change ∀ᶠ z in 𝓝[rawGraph A f] (x, t), f z.1 = z.2
    filter_upwards [self_mem_nhdsWithin] with z hz using hz.2.symm
  exact tendsto_nhds_unique hsnd (((hf x hx).tendsto.comp hfst).congr' hgraph)

/-- A continuous graph with one vertical coordinate is nowhere dense in the ambient space. -/
theorem interior_closure_graphCell {m : ℕ} {A : Set (Rn m)} {f : Rn m → Rn 1}
    (hf : ContinuousOn f A) : interior (closure (graphCell A f)) = ∅ := by
  let e := (Fin.appendHomeomorph (X := ℝ) m 1).symm
  have he (z : Rn (m + 1)) : e z = splitAtEquiv m 1 z := by
    apply e.symm.injective
    rw [Homeomorph.symm_apply_apply]
    change z = Fin.append (splitAtEquiv m 1 z).1 (splitAtEquiv m 1 z).2
    rw [← splitAtEquiv_symm_apply, Equiv.symm_apply_apply]
  have hset : graphCell A f = e ⁻¹' rawGraph A f := by
    ext z
    rw [mem_preimage, he, mem_graphCell]
    rfl
  rw [hset, ← e.preimage_closure, ← e.preimage_interior]
  suffices hh : interior (closure (rawGraph A f)) = ∅ by simp [hh]
  by_contra hne
  let U := interior (closure (rawGraph A f))
  obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨⟨x, t⟩, htU, hxt⟩ := mem_closure_iff_nhds.mp (interior_subset hp) U
    (isOpen_interior.mem_nhds hp)
  obtain ⟨hx, rfl⟩ : x ∈ A ∧ t = f x := hxt
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp (isOpen_interior.mem_nhds htU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW
  let y : Rn 1 := fun i => f x i + ε / 2
  have hy : y ∈ Metric.ball (f x) ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq]
    change |f x i + ε / 2 - f x i| < ε
    rw [show f x i + ε / 2 - f x i = ε / 2 by linarith, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hxy : (x, y) ∈ U := hVW ⟨mem_of_mem_nhds hV, hball hy⟩
  have heq := rawGraph_height_of_mem_closure hf hx (interior_subset hxy)
  have hzero := congrFun heq (0 : Fin 1)
  change f x 0 + ε / 2 = f x 0 at hzero
  linarith

namespace CellOf

/-- The graph constructor preserves the dimension of the base cell. -/
def graph {S : OMinStructure} {m : ℕ} (base : CellOf S.Definable m) {f : Rn m → Rn 1}
    (hdef : S.DefinableMap base.carrier f) (hcont : ContinuousOn f base.carrier) :
    CellOf S.Definable (m + 1) where
  carrier := graphCell base.carrier f
  definable := OMinStructure.definableGraphCell hdef
  shape := .graph base.shape
  homeomorph := (graphCellHomeomorph hcont).trans base.homeomorph

end CellOf

namespace SplitCellOf

/-- In the graph case the section itself selects the unique point of every fiber. -/
def graph {S : OMinStructure} {m : ℕ} (base : CellOf S.Definable m) {f : Rn m → Rn 1}
    (hdef : S.DefinableMap base.carrier f) (hcont : ContinuousOn f base.carrier) :
    SplitCellOf S.Definable m 1 where
  core := base.graph hdef hcont
  domain := base.carrier
  domain_definable := base.definable
  selector := f
  selector_definable := hdef
  selector_mem := fun {_} hx => fin_append_mem_graphCell.mpr ⟨hx, rfl⟩
  domain_eq_projection x := by
    change x ∈ base.carrier ↔ x ∈ prefixProjection m 1 (graphCell base.carrier f)
    rw [prefixProjection_graphCell]

end SplitCellOf

end LeanOMIN
