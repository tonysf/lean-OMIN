import LeanOMIN.Chapter3.FiberDimensionFormula

open Set

namespace LeanOMIN

namespace OMinStructure

/-- Values whose fiber in the domain of a map has prescribed dimension. -/
def mapFiberDimensionLevel (S : OMinStructure) {n m : ℕ} (A : Set (Rn n))
    (f : Rn n → Rn m) (d : WithBot ℕ) : Set (Rn m) :=
  {y | S.dim {x ∈ A | f x = y} = d}

/-- Coste, Exercise 3.20. The fiber-dimension locus of a definable map is
definable, and its dimension adds to the common fiber dimension. -/
theorem mapFiberDimensionLevel_spec (S : OMinStructure) {n m : ℕ}
    {A : Set (Rn n)} {f : Rn n → Rn m} (hA : S.Definable A)
    (hf : S.DefinableMap A f) (d : WithBot ℕ) :
    let Y := S.mapFiberDimensionLevel A f d
    S.Definable Y ∧ S.dim {x ∈ A | f x ∈ Y} = S.dim Y + d := by
  let g : Rn n → Rn (m + n) := fun x => Fin.append (f x) x
  let G := g '' A
  let Y := S.mapFiberDimensionLevel A f d
  let U := {x ∈ A | f x ∈ Y}
  have hId : S.DefinableMap A (fun x : Rn n => x) :=
    S.definableMap_coordinateEmbedding (Function.Embedding.refl (Fin n)) hA
  have hg : S.DefinableMap A g := definableMap_append hf hId
  have hG : S.Definable G := S.definable_image hg
  have hFiber (y : Rn m) : coordinateFiber y G = {x ∈ A | f x = y} := by
    ext x
    change Fin.append y x ∈ g '' A ↔ x ∈ A ∧ f x = y
    constructor
    · rintro ⟨z, hz, he⟩
      have h := congrArg (splitAtEquiv m n) he
      simp only [g, splitAtEquiv_fin_append] at h
      have hzx : z = x := congrArg Prod.snd h
      subst z
      exact ⟨hz, congrArg Prod.fst h⟩
    · rintro ⟨hx, hfx⟩
      exact ⟨x, hx, by simp only [g, hfx]⟩
  have hY : S.Definable Y := by
    change S.Definable {y | S.dim {x ∈ A | f x = y} = d}
    simp only [← hFiber]
    exact S.definable_dim_coordinateFiber_eq hG d
  have hU : S.Definable U := S.definable_preimageOn hf hY
  have hImage : g '' U = G ∩ rawProdSet m n Y univ := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.1, rfl⟩, mem_rawProdSet.mpr (by
        simpa only [g, splitAtEquiv_fin_append] using And.intro hx.2 (mem_univ x))⟩
    · rintro ⟨⟨x, hx, rfl⟩, h⟩
      have hYx : f x ∈ Y := by
        simpa only [g, splitAtEquiv_fin_append] using (mem_rawProdSet.mp h).1
      exact ⟨x, ⟨hx, hYx⟩, rfl⟩
  have hInj : Function.Injective g := by
    intro x y he
    have h := congrArg (fun z => (splitAtEquiv m n z).2) he
    simpa only [g, splitAtEquiv_fin_append] using h
  have hRestr : S.DefinableMap U g := S.definable_restrict (fun _ hx => hx.1) hU hg
  refine ⟨hY, ?_⟩
  change S.dim U = S.dim Y + d
  rw [← dim_image_eq hRestr hInj.injOn, hImage]
  exact S.dim_inter_rawProdSet_univ_of_const_coordinateFiberDim hG hY
    (fun y hy => by rw [hFiber]; exact hy)

/-- For a natural fiber dimension and a nonempty preimage of the dimension
locus, the dimension formula can also be stated using natural subtraction. -/
theorem dim_mapFiberDimensionLevel_eq_sub (S : OMinStructure) {n m d k : ℕ}
    {A : Set (Rn n)} {f : Rn n → Rn m} (hA : S.Definable A)
    (hf : S.DefinableMap A f)
    (hDim : S.dim {x ∈ A | f x ∈ S.mapFiberDimensionLevel A f d} = (k : WithBot ℕ)) :
    S.dim (S.mapFiberDimensionLevel A f d) = ((k - d : ℕ) : WithBot ℕ) := by
  let Y := S.mapFiberDimensionLevel A f d
  have hFormula : S.dim {x ∈ A | f x ∈ Y} = S.dim Y + (d : WithBot ℕ) :=
    (S.mapFiberDimensionLevel_spec hA hf d).2
  change S.dim {x ∈ A | f x ∈ Y} = (k : WithBot ℕ) at hDim
  rw [hDim] at hFormula
  have hY : Y.Nonempty := by
    by_contra hNo
    rw [not_nonempty_iff_eq_empty.mp hNo] at hFormula
    simp at hFormula
  obtain ⟨j, hj, _⟩ := exists_dim_eq (S := S) hY
  rw [hj] at hFormula
  have hkj : k = j + d := WithBot.coe_injective hFormula
  change S.dim Y = _
  simpa [hkj] using hj

end OMinStructure

end LeanOMIN
