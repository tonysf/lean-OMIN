import LeanOMIN.Chapter3.DefinablePaths
import LeanOMIN.Chapter3.FiberDimensionFormula
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Fintype.Pi

open Set Function Polynomial

namespace LeanOMIN

namespace OMinStructure

private theorem definableMap_pow {S : OMinStructure} {α : Type} [RnEncoding α]
    {A : Set α} {f : α → ℝ} (hA : DefinableSetOf S.Definable A)
    (hf : S.DefinableMap A f) (k : ℕ) : S.DefinableMap A (fun x => f x ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using S.definable_const A (1 : ℝ) hA
  | succ k ih => simpa only [pow_succ] using definableMap_mul ih hf

private theorem definableMap_sum {S : OMinStructure} {α ι : Type} [RnEncoding α]
    {A : Set α} (hA : DefinableSetOf S.Definable A) (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, S.DefinableMap A (f i)) : S.DefinableMap A (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using S.definable_const A (0 : ℝ) hA
  | insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using definableMap_add hfi hfs

/-- Evaluating a real polynomial at a definable scalar map is definable. -/
theorem definableMap_polynomialEval {S : OMinStructure} {α : Type} [RnEncoding α]
    {A : Set α} {f : α → ℝ} (hA : DefinableSetOf S.Definable A)
    (hf : S.DefinableMap A f) (p : ℝ[X]) : S.DefinableMap A (fun x => p.eval (f x)) := by
  refine p.induction_on' (fun p q hp hq => ?_) (fun k a => ?_)
  · simpa only [Polynomial.eval_add] using definableMap_add hp hq
  · simpa only [Polynomial.eval_monomial] using
      definableMap_mul (S.definable_const A a hA) (definableMap_pow hA hf k)

private theorem definableMap_polynomialVectorEval {S : OMinStructure} {α : Type} [RnEncoding α]
    {A : Set α} {f : α → ℝ} {n : ℕ} (hA : DefinableSetOf S.Definable A)
    (hf : S.DefinableMap A f) (p : Fin n → ℝ[X]) :
    S.DefinableMap A (fun x i => (p i).eval (f x)) :=
  S.definableMap_of_coordinateRn hA fun i => definableMap_polynomialEval hA hf (p i)

private theorem definableMap_vectorAdd {S : OMinStructure} {α : Type} [RnEncoding α]
    {A : Set α} {n : ℕ} {f g : α → Rn n} (hA : DefinableSetOf S.Definable A)
    (hf : S.DefinableMap A f) (hg : S.DefinableMap A g) :
    S.DefinableMap A (fun x => f x + g x) :=
  S.definableMap_of_coordinateRn hA fun i =>
    definableMap_add
      (S.definable_comp hf (S.definableCoordinateEval i) (mapsTo_univ _ _))
      (S.definable_comp hg (S.definableCoordinateEval i) (mapsTo_univ _ _))

private theorem definableMap_vectorSub {S : OMinStructure} {α : Type} [RnEncoding α]
    {A : Set α} {n : ℕ} {f g : α → Rn n} (hA : DefinableSetOf S.Definable A)
    (hf : S.DefinableMap A f) (hg : S.DefinableMap A g) :
    S.DefinableMap A (fun x => f x - g x) :=
  S.definableMap_of_coordinateRn hA fun i =>
    definableMap_sub
      (S.definable_comp hf (S.definableCoordinateEval i) (mapsTo_univ _ _))
      (S.definable_comp hg (S.definableCoordinateEval i) (mapsTo_univ _ _))

end OMinStructure

/-- The triangular polynomial automorphism `(x,t) ↦ (x - p(t),t)`. -/
noncomputable def polynomialShear {n : ℕ} (p : Fin n → ℝ[X]) : Rn (n + 1) ≃ Rn (n + 1) :=
  (splitAtEquiv n 1).trans
    (({ toFun := fun (x, t) => (x - fun i => (p i).eval (rn1ToScalar t), t)
        invFun := fun (x, t) => (x + fun i => (p i).eval (rn1ToScalar t), t)
        left_inv := fun (x, t) => by simp
        right_inv := fun (x, t) => by simp } : Rn n × Rn 1 ≃ Rn n × Rn 1).trans
      (splitAtEquiv n 1).symm)

@[simp] theorem polynomialShear_apply_append {n : ℕ} (p : Fin n → ℝ[X]) (x : Rn n) (t : Rn 1) :
    polynomialShear p (Fin.append x t) =
      Fin.append (x - fun i => (p i).eval (rn1ToScalar t)) t := by
  simp [polynomialShear]

@[simp] theorem polynomialShear_symm_apply_append {n : ℕ}
    (p : Fin n → ℝ[X]) (x : Rn n) (t : Rn 1) :
    (polynomialShear p).symm (Fin.append x t) =
      Fin.append (x + fun i => (p i).eval (rn1ToScalar t)) t := by
  simp [polynomialShear]

theorem OMinStructure.definableMap_polynomialShear (S : OMinStructure) {n : ℕ} (p : Fin n → ℝ[X]) :
    S.DefinableMap univ (polynomialShear p) := by
  have hU : DefinableSetOf S.Definable (univ : Set (Rn (n + 1))) := S.definable_univ
  have hx : S.DefinableMap (univ : Set (Rn (n + 1))) (fun z => (splitAtEquiv n 1 z).1) :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb 1) S.definable_univ
  have ht : S.DefinableMap (univ : Set (Rn (n + 1))) (fun z => (splitAtEquiv n 1 z).2) :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb n) S.definable_univ
  have ht' : S.DefinableMap (univ : Set (Rn (n + 1)))
      (fun z => rn1ToScalar (splitAtEquiv n 1 z).2) :=
    S.definableCoordinateEval (Fin.last n)
  have he := OMinStructure.definableMap_polynomialVectorEval hU ht' p
  convert definableMap_append (OMinStructure.definableMap_vectorSub hU hx he) ht using 1
  funext z
  simp [polynomialShear]

theorem OMinStructure.definableMap_polynomialShear_symm (S : OMinStructure)
    {n : ℕ} (p : Fin n → ℝ[X]) : S.DefinableMap univ (polynomialShear p).symm := by
  have hU : DefinableSetOf S.Definable (univ : Set (Rn (n + 1))) := S.definable_univ
  have hx : S.DefinableMap (univ : Set (Rn (n + 1))) (fun z => (splitAtEquiv n 1 z).1) :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb 1) S.definable_univ
  have ht : S.DefinableMap (univ : Set (Rn (n + 1))) (fun z => (splitAtEquiv n 1 z).2) :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb n) S.definable_univ
  have ht' : S.DefinableMap (univ : Set (Rn (n + 1)))
      (fun z => rn1ToScalar (splitAtEquiv n 1 z).2) :=
    S.definableCoordinateEval (Fin.last n)
  have he := OMinStructure.definableMap_polynomialVectorEval hU ht' p
  convert definableMap_append (OMinStructure.definableMap_vectorAdd hU hx he) ht using 1
  funext z
  simp [polynomialShear]

/-- The coefficient vector of a polynomial of degree at most `m`. -/
noncomputable def polynomialOfCoefficients {m : ℕ} (a : Rn (m + 1)) : ℝ[X] :=
  ∑ i : Fin (m + 1), Polynomial.monomial i.val (a i)

theorem polynomialOfCoefficients_eval {m : ℕ} (a : Rn (m + 1)) (t : ℝ) :
    (polynomialOfCoefficients a).eval t = ∑ i : Fin (m + 1), a i * t ^ i.val := by
  simp only [polynomialOfCoefficients, Polynomial.eval_finset_sum, Polynomial.eval_monomial]

theorem polynomialOfCoefficients_natDegree_le {m : ℕ} (a : Rn (m + 1)) :
    (polynomialOfCoefficients a).natDegree ≤ m := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)

private theorem polynomialOfCoefficients_coeff {m : ℕ} (a : Rn (m + 1)) (i : Fin (m + 1)) :
    (polynomialOfCoefficients a).coeff i.val = a i := by
  rw [polynomialOfCoefficients, Polynomial.finset_sum_coeff]
  refine Finset.sum_eq_single i (fun j _ hji => ?_) (fun hi => (hi (Finset.mem_univ _)).elim) |>.trans
    (Polynomial.coeff_monomial_same _ _)
  exact Polynomial.coeff_monomial_of_ne _ (fun h => hji (Fin.ext h.symm))

private theorem polynomialOfCoefficients_injective {m : ℕ} :
    Injective (polynomialOfCoefficients (m := m)) := by
  intro a b hab
  funext i
  rw [← polynomialOfCoefficients_coeff a, ← polynomialOfCoefficients_coeff b, hab]

private theorem OMinStructure.definableMap_coefficientsEval {S : OMinStructure} {α : Type}
    [RnEncoding α] {m : ℕ} {A : Set α} {a : α → Rn (m + 1)} {t : α → ℝ}
    (hA : DefinableSetOf S.Definable A) (ha : S.DefinableMap A a) (ht : S.DefinableMap A t) :
    S.DefinableMap A (fun x => (polynomialOfCoefficients (a x)).eval (t x)) := by
  simp only [polynomialOfCoefficients_eval]
  exact definableMap_sum hA Finset.univ fun i _ => definableMap_mul
    (S.definable_comp ha (S.definableCoordinateEval i) (mapsTo_univ _ _)) (definableMap_pow hA ht i.val)

private theorem finite_iff_dim_lt_one {S : OMinStructure} {d : ℕ} {A : Set (Rn d)}
    (hA : S.Definable A) : A.Finite ↔ S.dim A < (1 : WithBot ℕ) := by
  rw [lt_iff_not_ge]
  simpa only [Set.Infinite, not_not] using
    (not_congr ((OMinStructure.coe_le_dim_iff (d := 1)).trans
      (S.injectsRn_one_iff_infinite hA))).symm

/-- The parameter locus of infinite fibers in the last coordinate. -/
private def infiniteFinalFibers {d : ℕ} (A : Set (Rn (d + 1))) : Set (Rn d) :=
  {x | (coordinateFiber x A).Infinite}

private theorem infiniteFinalFibers_eq_dimensionLevel {S : OMinStructure} {d : ℕ}
    {A : Set (Rn (d + 1))} (hA : S.Definable A) :
    infiniteFinalFibers A = {x | S.dim (coordinateFiber x A) = (1 : WithBot ℕ)} := by
  ext x
  change ¬ (coordinateFiber x A).Finite ↔ S.dim (coordinateFiber x A) = (1 : WithBot ℕ)
  rw [finite_iff_dim_lt_one (S.definableCoordinateFiber hA x), not_lt]
  exact ⟨le_antisymm OMinStructure.dim_le_ambient, fun h => h.ge⟩

private theorem OMinStructure.definable_infiniteFinalFibers (S : OMinStructure) {d : ℕ}
    {A : Set (Rn (d + 1))} (hA : S.Definable A) : S.Definable (infiniteFinalFibers A) := by
  rw [infiniteFinalFibers_eq_dimensionLevel hA]
  exact S.definable_dim_coordinateFiber_eq hA 1

private theorem OMinStructure.dim_infiniteFinalFibers_lt (S : OMinStructure) {d : ℕ}
    {A : Set (Rn (d + 1))} (hA : S.Definable A) (hDim : S.dim A < ((d + 1 : ℕ) : WithBot ℕ)) :
    S.dim (infiniteFinalFibers A) < (d : WithBot ℕ) := by
  have hFormula := S.dim_inter_fiberDimensionLevel hA (1 : WithBot ℕ)
  dsimp only at hFormula
  rw [← infiniteFinalFibers_eq_dimensionLevel hA] at hFormula
  have hLe : S.dim (infiniteFinalFibers A) + 1 ≤ S.dim A :=
    hFormula ▸ OMinStructure.dim_mono inter_subset_left
  by_contra! hBad
  apply hDim.not_ge
  have hAdd := (add_le_add_left hBad (1 : WithBot ℕ)).trans hLe
  simpa only [WithBot.coe_add] using hAdd

private theorem open_rn1_infinite {V : Set (Rn 1)} (hV : IsOpen V) (hne : V.Nonempty) :
    V.Infinite := by
  have hc : Continuous scalarToRn1 := continuous_pi fun _ => continuous_id
  have hne' : (scalarToRn1 ⁻¹' V).Nonempty := by
    obtain ⟨t, ht⟩ := hne
    exact ⟨rn1ToScalar t, by simpa only [mem_preimage, scalarToRn1_rn1ToScalar] using ht⟩
  obtain ⟨a, b, hab, hI⟩ := (hV.preimage hc).exists_Ioo_subset hne'
  exact ((Set.Ioo_infinite hab).image (f := scalarToRn1) realEquivRn1.injective.injOn).mono
    (image_subset_iff.mpr hI)

private theorem OMinStructure.dim_lt_of_dim_infiniteFinalFibers_lt (S : OMinStructure) {d : ℕ}
    {A : Set (Rn (d + 1))} (hA : S.Definable A)
    (hDim : S.dim (infiniteFinalFibers A) < (d : WithBot ℕ)) :
    S.dim A < ((d + 1 : ℕ) : WithBot ℕ) := by
  apply (S.dim_lt_ambient_iff hA).mpr
  by_contra! hNe
  obtain ⟨z, hz⟩ := hNe
  let e := Fin.appendHomeomorph (X := ℝ) d 1
  obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective z
  have hO : IsOpen (e ⁻¹' interior A) := isOpen_interior.preimage e.continuous
  obtain ⟨U, V, hU, hV, ha, hb, hUV⟩ := isOpen_prod_iff.mp hO a b hz
  have hSub : U ⊆ infiniteFinalFibers A := by
    intro x hx
    apply (open_rn1_infinite hV ⟨b, hb⟩).mono
    intro y hy
    change Fin.append x y ∈ A
    exact interior_subset (hUV (mk_mem_prod hx hy))
  have hEmpty := (S.dim_lt_ambient_iff (S.definable_infiniteFinalFibers hA)).mp hDim
  simpa only [hEmpty, mem_empty_iff_false] using interior_maximal hSub hU ha

private theorem OMinStructure.dim_le_of_finite_coordinateFibers (S : OMinStructure) {m n : ℕ}
    {A : Set (Rn (m + n))} (hA : S.Definable A)
    (hFinite : ∀ a, (coordinateFiber a A).Finite) : S.dim A ≤ (m : WithBot ℕ) := by
  let X := {a | S.dim (coordinateFiber a A) = (0 : WithBot ℕ)}
  have hEq : A = A ∩ rawProdSet m n X univ := by
    apply subset_antisymm ?_ inter_subset_left
    intro z hz
    obtain ⟨⟨a, y⟩, rfl⟩ := (splitAtEquiv m n).symm.surjective z
    rw [splitAtEquiv_symm_apply] at hz ⊢
    have ha : a ∈ X := (S.dim_eq_zero_iff (S.definableCoordinateFiber hA a)).mpr
      ⟨⟨y, hz⟩, hFinite a⟩
    exact ⟨hz, mem_rawProdSet.mpr (by
      rw [splitAtEquiv_fin_append]
      exact ⟨ha, mem_univ y⟩)⟩
  have hFormula := S.dim_inter_fiberDimensionLevel hA (0 : WithBot ℕ)
  change S.dim (A ∩ rawProdSet m n X univ) = S.dim X + 0 at hFormula
  rw [congrArg (S.dim) hEq, hFormula, add_zero]
  exact OMinStructure.dim_le_ambient

private theorem coefficients_eq_of_eval_eq {m : ℕ} {a b : Rn (m + 1)}
    {t : Fin (m + 1) → ℝ} (ht : Injective t)
    (hEval : ∀ i, (polynomialOfCoefficients a).eval (t i) = (polynomialOfCoefficients b).eval (t i)) :
    a = b := by
  apply polynomialOfCoefficients_injective
  by_contra hNe
  let p := polynomialOfCoefficients a - polynomialOfCoefficients b
  have hp : p ≠ 0 := sub_ne_zero.mpr hNe
  let T := Finset.univ.map (⟨t, ht⟩ : Fin (m + 1) ↪ ℝ)
  have hRoots : T.val ⊆ p.roots := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_val.mp hx)
    exact (Polynomial.mem_roots hp).mpr (by simp [p, Polynomial.IsRoot, hEval i])
  have hCard := Polynomial.card_le_degree_of_subset_roots hRoots
  have hDegree : p.natDegree ≤ m := by
    simpa only [max_self] using Polynomial.natDegree_sub_le_of_le
      (polynomialOfCoefficients_natDegree_le a) (polynomialOfCoefficients_natDegree_le b)
  have h := hCard.trans hDegree
  simp only [T, Finset.card_map, Finset.card_univ, Fintype.card_fin] at h
  omega

private def polynomialHit {A : Set (Rn (1 + 1))} (p : ℝ[X]) : Set ℝ :=
  {t | Fin.append (scalarToRn1 t) (scalarToRn1 (p.eval t)) ∈ A}

private theorem OMinStructure.definable_polynomialHit (S : OMinStructure)
    {A : Set (Rn (1 + 1))} (hA : S.Definable A) (p : ℝ[X]) :
    DefinableSetOf S.Definable (polynomialHit (A := A) p) := by
  have hAll : DefinableSetOf S.Definable (univ : Set (Rn 1)) := S.definable_univ
  have hid : S.DefinableMap (univ : Set (Rn 1)) (fun t => t) :=
    S.definableMap_coordinateEmbedding (Function.Embedding.refl (Fin 1)) hAll
  have hEval : S.DefinableMap (univ : Set (Rn 1)) (fun t => p.eval (rn1ToScalar t)) :=
    definableMap_polynomialEval hAll (S.definableCoordinateEval 0) p
  have hG := definableMap_append hid (S.definableMap_scalarToRn1_iff.mpr hEval)
  change S.Definable (encodeSet ℝ _)
  convert S.definable_preimageOn hG hA using 1
  ext t
  change Fin.append (scalarToRn1 (rn1ToScalar t)) (scalarToRn1 (p.eval (rn1ToScalar t))) ∈ A ↔
    t ∈ univ ∧ Fin.append t (scalarToRn1 (p.eval (rn1ToScalar t))) ∈ A
  simp only [scalarToRn1_rn1ToScalar, mem_univ, true_and]

private theorem finite_coefficients_on_interval {m : ℕ} {A : Set (Rn (1 + 1))}
    (hThin : (infiniteFinalFibers A).Finite) {r s : ℝ} (hrs : r < s) :
    {a : Rn (m + 1) | Ioo r s ⊆ polynomialHit (A := A) (polynomialOfCoefficients a)}.Finite := by
  let E := scalarToRn1 ⁻¹' infiniteFinalFibers A
  have hE : E.Finite := hThin.preimage realEquivRn1.injective.injOn
  have hMany : (Ioo r s \ E).Infinite := (Set.Ioo_infinite hrs).diff hE
  letI : Infinite ↑(Ioo r s \ E) := hMany.to_subtype
  let t (i : Fin (m + 1)) := (Infinite.natEmbedding ↑(Ioo r s \ E) i.val).val
  have ht : Injective t := fun _ _ h =>
    Fin.ext ((Infinite.natEmbedding ↑(Ioo r s \ E)).injective (Subtype.ext h))
  have htI (i : Fin (m + 1)) : t i ∈ Ioo r s \ E :=
    (Infinite.natEmbedding ↑(Ioo r s \ E) i.val).property
  let X (i : Fin (m + 1)) := coordinateFiber (scalarToRn1 (t i)) A
  have hX (i) : (X i).Finite := by
    by_contra hInf
    exact (htI i).2 hInf
  let eval (a : Rn (m + 1)) (i : Fin (m + 1)) :=
    scalarToRn1 ((polynomialOfCoefficients a).eval (t i))
  have hEval : Injective eval := fun a b hab =>
    coefficients_eq_of_eval_eq ht fun i => congrArg rn1ToScalar (congrFun hab i)
  apply ((Set.Finite.pi' hX).preimage hEval.injOn).subset
  exact fun a ha i => ha (htI i).1

private theorem OMinStructure.countable_infinitePolynomialHits (S : OMinStructure) {m : ℕ}
    {A : Set (Rn (1 + 1))} (hA : S.Definable A) (hDim : S.dim A < (2 : WithBot ℕ)) :
    {a : Rn (m + 1) | (polynomialHit (A := A) (polynomialOfCoefficients a)).Infinite}.Countable := by
  have hThin : (infiniteFinalFibers A).Finite :=
    (finite_iff_dim_lt_one (S.definable_infiniteFinalFibers hA)).mpr (S.dim_infiniteFinalFibers_lt hA hDim)
  let C (r : ℚ × ℚ) := {a : Rn (m + 1) | (r.1 : ℝ) < r.2 ∧
    Ioo (r.1 : ℝ) r.2 ⊆ polynomialHit (A := A) (polynomialOfCoefficients a)}
  have hC (r : ℚ × ℚ) : (C r).Countable := by
    by_cases h : (r.1 : ℝ) < r.2
    · exact (finite_coefficients_on_interval hThin h).countable.mono (fun _ ha => ha.2)
    · apply countable_empty.mono
      exact fun _ ha => False.elim (h ha.1)
  apply (countable_iUnion hC).mono
  intro a ha
  obtain ⟨s, t, hst, hI⟩ := S.definableInfiniteSubsetRealContainsIoo
    (S.definable_polynomialHit hA (polynomialOfCoefficients a)) ha
  obtain ⟨r, hsr, hrt⟩ := exists_rat_btwn hst
  obtain ⟨q, hrq, hqt⟩ := exists_rat_btwn hrt
  exact mem_iUnion.mpr ⟨(r, q), hrq, (Ioo_subset_Ioo hsr.le hqt.le).trans hI⟩

private theorem OMinStructure.finite_of_definable_countable (S : OMinStructure) {d : ℕ}
    {A : Set (Rn d)} (hA : S.Definable A) (hCount : A.Countable) : A.Finite := by
  by_contra hInf
  obtain ⟨f, _, hinj, hmap⟩ := (S.injectsRn_one_iff_infinite hA).mpr hInf
  have hCountRn := hmap.countable_of_injOn hinj hCount
  apply Cardinal.not_countable_real
  apply (hCountRn.image rn1ToScalar).mono
  intro t _
  exact ⟨scalarToRn1 t, mem_univ _, rfl⟩

private def polynomialHitFamily {m : ℕ} (W : Set (Rn (m + (1 + 1)))) :
    Set (Rn ((m + (m + 1)) + 1)) :=
  {z | let b := splitAtEquiv (m + (m + 1)) 1 z
       let p := splitAtEquiv m (m + 1) b.1
       Fin.append p.1 (Fin.append b.2
         (scalarToRn1 ((polynomialOfCoefficients p.2).eval (rn1ToScalar b.2)))) ∈ W}

private theorem OMinStructure.definable_polynomialHitFamily (S : OMinStructure)
    {m : ℕ} {W : Set (Rn (m + (1 + 1)))} (hW : S.Definable W) :
    S.Definable (polynomialHitFamily W) := by
  let d := m + (m + 1)
  let A : Set (Rn (d + 1)) := univ
  have hA : DefinableSetOf S.Definable A := S.definable_univ
  have hs : S.DefinableMap A (fun z => (splitAtEquiv m (m + 1) (splitAtEquiv d 1 z).1).1) :=
    S.definableMap_coordinateEmbedding ((Fin.castAddEmb (m + 1)).trans (Fin.castAddEmb 1)) hA
  have ha : S.DefinableMap A (fun z => (splitAtEquiv m (m + 1) (splitAtEquiv d 1 z).1).2) :=
    S.definableMap_coordinateEmbedding ((Fin.natAddEmb m).trans (Fin.castAddEmb 1)) hA
  have ht : S.DefinableMap A (fun z => (splitAtEquiv d 1 z).2) :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb d) hA
  have ht' : S.DefinableMap A (fun z => rn1ToScalar (splitAtEquiv d 1 z).2) :=
    S.definableCoordinateEval (Fin.last d)
  have he := definableMap_coefficientsEval hA ha ht'
  have hg := definableMap_append hs (definableMap_append ht (S.definableMap_scalarToRn1_iff.mpr he))
  simpa only [A, polynomialHitFamily, d, mem_univ, true_and] using S.definable_preimageOn hg hW

private theorem coordinateFiber_infinitePolynomialHits {m : ℕ} (W : Set (Rn (m + (1 + 1))))
    (s : Rn m) : coordinateFiber s (infiniteFinalFibers (polynomialHitFamily W)) =
      {a | (polynomialHit (A := coordinateFiber s W) (polynomialOfCoefficients a)).Infinite} := by
  ext a
  change (coordinateFiber (Fin.append s a) (polynomialHitFamily W)).Infinite ↔
    (polynomialHit (A := coordinateFiber s W) (polynomialOfCoefficients a)).Infinite
  have hF : coordinateFiber (Fin.append s a) (polynomialHitFamily W) =
      rn1ToScalar ⁻¹' polynomialHit (A := coordinateFiber s W) (polynomialOfCoefficients a) := by
    ext t
    simp [coordinateFiber, polynomialHitFamily, polynomialHit]
  rw [hF]
  exact ⟨fun h hf => h (hf.preimage realEquivRn1.symm.injective.injOn),
    fun h => h.preimage (fun t _ => ⟨scalarToRn1 t, rfl⟩)⟩

private theorem OMinStructure.exists_polynomial_finite_hits_plane (S : OMinStructure)
    {m : ℕ} {W : Set (Rn (m + (1 + 1)))} (hW : S.Definable W)
    (hThin : ∀ s, S.dim (coordinateFiber s W) < (2 : WithBot ℕ)) :
    ∃ p : ℝ[X], p.natDegree ≤ m ∧ ∀ s, (polynomialHit (A := coordinateFiber s W) p).Finite := by
  let B := infiniteFinalFibers (polynomialHitFamily W)
  have hB : S.Definable B := S.definable_infiniteFinalFibers (S.definable_polynomialHitFamily hW)
  have hFinite (s : Rn m) : (coordinateFiber s B).Finite := by
    apply S.finite_of_definable_countable (S.definableCoordinateFiber hB s)
    rw [coordinateFiber_infinitePolynomialHits]
    exact S.countable_infinitePolynomialHits (S.definableCoordinateFiber hW s) (hThin s)
  let proj (z : Rn (m + (m + 1))) := (splitAtEquiv m (m + 1) z).2
  have hProj : S.DefinableMap B proj :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb m) hB
  have hDim := (S.dim_image_le hProj).trans (S.dim_le_of_finite_coordinateFibers hB hFinite)
  have hNe : proj '' B ≠ univ := by
    intro h
    rw [h, S.dim_univ] at hDim
    exact Nat.not_succ_le_self m (WithBot.coe_le_coe.mp hDim)
  obtain ⟨a, ha⟩ := nonempty_compl.mpr hNe
  refine ⟨polynomialOfCoefficients a, polynomialOfCoefficients_natDegree_le a, ?_⟩
  intro s
  by_contra hInf
  apply ha
  have hab : a ∈ coordinateFiber s B := by
    rw [coordinateFiber_infinitePolynomialHits]
    exact hInf
  exact ⟨Fin.append s a, hab, by simp [proj]⟩

private theorem append_assoc_final {m n : ℕ} (s : Rn m) (x : Rn n) (t : Rn 1) :
    Fin.append (Fin.append s x) t = Fin.append s (Fin.append x t) := by
  simpa using Fin.append_assoc s x t

private theorem coordinateFiber_infiniteFinalFibers {m d : ℕ}
    (W : Set (Rn (m + (d + 1)))) (s : Rn m) :
    coordinateFiber s (infiniteFinalFibers (d := m + d) W) =
      infiniteFinalFibers (coordinateFiber s W) := by
  ext x
  change (coordinateFiber (n := 1) (Fin.append s x) W).Infinite ↔
    (coordinateFiber x (coordinateFiber s W)).Infinite
  have he : coordinateFiber (n := 1) (Fin.append s x) W = coordinateFiber x (coordinateFiber s W) := by
    ext y
    change Fin.append (Fin.append s x) y ∈ W ↔ Fin.append s (Fin.append x y) ∈ W
    rw [append_assoc_final]
  rw [he]

private def planarPolynomialSection {m n : ℕ} (W : Set (Rn (m + ((1 + n) + 1))))
    (p : Fin n → ℝ[X]) : Set (Rn (m + (1 + 1))) :=
  {z | let b := splitAtEquiv (m + 1) 1 z
       let q := splitAtEquiv m 1 b.1
       Fin.append q.1 (Fin.append
         (Fin.append q.2 (fun i => (p i).eval (rn1ToScalar q.2))) b.2) ∈ W}

@[simp] private theorem mem_planarPolynomialSection_append {m n : ℕ}
    {W : Set (Rn (m + ((1 + n) + 1)))} {p : Fin n → ℝ[X]} (s : Rn m) (t y : Rn 1) :
    Fin.append s (Fin.append t y) ∈ planarPolynomialSection W p ↔
      Fin.append s (Fin.append (Fin.append t (fun i => (p i).eval (rn1ToScalar t))) y) ∈ W := by
  rw [← append_assoc_final s t y]
  simp only [planarPolynomialSection, mem_setOf_eq, splitAtEquiv_fin_append]

private theorem OMinStructure.definable_planarPolynomialSection (S : OMinStructure)
    {m n : ℕ} {W : Set (Rn (m + ((1 + n) + 1)))} (hW : S.Definable W) (p : Fin n → ℝ[X]) :
    S.Definable (planarPolynomialSection W p) := by
  let A : Set (Rn ((m + 1) + 1)) := univ
  have hA : DefinableSetOf S.Definable A := S.definable_univ
  have hs : S.DefinableMap A (fun z => (splitAtEquiv m 1 (splitAtEquiv (m + 1) 1 z).1).1) :=
    S.definableMap_coordinateEmbedding ((Fin.castAddEmb 1).trans (Fin.castAddEmb 1)) hA
  have ht : S.DefinableMap A (fun z => (splitAtEquiv m 1 (splitAtEquiv (m + 1) 1 z).1).2) :=
    S.definableMap_coordinateEmbedding ((Fin.natAddEmb m).trans (Fin.castAddEmb 1)) hA
  have ht' : S.DefinableMap A
      (fun z => rn1ToScalar (splitAtEquiv m 1 (splitAtEquiv (m + 1) 1 z).1).2) :=
    S.definableCoordinateEval (Fin.castAdd 1 (Fin.last m))
  have hy : S.DefinableMap A (fun z => (splitAtEquiv (m + 1) 1 z).2) :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb (m + 1)) hA
  have he := definableMap_polynomialVectorEval hA ht' p
  have hg := definableMap_append hs (definableMap_append (definableMap_append ht he) hy)
  simpa only [A, planarPolynomialSection, mem_univ, true_and] using S.definable_preimageOn hg hW

/-- Coste's Lemma 4.1. A definable family with lower-dimensional fibers admits
a single polynomial curve of degree at most the parameter dimension, meeting
each fiber in finitely many parameter values. -/
theorem OMinStructure.exists_polynomialCurve_finite_hits (S : OMinStructure)
    {m n : ℕ} {W : Set (Rn (m + (1 + n)))} (hW : S.Definable W)
    (hThin : ∀ s, S.dim (coordinateFiber s W) < ((1 + n : ℕ) : WithBot ℕ)) :
    ∃ p : Fin n → ℝ[X], (∀ i, (p i).natDegree ≤ m) ∧ ∀ s : Rn m,
      {t : ℝ | Fin.append s (Fin.append (scalarToRn1 t) (fun i => (p i).eval t)) ∈ W}.Finite := by
  induction n with
  | zero =>
    let p : Fin 0 → ℝ[X] := fun i => Fin.elim0 i
    refine ⟨p, fun i => Fin.elim0 i, fun s => ?_⟩
    let X : Set (Rn 1) := coordinateFiber (n := 1) s W
    have hFinite : X.Finite := (finite_iff_dim_lt_one (S.definableCoordinateFiber hW s)).mpr (hThin s)
    let f (t : ℝ) := Fin.append (scalarToRn1 t) (fun i => (p i).eval t)
    have hInj : Injective f := by
      intro a b hab
      have h := congrFun hab (Fin.castAdd 0 (0 : Fin 1))
      simpa only [Fin.append_left, scalarToRn1] using h
    change (f ⁻¹' X).Finite
    exact hFinite.preimage hInj.injOn
  | succ n ih =>
    let Z := infiniteFinalFibers (d := m + (1 + n)) W
    have hZ : S.Definable Z := S.definable_infiniteFinalFibers hW
    have hZdim (s : Rn m) :
        S.dim (coordinateFiber s Z) < ((1 + n : ℕ) : WithBot ℕ) := by
      rw [coordinateFiber_infiniteFinalFibers]
      exact S.dim_infiniteFinalFibers_lt (S.definableCoordinateFiber hW s) (hThin s)
    obtain ⟨p, hp, hFinite⟩ := ih hZ hZdim
    let M := planarPolynomialSection W p
    have hM : S.Definable M := S.definable_planarPolynomialSection hW p
    have hMdim (s : Rn m) : S.dim (coordinateFiber s M) < (2 : WithBot ℕ) := by
      have hMs := S.definableCoordinateFiber hM s
      apply S.dim_lt_of_dim_infiniteFinalFibers_lt hMs
      apply (finite_iff_dim_lt_one (S.definable_infiniteFinalFibers hMs)).mp
      have hEq : infiniteFinalFibers (coordinateFiber s M) =
          rn1ToScalar ⁻¹' {t : ℝ | Fin.append s
            (Fin.append (scalarToRn1 t) (fun i => (p i).eval t)) ∈ Z} := by
        ext t
        let x := Fin.append t (fun i => (p i).eval (rn1ToScalar t))
        have hF : coordinateFiber t (coordinateFiber s M) = coordinateFiber (n := 1) (Fin.append s x) W := by
          ext y
          change Fin.append s (Fin.append t y) ∈ planarPolynomialSection W p ↔
            Fin.append (Fin.append s x) y ∈ W
          rw [mem_planarPolynomialSection_append, append_assoc_final s x y]
        change (coordinateFiber t (coordinateFiber s M)).Infinite ↔
          (coordinateFiber (n := 1) (Fin.append s
            (Fin.append (scalarToRn1 (rn1ToScalar t)) (fun i => (p i).eval (rn1ToScalar t)))) W).Infinite
        rw [scalarToRn1_rn1ToScalar, hF]
      rw [hEq]
      exact (hFinite s).preimage realEquivRn1.symm.injective.injOn
    obtain ⟨q, hq, hHit⟩ := S.exists_polynomial_finite_hits_plane hM hMdim
    let v := Fin.append p (fun _ : Fin 1 => q)
    refine ⟨v, ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [v, Fin.append_left] using hp j
      · simpa only [v, Fin.append_right] using hq
    · intro s
      convert hHit s using 1
      ext t
      have hv : (fun i => (v i).eval t) =
          Fin.append (fun i => (p i).eval t) (scalarToRn1 (q.eval t)) := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp only [v, Fin.append_left]
        · simp only [v, Fin.append_right, scalarToRn1]
      change (Fin.append s (Fin.append (scalarToRn1 t) (fun i => (v i).eval t)) ∈ W) ↔
        Fin.append s (Fin.append (scalarToRn1 t) (scalarToRn1 (q.eval t))) ∈
          planarPolynomialSection W p
      rw [hv, mem_planarPolynomialSection_append, rn1ToScalar_scalarToRn1,
        append_assoc_final]

private def moveLastBlockFirst (n : ℕ) : Rn (n + 1) ≃ Rn (1 + n) :=
  (splitAtEquiv n 1).trans ((Equiv.prodComm _ _).trans (splitAtEquiv 1 n).symm)

@[simp] private theorem moveLastBlockFirst_symm_apply_append {n : ℕ} (x : Rn n) (r : Rn 1) :
    (moveLastBlockFirst n).symm (Fin.append r x) = Fin.append x r := by
  simp [moveLastBlockFirst]

private theorem OMinStructure.definableMap_moveLastBlockFirst (S : OMinStructure) {n : ℕ} :
    S.DefinableMap univ (moveLastBlockFirst n) := by
  have hx : S.DefinableMap (univ : Set (Rn (n + 1))) (fun z => (splitAtEquiv n 1 z).1) :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb 1) S.definable_univ
  have hr : S.DefinableMap (univ : Set (Rn (n + 1))) (fun z => (splitAtEquiv n 1 z).2) :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb n) S.definable_univ
  convert definableMap_append hr hx using 1
  funext z
  change (splitAtEquiv 1 n).symm ((splitAtEquiv n 1 z).2, (splitAtEquiv n 1 z).1) = _
  exact splitAtEquiv_symm_apply _ _

private def translatedFamily {q n : ℕ} (G : Set (Rn (q + (n + 1)))) :
    Set (Rn ((q + n) + (1 + n))) :=
  {z | let b := splitAtEquiv (q + n) (1 + n) z
       let tx := splitAtEquiv q n b.1
       let ry := splitAtEquiv 1 n b.2
       Fin.append tx.1 (Fin.append (tx.2 + ry.2) ry.1) ∈ G}

@[simp] private theorem fin_append_mem_translatedFamily {q n : ℕ}
    {G : Set (Rn (q + (n + 1)))} (t : Rn q) (y x : Rn n) (r : Rn 1) :
    Fin.append (Fin.append t y) (Fin.append r x) ∈ translatedFamily G ↔
      Fin.append t (Fin.append (y + x) r) ∈ G := by
  simp only [translatedFamily, mem_setOf_eq, splitAtEquiv_fin_append]

private theorem OMinStructure.definable_translatedFamily (S : OMinStructure)
    {q n : ℕ} {G : Set (Rn (q + (n + 1)))} (hG : S.Definable G) :
    S.Definable (translatedFamily G) := by
  let T := Rn ((q + n) + (1 + n))
  let b (z : T) := splitAtEquiv (q + n) (1 + n) z
  let tx (z : T) := splitAtEquiv q n (b z).1
  let ry (z : T) := splitAtEquiv 1 n (b z).2
  have hU : DefinableSetOf S.Definable (univ : Set T) := S.definable_univ
  have ht : S.DefinableMap (univ : Set T) (fun z => (tx z).1) :=
    S.definableMap_coordinateEmbedding ((Fin.castAddEmb n).trans (Fin.castAddEmb (1 + n))) hU
  have hy : S.DefinableMap (univ : Set T) (fun z => (tx z).2) :=
    S.definableMap_coordinateEmbedding ((Fin.natAddEmb q).trans (Fin.castAddEmb (1 + n))) hU
  have hr : S.DefinableMap (univ : Set T) (fun z => (ry z).1) :=
    S.definableMap_coordinateEmbedding ((Fin.castAddEmb n).trans (Fin.natAddEmb (q + n))) hU
  have hx : S.DefinableMap (univ : Set T) (fun z => (ry z).2) :=
    S.definableMap_coordinateEmbedding ((Fin.natAddEmb 1).trans (Fin.natAddEmb (q + n))) hU
  have hadd := definableMap_vectorAdd hU hy hx
  have hg := definableMap_append ht (definableMap_append hadd hr)
  simpa only [translatedFamily, T, b, tx, ry, mem_univ, true_and] using
    S.definable_preimageOn hg hG

private theorem OMinStructure.dim_coordinateFiber_translatedFamily (S : OMinStructure)
    {q n : ℕ} {G : Set (Rn (q + (n + 1)))} (hG : S.Definable G) (t : Rn q) (y : Rn n) :
    S.dim (coordinateFiber (Fin.append t y) (translatedFamily G)) = S.dim (coordinateFiber t G) := by
  let u := (polynomialShear (fun i => Polynomial.C (y i))).trans (moveLastBlockFirst n)
  have hu : S.DefinableMap (univ : Set (Rn (n + 1))) u := by
    change S.DefinableMap univ (moveLastBlockFirst n ∘
      polynomialShear (fun i => Polynomial.C (y i)))
    exact S.definable_comp (S.definableMap_polynomialShear _) S.definableMap_moveLastBlockFirst
      (mapsTo_univ _ _)
  have hImage : coordinateFiber (Fin.append t y) (translatedFamily G) =
      u '' coordinateFiber t G := by
    rw [Equiv.image_eq_preimage_symm]
    ext z
    obtain ⟨⟨r, x⟩, rfl⟩ := (splitAtEquiv 1 n).symm.surjective z
    rw [splitAtEquiv_symm_apply]
    have hInv : u.symm (Fin.append r x) = Fin.append (x + y) r := by
      change (polynomialShear (fun i => Polynomial.C (y i))).symm
        ((moveLastBlockFirst n).symm (Fin.append r x)) = _
      simp only [moveLastBlockFirst_symm_apply_append, polynomialShear_symm_apply_append,
        Polynomial.eval_C]
    change Fin.append (Fin.append t y) (Fin.append r x) ∈ translatedFamily G ↔
      Fin.append t (u.symm (Fin.append r x)) ∈ G
    rw [fin_append_mem_translatedFamily, hInv, add_comm x y]
  rw [hImage]
  exact S.dim_image_eq
    (S.definable_restrict (subset_univ _) (S.definableCoordinateFiber hG t) hu) u.injective.injOn

/-- Coste's Proposition 4.2. One triangular polynomial automorphism makes the
projection omitting the last coordinate finite-to-one on every member of a
definable family of lower-dimensional sets. -/
theorem OMinStructure.exists_polynomialShear_finite_coordinateFibers (S : OMinStructure)
    {q n : ℕ} {G : Set (Rn (q + (n + 1)))} (hG : S.Definable G)
    (hThin : ∀ t, S.dim (coordinateFiber t G) < ((n + 1 : ℕ) : WithBot ℕ)) :
    ∃ p : Fin n → ℝ[X], (∀ i, (p i).natDegree ≤ q + n) ∧ ∀ t y,
      (coordinateFiber y (polynomialShear p '' coordinateFiber t G)).Finite := by
  let W := translatedFamily G
  have hW : S.Definable W := S.definable_translatedFamily hG
  have hDim (s : Rn (q + n)) : S.dim (coordinateFiber s W) < ((1 + n : ℕ) : WithBot ℕ) := by
    obtain ⟨⟨t, y⟩, rfl⟩ := (splitAtEquiv q n).symm.surjective s
    rw [splitAtEquiv_symm_apply, S.dim_coordinateFiber_translatedFamily hG]
    simpa only [Nat.add_comm n 1] using hThin t
  obtain ⟨p, hp, hFinite⟩ := S.exists_polynomialCurve_finite_hits hW hDim
  refine ⟨p, hp, fun t y => ?_⟩
  let B : Set ℝ := {r | Fin.append (Fin.append t y)
    (Fin.append (scalarToRn1 r) (fun i => (p i).eval r)) ∈ W}
  have hEq : coordinateFiber y (polynomialShear p '' coordinateFiber t G) = rn1ToScalar ⁻¹' B := by
    rw [Equiv.image_eq_preimage_symm]
    ext r
    change Fin.append t ((polynomialShear p).symm (Fin.append y r)) ∈ G ↔
      Fin.append (Fin.append t y) (Fin.append (scalarToRn1 (rn1ToScalar r))
        (fun i => (p i).eval (rn1ToScalar r))) ∈ translatedFamily G
    rw [polynomialShear_symm_apply_append, scalarToRn1_rn1ToScalar, fin_append_mem_translatedFamily]
  rw [hEq]
  exact (hFinite (Fin.append t y)).preimage realEquivRn1.symm.injective.injOn

end LeanOMIN
