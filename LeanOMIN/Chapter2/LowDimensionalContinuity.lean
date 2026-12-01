import LeanOMIN.Chapter2.Coste22Continuity
import LeanOMIN.Chapter2.GoodFiberDensity

open Set

namespace LeanOMIN.OMinStructure

/-- Every map on a subset of the singleton space `Rn 0` is continuous there. -/
theorem openSubsetContinuity_zero (S : OMinStructure) : S.OpenSubsetContinuity 0 := by
  intro U f hU _ hOpen hNonempty
  obtain ⟨x, hx⟩ := hNonempty
  refine ⟨U, subset_rfl, hU, hOpen, ⟨x, hx⟩, ?_⟩
  apply (continuousOn_const (c := f x)).congr
  intro y _
  exact congrArg f (funext fun i => Fin.elim0 i)

/-- In dimension one, Coste's Lemma 2.2 supplies a continuous open piece. -/
theorem openSubsetContinuity_one (S : OMinStructure) : S.OpenSubsetContinuity 1 := by
  intro U f _ hf hOpen hNonempty
  let e : ℝ ≃ₜ Rn 1 :=
    { toEquiv := realEquivRn1
      continuous_toFun := continuous_pi fun _ => continuous_id
      continuous_invFun := continuous_apply (0 : Fin 1) }
  obtain ⟨z, hz⟩ := hNonempty
  let p := e.symm z
  have hp : p ∈ e ⁻¹' U := by
    change e (e.symm z) ∈ U
    simpa only [e.apply_symm_apply] using hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (hOpen.preimage e.continuous) p hp
  rw [Real.ball_eq_Ioo] at hball
  let a := p - r
  let b := p + r
  have hab : a < b := (sub_lt_self p hr).trans (lt_add_of_pos_right p hr)
  have hsub : encodeSet ℝ (Ioo a b) ⊆ U := by
    intro x hx
    have h := hball (mem_encodeSet_real.mp hx)
    change e (e.symm x) ∈ U at h
    simpa only [e.apply_symm_apply] using h
  have hf' : S.DefinableMap (encodeSet ℝ (Ioo a b)) f :=
    S.definable_restrict hsub (S.definableIoo a b) hf
  have hpull : S.DefinableMap (Ioo a b) (f ∘ e) := by
    change S.Definable (encodeSet (ℝ × ℝ) (rawGraph (Ioo a b) (f ∘ e)))
    change S.Definable (encodeSet (Rn 1 × ℝ) (rawGraph (encodeSet ℝ (Ioo a b)) f)) at hf'
    convert hf' using 1
    ext w
    let q := splitAtEquiv 1 1 w
    change (rn1ToScalar q.1 ∈ Ioo a b ∧ rn1ToScalar q.2 = f (e (e.symm q.1))) ↔
      (rn1ToScalar q.1 ∈ Ioo a b ∧ rn1ToScalar q.2 = f q.1)
    rw [e.apply_symm_apply]
  obtain ⟨u, v, huv, huvsub, hcont, -⟩ :=
    coste22_exists_continuous_const_or_strictMonotoneOn_Ioo hab hpull
  let V := encodeSet ℝ (Ioo u v)
  have hmap : MapsTo e.symm V (Ioo u v) :=
    fun _ hx => mem_encodeSet_real.mp hx
  have hVopen : IsOpen V := isOpen_Ioo.preimage e.symm.continuous
  have hVnonempty : V.Nonempty := by
    obtain ⟨t, ht⟩ := Set.nonempty_Ioo.mpr huv
    exact ⟨e t, mem_encodeSet_real.mpr (by simpa only [e.symm_apply_apply] using ht)⟩
  refine ⟨V, fun x hx => hsub (mem_encodeSet_real.mpr (huvsub (hmap hx))),
    S.definableIoo u v, hVopen, hVnonempty, ?_⟩
  exact (hcont.comp e.symm.continuous.continuousOn hmap).congr
    fun x _ => by simp only [Function.comp_apply, e.apply_symm_apply]

end LeanOMIN.OMinStructure
