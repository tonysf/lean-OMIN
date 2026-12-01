import LeanOMIN.Chapter2.GoodFiberDensity

open Set

namespace LeanOMIN

/-- A definable function strictly above `a` on a nonempty open domain stays
uniformly above a larger value on some open subbox. The product metric on
`Rn m` is the sup metric, so its open balls are open boxes. -/
theorem OMinStructure.exists_openBall_lowerBound (S : OMinStructure) {m : ℕ}
    (hcontinuity : S.OpenSubsetContinuity m) {U : Set (Rn m)} {f : Rn m → ℝ} {a : ℝ}
    (hU : S.Definable U) (hf : S.DefinableMap U f) (hOpen : IsOpen U) (hNonempty : U.Nonempty)
    (hlt : ∀ x ∈ U, a < f x) :
    ∃ (x : Rn m) (δ r : ℝ), x ∈ U ∧ 0 < δ ∧ a < r ∧ Metric.ball x δ ⊆ U ∧
      ∀ y ∈ Metric.ball x δ, r < f y := by
  obtain ⟨V, hVU, _, hVopen, ⟨x, hx⟩, hVcont⟩ := hcontinuity hU hf hOpen hNonempty
  obtain ⟨r, har, hrfx⟩ := exists_between (hlt x (hVU hx))
  have hW : IsOpen (V ∩ f ⁻¹' Ioi r) := hVcont.isOpen_inter_preimage hVopen isOpen_Ioi
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW x ⟨hx, hrfx⟩
  exact ⟨x, δ, r, hVU hx, hδ, har, hball.trans (inter_subset_left.trans hVU),
    fun y hy => (hball hy).2⟩

end LeanOMIN
