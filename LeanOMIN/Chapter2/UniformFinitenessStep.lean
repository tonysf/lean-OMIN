import LeanOMIN.Chapter2.BaseFiberTransport
import LeanOMIN.Chapter2.DefinableCellCharts
import LeanOMIN.Chapter2.GoodFiberDensity
import LeanOMIN.Chapter2.LineDecomposition
import LeanOMIN.Chapter2.LowDimensionalContinuity
import LeanOMIN.Chapter2.NormalizeFibers

open Set

namespace LeanOMIN

/-- Uniform finiteness for families of real fibers parametrized by `Rn m`. -/
def OMinStructure.HasUniformFiniteness (S : OMinStructure) (m : ℕ) : Prop :=
  ∀ ⦃A : Set (Rn (m + 1))⦄, S.Definable A →
    (∀ x : Rn m, Finite {t : ℝ // Fin.append x (scalarToRn1 t) ∈ A}) →
    ∃ k : ℕ, ∀ x : Rn m, Nat.card {t : ℝ // Fin.append x (scalarToRn1 t) ∈ A} ≤ k

theorem OMinStructure.hasUniformFiniteness_zero (S : OMinStructure) :
    S.HasUniformFiniteness 0 := by
  intro A _ hfin
  exact uniformFiniteness_base hfin

private theorem exists_uniform_cell_bound {S : OMinStructure} {m : ℕ}
    (cells : List (CellOf S.Definable m)) (count : Rn m → ℕ)
    (hcell : ∀ c ∈ cells, ∃ k : ℕ, ∀ x ∈ c.carrier, count x ≤ k) :
    ∃ k : ℕ, ∀ c ∈ cells, ∀ x ∈ c.carrier, count x ≤ k := by
  induction cells with
  | nil => exact ⟨0, by simp⟩
  | cons c cs ih =>
    obtain ⟨k, hk⟩ := hcell c List.mem_cons_self
    obtain ⟨j, hj⟩ := ih (fun d hd => hcell d (List.mem_cons_of_mem _ hd))
    refine ⟨max k j, ?_⟩
    intro d hd x hx
    rcases List.mem_cons.mp hd with rfl | hd
    · exact (hk x hx).trans (le_max_left _ _)
    · exact (hj d hd x hx).trans (le_max_right _ _)

/-- Coste's uniform-finiteness step from continuity and decomposition in the base
dimension and uniform finiteness in strictly smaller base dimensions. -/
theorem OMinStructure.hasUniformFiniteness_of_lowerDimensions (S : OMinStructure)
    [DefinableRealField S] {m : ℕ}
    (hcontinuity : S.OpenSubsetContinuity m)
    (hdecompose : ∀ ⦃U : Set (Rn m)⦄, S.Definable U →
      ∃ D : CdcdOf S.Definable m, D.AdaptedTo [U] ∧ ∀ c ∈ D.cells, IsCylindricalCell S c)
    (hlower : ∀ d < m, S.HasUniformFiniteness d) :
    S.HasUniformFiniteness m := by
  intro A hA hAfinite
  refine S.uniformFiniteness_of_unitFibers ?_ hA hAfinite
  intro B hB hRange hFinite
  have hbounded ⦃x t⦄ (ht : Fin.append x (scalarToRn1 t) ∈ B) :
      t ∈ Icc (-1 : ℝ) 1 :=
    ⟨(hRange x t ht).1.le, (hRange x t ht).2.le⟩
  have hgood := S.definableGoodFiberLocus hB hFinite hbounded
  have hdense := S.dense_goodFiberLocus hcontinuity hB hFinite hbounded
  obtain ⟨D, hadapt, hCells⟩ := hdecompose hgood
  have hlocal (c : CellOf S.Definable m) (hc : c ∈ D.cells) :
      ∃ k : ℕ, ∀ x ∈ c.carrier, fiberCard B x ≤ k := by
    rcases (hCells c hc).dimension_dichotomy with ⟨_, hopen⟩ | ⟨hdim, _⟩
    · obtain ⟨x, hx, hxGood⟩ := dense_iff_inter_open.mp hdense c.carrier hopen c.isConnected.1
      have hsub : c.carrier ⊆ goodFiberLocus B :=
        (hadapt (goodFiberLocus B) (by simp) c hc).resolve_right
          (fun hdis => Set.disjoint_left.mp hdis hx hxGood)
      exact ⟨fiberCard B x, fun y hy =>
        (fiberCard_eq_of_isPreconnected_subset_good c.isConnected.isPreconnected hsub hx hy).le⟩
    · obtain ⟨φ, hφ, hmap, hsurj⟩ := (hCells c hc).exists_definableSurjection
      have hPullback := S.definableBaseFiberPreimage hφ hB
      have hPullbackFinite := finite_baseFiberPreimage (D := univ) (A := B) (φ := φ)
        (fun x _ => hFinite (φ x))
      obtain ⟨k, hk⟩ := hlower c.shape.dim hdim hPullback hPullbackFinite
      exact ⟨k, (baseFiberPreimage_card_le_iff hmap hsurj k).mp hk⟩
  obtain ⟨k, hk⟩ := exists_uniform_cell_bound D.cells (fiberCard B) hlocal
  refine ⟨k, fun x => ?_⟩
  obtain ⟨c, hc, hxc⟩ := D.cover x
  exact hk c hc x hxc

/-- In the first nontrivial case, only point charts are needed to bound real fibers
over a one-dimensional base. -/
theorem OMinStructure.hasUniformFiniteness_one_of_decomposition (S : OMinStructure)
    [DefinableRealField S] (hcontinuity : S.OpenSubsetContinuity 1)
    (hdecompose : ∀ ⦃U : Set (Rn 1)⦄, S.Definable U →
      ∃ D : CdcdOf S.Definable 1, D.AdaptedTo [U] ∧ ∀ c ∈ D.cells, IsCylindricalCell S c) :
    S.HasUniformFiniteness 1 := by
  apply S.hasUniformFiniteness_of_lowerDimensions hcontinuity hdecompose
  intro d hd
  rw [Nat.lt_one_iff.mp hd]
  exact S.hasUniformFiniteness_zero

/-- Coste 2.9 in ambient dimension two, proved from the one-dimensional
monotonicity and cell-decomposition results. -/
theorem OMinStructure.hasUniformFiniteness_one (S : OMinStructure) [DefinableRealField S] :
    S.HasUniformFiniteness 1 := by
  refine S.hasUniformFiniteness_one_of_decomposition S.openSubsetContinuity_one ?_
  intro U hU
  exact S.cellDecomposition_one [U] (by simpa using hU)

end LeanOMIN
