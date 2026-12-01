import LeanOMIN.Chapter4.ConeExtension
import LeanOMIN.Chapter4.Triangulation
import Mathlib.Analysis.Convex.Join

open Set Geometry

namespace LeanOMIN

/-- A nonempty convex hull cones to the convex hull with its vertex adjoined. -/
theorem coneOver_convexHull {n : ℕ} (a : Rn n) {A : Set (Rn n)} (hA : A.Nonempty) :
    coneOver a (convexHull ℝ A) = convexHull ℝ (insert a A) := by
  rw [convexHull_insert hA]
  ext z
  constructor
  · rintro ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    refine mem_convexJoin.mpr ⟨a, rfl, x, hx, ?_⟩
    rw [segment_eq_image']
    exact ⟨t, ht, rfl⟩
  · intro hz
    obtain ⟨b, hb, x, hx, hz⟩ := mem_convexJoin.mp hz
    have he : b = a := mem_singleton_iff.mp hb
    subst b
    rw [segment_eq_image'] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    exact ⟨(t, x), ⟨ht, hx⟩, rfl⟩

private theorem affineIndependent_insert_of_notMem_span {n : ℕ} {a : Rn n}
    (s : Finset (Rn n)) [DecidableEq (Rn n)]
    (hs : AffineIndependent ℝ ((↑) : s → Rn n))
    (ha : a ∉ affineSpan ℝ (s : Set (Rn n))) :
    AffineIndependent ℝ ((↑) : ↥(insert a s : Finset (Rn n)) → Rn n) := by
  let i : ↥(insert a s : Finset (Rn n)) := ⟨a, Finset.mem_insert_self _ _⟩
  have hmem (x : {x : ↥(insert a s : Finset (Rn n)) // x ≠ i}) : x.val.val ∈ s := by
    rcases Finset.mem_insert.mp x.val.property with he | hx
    · exact (x.property (Subtype.ext he)).elim
    · exact hx
  let e : {x : ↥(insert a s : Finset (Rn n)) // x ≠ i} ↪ s :=
    ⟨fun x => ⟨x.val.val, hmem x⟩, fun x y he => by
      have hv : x.val.val = y.val.val := congrArg (fun q : s => q.val) he
      exact Subtype.ext (Subtype.ext hv)⟩
  have hInd : AffineIndependent ℝ (fun x : {x : ↥(insert a s : Finset (Rn n)) // x ≠ i} =>
    x.val.val) := hs.comp_embedding e
  refine hInd.affineIndependent_of_notMem_span ?_
  apply fun hx => ha (affineSpan_mono ℝ ?_ hx)
  rintro _ ⟨x, hx, rfl⟩
  exact hmem ⟨x, hx⟩

/-- Coning a simplicial complex along unique rays gives a simplicial complex.
Each face is either a base face, its cone, or the cone vertex. -/
theorem exists_simplicialCone {n : ℕ} (K : SimplicialComplex ℝ (Rn n)) (a : Rn n)
    (ha : a ∉ K.space)
    (hSpan : ∀ s ∈ K.faces, a ∉ affineSpan ℝ (s : Set (Rn n)))
    (hRadial : ∀ ⦃s t : ℝ⦄, s ∈ Ioc 0 1 → t ∈ Ioc 0 1 →
      ∀ ⦃x y : Rn n⦄, x ∈ K.space → y ∈ K.space →
      conePoint a s x = conePoint a t y → s = t ∧ x = y) :
    ∃ L : SimplicialComplex ℝ (Rn n),
      (∀ s, s ∈ L.faces ↔ s ∈ K.faces ∨ s = {a} ∨ ∃ t ∈ K.faces, s = insert a t) ∧
      L.space = insert a (coneOver a K.space) := by
  classical
  let F : Set (Finset (Rn n)) := {s | s ∈ K.faces ∨ s = {a} ∨ ∃ t ∈ K.faces, s = insert a t}
  have haFace {s} (hs : s ∈ K.faces) : a ∉ s := fun haS => ha (K.subset_space hs haS)
  have hConeOfFace {s} (hs : s ∈ K.faces) :
      convexHull ℝ (↑(insert a s : Finset (Rn n)) : Set (Rn n)) =
      coneOver a (convexHull ℝ (s : Set (Rn n))) := by
    rw [Finset.coe_insert, ← coneOver_convexHull a]
    exact Finset.coe_nonempty.mpr (K.nonempty_of_mem_faces hs)
  have hSingleton {s} (hs : s ∈ F) :
      convexHull ℝ (↑({a} : Finset (Rn n)) : Set (Rn n)) ∩ convexHull ℝ (s : Set (Rn n)) ⊆
        convexHull ℝ (↑({a} ∩ s : Finset (Rn n)) : Set (Rn n)) := by
    intro z hz
    have hza : z = a := by simpa using hz.1
    subst z
    apply subset_convexHull ℝ _
    refine Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, ?_⟩
    rcases hs with hs | rfl | ⟨t, ht, rfl⟩
    · exact (ha (K.convexHull_subset_space hs hz.2)).elim
    · exact Finset.mem_singleton_self _
    · exact Finset.mem_insert_self _ _
  have hBaseCone {s t} (hs : s ∈ K.faces) (ht : t ∈ K.faces) :
      convexHull ℝ (s : Set (Rn n)) ∩ convexHull ℝ (↑(insert a t : Finset (Rn n)) : Set (Rn n)) ⊆
        convexHull ℝ (↑(s ∩ insert a t : Finset (Rn n)) : Set (Rn n)) := by
    rw [Finset.inter_insert_of_notMem (haFace hs), hConeOfFace ht]
    rw [Finset.coe_inter]
    rintro z ⟨hz, ⟨⟨r, x⟩, ⟨hr, hx⟩, he⟩⟩
    change conePoint a r x = z at he
    have hzK := K.convexHull_subset_space hs hz
    have hrPos : 0 < r := by
      refine hr.1.lt_of_ne ?_
      intro hzero
      change 0 = r at hzero
      have hza : a = z := by rw [← hzero, conePoint_zero] at he; exact he
      exact ha (hza.symm ▸ hzK)
    have hEq : z = x := (hRadial ⟨zero_lt_one, le_rfl⟩ ⟨hrPos, hr.2⟩ hzK
      (K.convexHull_subset_space ht hx) ((conePoint_one _ _).trans he.symm)).2
    exact K.inter_subset_convexHull hs ht ⟨hz, hEq.symm ▸ hx⟩
  have hCones {s t} (hs : s ∈ K.faces) (ht : t ∈ K.faces) :
      convexHull ℝ (↑(insert a s : Finset (Rn n)) : Set (Rn n)) ∩
        convexHull ℝ (↑(insert a t : Finset (Rn n)) : Set (Rn n)) ⊆
      convexHull ℝ (↑(insert a s ∩ insert a t : Finset (Rn n)) : Set (Rn n)) := by
    rw [← Finset.insert_inter_distrib, hConeOfFace hs, hConeOfFace ht, Finset.coe_insert, Finset.coe_inter]
    rintro z ⟨⟨⟨r, x⟩, ⟨hr, hx⟩, he⟩, ⟨⟨q, y⟩, ⟨hq, hy⟩, he'⟩⟩
    change conePoint a r x = z at he
    change conePoint a q y = z at he'
    by_cases hza : z = a
    · exact subset_convexHull ℝ _ (mem_insert_iff.mpr (Or.inl hza))
    have hrPos : 0 < r := hr.1.lt_of_ne (fun h => hza ((he.symm.trans (congrArg (fun v =>
      conePoint a v x) h.symm)).trans (conePoint_zero _ _)))
    have hqPos : 0 < q := hq.1.lt_of_ne (fun h => hza ((he'.symm.trans (congrArg (fun v =>
      conePoint a v y) h.symm)).trans (conePoint_zero _ _)))
    have hxy : x = y := (hRadial ⟨hrPos, hr.2⟩ ⟨hqPos, hq.2⟩
      (K.convexHull_subset_space hs hx) (K.convexHull_subset_space ht hy) (he.trans he'.symm)).2
    subst y
    have hxInter := K.inter_subset_convexHull hs ht ⟨hx, hy⟩
    have hNonempty : ((s : Set (Rn n)) ∩ (t : Set (Rn n))).Nonempty :=
      convexHull_nonempty_iff.mp ⟨x, hxInter⟩
    rw [← coneOver_convexHull a hNonempty]
    exact ⟨(r, x), ⟨hr, hxInter⟩, he⟩
  let L : SimplicialComplex ℝ (Rn n) :=
    { faces := F
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨?_, ?_⟩
        · rcases hs with hs | rfl | ⟨t, _, rfl⟩
          · exact K.nonempty_of_mem_faces hs
          · exact Finset.singleton_nonempty _
          · exact ⟨a, Finset.mem_insert_self _ _⟩
        · intro u hu hne
          rcases hs with hs | rfl | ⟨t, ht, rfl⟩
          · exact Or.inl (K.down_closed hs hu hne)
          · obtain ⟨x, hx⟩ := hne
            have he := Finset.mem_singleton.mp (hu hx)
            subst x
            exact Or.inr (Or.inl (Finset.Subset.antisymm hu (Finset.singleton_subset_iff.mpr hx)))
          · by_cases hau : a ∈ u
            · have he : u.erase a ⊆ t := by
                intro x hx
                exact (Finset.mem_insert.mp (hu (Finset.mem_erase.mp hx).2)).resolve_left
                  (Finset.mem_erase.mp hx).1
              by_cases h : (u.erase a).Nonempty
              · exact Or.inr (Or.inr ⟨u.erase a, K.down_closed ht he h, (Finset.insert_erase hau).symm⟩)
              · exact Or.inr (Or.inl (by
                  rw [← Finset.insert_erase hau, Finset.not_nonempty_iff_eq_empty.mp h]
                  rfl))
            · exact Or.inl (K.down_closed ht
                (fun x hx => (Finset.mem_insert.mp (hu hx)).resolve_left (fun h => hau (h ▸ hx))) hne)
      indep := by
        intro s hs
        rcases hs with hs | rfl | ⟨t, ht, rfl⟩
        · exact K.indep hs
        · exact affineIndependent_of_subsingleton ℝ _
        · exact affineIndependent_insert_of_notMem_span t (K.indep ht) (hSpan t ht)
      inter_subset_convexHull := by
        intro s t hs ht
        rw [← Finset.coe_inter]
        rcases hs with hs | rfl | ⟨u, hu, rfl⟩
        · rcases ht with ht | rfl | ⟨v, hv, rfl⟩
          · simpa only [Finset.coe_inter] using K.inter_subset_convexHull hs ht
          · rw [inter_comm, Finset.inter_comm]
            exact hSingleton (Or.inl hs)
          · exact hBaseCone hs hv
        · exact hSingleton ht
        · rcases ht with ht | rfl | ⟨v, hv, rfl⟩
          · rw [inter_comm, Finset.inter_comm]
            exact hBaseCone ht hu
          · rw [inter_comm, Finset.inter_comm]
            exact hSingleton (Or.inr (Or.inr ⟨u, hu, rfl⟩))
          · exact hCones hu hv }
  refine ⟨L, fun _ => Iff.rfl, ?_⟩
  ext z
  rw [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hz⟩
    change s ∈ F at hs
    rcases hs with hs | rfl | ⟨t, ht, rfl⟩
    · apply mem_insert_of_mem
      exact ⟨(1, z), ⟨⟨zero_le_one, le_rfl⟩, K.convexHull_subset_space hs hz⟩, conePoint_one _ _⟩
    · exact mem_insert_iff.mpr (Or.inl (by simpa using hz))
    · rw [hConeOfFace ht] at hz
      obtain ⟨p, hp, rfl⟩ := hz
      exact mem_insert_of_mem _ ⟨p, ⟨hp.1, K.convexHull_subset_space ht hp.2⟩, rfl⟩
  · intro hz
    rcases mem_insert_iff.mp hz with rfl | ⟨⟨r, x⟩, ⟨hr, hx⟩, rfl⟩
    · exact ⟨{z}, Or.inr (Or.inl rfl), by simp⟩
    obtain ⟨s, hs, hxHull⟩ := SimplicialComplex.mem_space_iff.mp hx
    refine ⟨insert a s, Or.inr (Or.inr ⟨s, hs, rfl⟩), ?_⟩
    rw [hConeOfFace hs]
    exact ⟨(r, x), ⟨hr, hxHull⟩, rfl⟩

end LeanOMIN
