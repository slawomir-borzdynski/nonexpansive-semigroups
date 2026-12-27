module

public import Publication9.GroupedSwitching

/-! At the left endpoint of a child, grouped coordinates belong to the
convex hull of the actual adaptive prefix, rather than a postulated hull. -/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace Publication9
variable {X A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

namespace ColourFamily
variable {O : OrderedColourPartition} (F : ColourFamily K O.partition A)

/-- The history used immediately before selecting the child (i,j). -/
def childHistory (x : K) (d : Fin O.partition.size → ColourCellData A X)
    (i : Fin O.partition.size) (j : Fin (d i).indices.length) :
    Set X := F.historyHull x i
      (fun h => d ⟨h.val, h.isLt.trans i.isLt⟩) ((d i).indices.take j.val)

/-- Each coordinate of an index already in the prefix belongs to its hull. -/
theorem historyHull_contains (x : K) (i : Fin O.partition.size)
    (p : CellPrefix (fun _ => ColourCellData A X) i) (l : List A) {a : A}
    (ha : a ∈ historyIndices i p l) (h : Fin O.partition.size) :
    F.values a h ∈ F.historyHull x i p l := by
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp ha
  apply subset_convexHull ℝ _
  exact Or.inr ⟨⟨j, h⟩, by simp only [hj]⟩

theorem childHistory_x_mem (x : K) (d : Fin O.partition.size → ColourCellData A X)
    (i : Fin O.partition.size) (j : Fin (d i).indices.length) :
    x.val ∈ F.childHistory x d i j :=
  subset_convexHull ℝ _ (Or.inl rfl)

/-- The selected values of earlier cells and earlier children are present
in the *actual* history of the candidate. -/
theorem childHistory_prior_mem (x : K) (d : Fin O.partition.size → ColourCellData A X)
    (i : Fin O.partition.size) (j : Fin (d i).indices.length)
    (h : Fin O.partition.size) (b : Fin (d h).indices.length)
    (hprior : h.val < i.val ∨ (∃ _e : h = i, b.val < j.val))
    (k : Fin O.partition.size) :
    F.values ((d h).indices.get b) k ∈ F.childHistory x d i j := by
  apply F.historyHull_contains
  rcases hprior with hprior | ⟨rfl, hprior⟩
  · apply List.mem_append.mpr
    left
    apply List.mem_flatten.mpr
    refine ⟨(d h).indices, ?_, List.get_mem _ _⟩
    exact List.mem_ofFn.mpr ⟨⟨h.val, hprior⟩, rfl⟩
  · apply List.mem_append.mpr
    right
    have hb : b.val < ((d h).indices.take j.val).length := by
      simp only [List.length_take]
      omega
    have he : ((d h).indices.take j.val).get ⟨b.val, hb⟩ = (d h).indices.get b := by
      simp only [List.get_eq_getElem, List.getElem_take]
    rw [← he]
    exact List.get_mem _ _

/-- Nonzero mass at a left endpoint comes only from earlier choices. -/
theorem family_cutWeight_support (d : Fin O.partition.size → ColourCellData A X)
    (i : Fin O.partition.size) (j : Fin (d i).indices.length)
    (h : Fin O.partition.size) (b : Fin (d h).indices.length)
    (hn : (O.familySubdivision d).cutWeight h
      (weightedCut (O.cut i.val) (O.cut (i.val + 1)) ((d i).weights) j.val) b ≠ 0) :
    h.val < i.val ∨ (∃ _e : h = i, b.val < j.val) := by
  let D := O.familySubdivision d
  let t := weightedCut (O.cut i.val) (O.cut (i.val + 1)) ((d i).weights) j.val
  by_cases hh : h = i
  · subst h
    right
    refine ⟨rfl, ?_⟩
    by_contra hb
    apply hn
    exact (D.cutWeight_left i j b).trans (ite_eq_right hb)
  · left
    by_contra hprior
    have hih : i.val < h.val := by
      have hne : h.val ≠ i.val := fun he => hh (Fin.ext he)
      omega
    have ht : t ≤ O.cut (i.val + 1) := by
      change weightedCut (D.left i) (D.right i) (D.weights i) j.val ≤ D.right i
      simpa only [weightedCut_last _ _ _ (D.sum i)] using
        weightedCut_monotone (D.lt i).le (D.weights i) (fun b => (D.pos i b).le)
          (show j.val ≤ D.count i from j.isLt.le)
    have hcut : O.cut (i.val + 1) ≤ O.cut h.val :=
      O.strict.monotoneOn i.isLt h.isLt.le (Nat.succ_le_of_lt hih)
    exact hn (D.cutWeight_before h t (ht.trans hcut) b)

/-- The grouped tuple at the left endpoint is contained in the prefix hull.
This discharges the geometric premise for compact midpoint tests. -/
theorem groupedValues_left_mem (x : K) (d : Fin O.partition.size → ColourCellData A X)
    (i : Fin O.partition.size) (j : Fin (d i).indices.length)
    (h : Fin O.partition.size) :
    (O.familySubdivision d).groupedValues (O.familyValues F d) x.val
      (weightedCut (O.cut i.val) (O.cut (i.val + 1)) ((d i).weights) j.val) h ∈
      F.childHistory x d i j := by
  apply exposedMean_mem (convex_convexHull ℝ _) _ _ (F.childHistory_x_mem x d i j)
  intro b hb
  exact F.childHistory_prior_mem x d i j h b (family_cutWeight_support d i j h b hb) h

end ColourFamily
end Publication9
