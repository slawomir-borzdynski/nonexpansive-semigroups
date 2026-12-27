module
public import Publication9.Colourings

@[expose] public section
noncomputable section
open Set
namespace Publication9

/-- Of two disjoint half-open intervals, the one starting earlier ends before the other starts. -/
theorem right_le_left_of_disjoint_Ioc {a b c d : ℝ} (hac : a ≤ c) (hcd : c < d)
    (hdis : Disjoint (Ioc a b) (Ioc c d)) : b ≤ c := by
  have h := Set.Ioc_disjoint_Ioc.mp hdis
  rw [max_eq_right hac] at h
  by_contra hb
  exact (lt_min (lt_of_not_ge hb) hcd).not_ge h

namespace ColourPartition

/-- Every genuine cell interval has both endpoints in the closed colouring interval. -/
theorem interval_bounds (P : ColourPartition) (i : Fin P.size) {a b : ℝ}
    (hab : a < b) (hcell : P.cell i ∩ Ioc (0 : ℝ) 1 = Ioc a b) : 0 ≤ a ∧ b ≤ 1 := by
  have hsub : Ioc a b ⊆ Ioc (0 : ℝ) 1 := by
    rw [← hcell]
    exact inter_subset_right
  have h := (Ioc_subset_Ioc_iff hab).mp hsub
  exact ⟨h.2, h.1⟩

/-- Arbitrary cell labels can be compared geometrically, without ordering their Fin indices. -/
theorem intervals_ordered (P : ColourPartition) (i j : Fin P.size) (hij : i ≠ j)
    {a b c d : ℝ} (hi : P.cell i ∩ Ioc (0 : ℝ) 1 = Ioc a b)
    (hj : P.cell j ∩ Ioc (0 : ℝ) 1 = Ioc c d) (hcd : c < d) (hac : a ≤ c) : b ≤ c := by
  apply right_le_left_of_disjoint_Ioc hac hcd
  rw [← hi, ← hj]
  exact (P.cells_disjoint hij).mono inter_subset_left inter_subset_left

end ColourPartition
end Publication9
