module
public import Publication9.IntervalVariation
public import Publication9.SimultaneousAverages

@[expose] public section
noncomputable section
open Set
open scoped BigOperators ENNReal
namespace Publication9.ColourPartition.WeightedSubdivision
variable {P : ColourPartition} (D : WeightedSubdivision P)
variable {X : Type} [NormedAddCommGroup X]

/-- The actual weighted children, with arbitrary dependent labels, give a variation lower bound. -/
theorem child_norm_sum_le_variation (f : ℝ → X) :
    ENNReal.ofReal (∑ b : D.Label,
      ‖f (weightedCut (D.left b.1) (D.right b.1) (D.weights b.1) (b.2.val + 1)) -
        f (weightedCut (D.left b.1) (D.right b.1) (D.weights b.1) b.2.val)‖) ≤
      eVariationOn f (Icc (0 : ℝ) 1) := by
  apply ofReal_sum_norm_disjoint_Ioc_le_variation
  · intro b _
    exact weightedCut_lt_succ (D.lt b.1) (D.weights b.1) (D.pos b.1) b.2
  · intro b _
    exact D.partition.interval_bounds (D.child b.1 b.2)
      (weightedCut_lt_succ (D.lt b.1) (D.weights b.1) (D.pos b.1) b.2) (D.child_fiber b.1 b.2)
  · intro b _ c _ hbc
    rw [← D.child_fiber b.1 b.2, ← D.child_fiber c.1 c.2]
    have hidx : D.child b.1 b.2 ≠ D.child c.1 c.2 := by
      intro h
      apply hbc
      apply D.labelEquiv.injective
      simpa only [child, partition, Sigma.eta] using h
    exact (D.partition.cells_disjoint hidx).mono inter_subset_left inter_subset_left

/-- The children's true masses sum to one, independently of their encoding. -/
theorem child_real_sum : ∑ b : D.Label,
    colouringMeasure.real (D.partition.cell (D.child b.1 b.2)) = 1 := by
  let e : D.Label ≃ Fin D.partition.size := D.labelEquiv
  calc
    _ = ∑ k : Fin D.partition.size, colouringMeasure.real (D.partition.cell k) := by
      erw [← e.sum_comp (fun k : Fin D.partition.size => colouringMeasure.real (D.partition.cell k))]
      apply Finset.sum_congr rfl
      intro b _
      simp only [child, e, Sigma.eta]
      rfl
    _ = 1 := D.partition.cell_real_sum

/-- The publication's large-variation estimate on the actual geometric refinement. -/
theorem variation_lower_of_child_increment_bounds (f : ℝ → X) (ρ : ℝ) (err : D.Label → ℝ)
    (hbudget : ∑ b, err b ≤ ρ / 8)
    (hinc : ∀ b : D.Label,
      ρ * colouringMeasure.real (D.partition.cell (D.child b.1 b.2)) - 2 * err b ≤
        ‖f (weightedCut (D.left b.1) (D.right b.1) (D.weights b.1) (b.2.val + 1)) -
          f (weightedCut (D.left b.1) (D.right b.1) (D.weights b.1) b.2.val)‖) :
    ENNReal.ofReal (3 * ρ / 4) ≤ eVariationOn f (Icc (0 : ℝ) 1) := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hinc b)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, D.child_real_sum, mul_one] at hs
  have hn : 3 * ρ / 4 ≤ ∑ b : D.Label,
      ‖f (weightedCut (D.left b.1) (D.right b.1) (D.weights b.1) (b.2.val + 1)) -
        f (weightedCut (D.left b.1) (D.right b.1) (D.weights b.1) b.2.val)‖ := by linarith
  exact (ENNReal.ofReal_le_ofReal hn).trans (D.child_norm_sum_le_variation f)

end Publication9.ColourPartition.WeightedSubdivision
