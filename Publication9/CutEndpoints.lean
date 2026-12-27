module
public import Publication9.ClippedAverages

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators ENNReal
namespace Publication9.ColourPartition.WeightedSubdivision
variable {P : ColourPartition} (D : WeightedSubdivision P)

/-- A switch before a child's left endpoint exposes no mass of that child. -/
theorem cutWeight_of_le_left (i : Fin P.size) (j : Fin (D.count i)) (t : ℝ)
    (ht : t ≤ weightedCut (D.left i) (D.right i) (D.weights i) j.val) :
    D.cutWeight i t j = 0 := by
  have he : D.partition.cell (D.child i j) ∩ Ioc 0 t =ᵐ[colouringMeasure] (∅ : Set ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hu
    change (s ∈ D.partition.cell (D.child i j) ∧ 0 < s ∧ s ≤ t) ↔ False
    constructor
    · rintro ⟨hc, _, hst⟩
      have hi : s ∈ Ioc (weightedCut (D.left i) (D.right i) (D.weights i) j.val)
          (weightedCut (D.left i) (D.right i) (D.weights i) (j.val + 1)) := by
        rw [← D.child_fiber i j]
        exact ⟨hc, hu⟩
      exact (not_lt_of_ge (hst.trans ht)) hi.1
    · exact False.elim
  simp only [cutWeight, measureReal_congr he, measureReal_empty, zero_div]

/-- A switch past a child's right endpoint exposes its full weight. -/
theorem cutWeight_of_right_le (i : Fin P.size) (j : Fin (D.count i)) (t : ℝ)
    (ht : weightedCut (D.left i) (D.right i) (D.weights i) (j.val + 1) ≤ t) :
    D.cutWeight i t j = D.weights i j := by
  have he : D.partition.cell (D.child i j) ∩ Ioc 0 t =ᵐ[colouringMeasure]
      D.partition.cell (D.child i j) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hu
    change (s ∈ D.partition.cell (D.child i j) ∧ 0 < s ∧ s ≤ t) ↔ s ∈ D.partition.cell (D.child i j)
    constructor
    · exact And.left
    · intro hc
      have hi : s ∈ Ioc (weightedCut (D.left i) (D.right i) (D.weights i) j.val)
          (weightedCut (D.left i) (D.right i) (D.weights i) (j.val + 1)) := by
        rw [← D.child_fiber i j]
        exact ⟨hc, hu⟩
      exact ⟨hc, hu.1, hi.2.trans ht⟩
  unfold cutWeight
  rw [measureReal_congr he]
  have hm := congrArg ENNReal.toReal (D.child_measure i j)
  have hr : colouringMeasure.real (D.partition.cell (D.child i j)) =
      D.weights i j * colouringMeasure.real (P.cell i) := by
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (D.pos i j).le] using hm
  rw [hr]
  exact mul_div_cancel_right₀ _ (ne_of_gt (cell_real_pos (P := P) i))

theorem cutWeight_atCut (i : Fin P.size) (k : ℕ) (j : Fin (D.count i)) :
    D.cutWeight i (weightedCut (D.left i) (D.right i) (D.weights i) k) j =
      if j.val < k then D.weights i j else 0 := by
  have hm := weightedCut_monotone (D.lt i).le (D.weights i) (fun j => (D.pos i j).le)
  by_cases h : j.val < k
  · simp only [h, ite_true]
    exact D.cutWeight_of_right_le i j _ (hm (Nat.succ_le_of_lt h))
  · simp only [h, ite_false]
    exact D.cutWeight_of_le_left i j _ (hm (show k ≤ j.val by omega))

theorem cutWeight_left (i : Fin P.size) (j b : Fin (D.count i)) :
    D.cutWeight i (weightedCut (D.left i) (D.right i) (D.weights i) j.val) b =
      if b.val < j.val then D.weights i b else 0 := D.cutWeight_atCut i j.val b

theorem cutWeight_right (i : Fin P.size) (j b : Fin (D.count i)) :
    D.cutWeight i (weightedCut (D.left i) (D.right i) (D.weights i) (j.val + 1)) b =
      if b.val ≤ j.val then D.weights i b else 0 := by
  simpa only [Nat.lt_succ_iff] using D.cutWeight_atCut i (j.val + 1) b

def prefixWeights (i : Fin P.size) (k : ℕ) : PredictionWeights (D.count i) := by
  refine ⟨fun j => if j.val < k then D.weights i j else 0, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs <;> first | exact (D.pos i j).le | exact le_rfl
  · apply (Finset.sum_le_sum (g := D.weights i) ?_).trans_eq (D.sum i)
    intro j _
    split_ifs
    · exact le_rfl
    · exact (D.pos i j).le

theorem cutWeights_atCut (i : Fin P.size) (k : ℕ) :
    D.cutWeights i (weightedCut (D.left i) (D.right i) (D.weights i) k) = D.prefixWeights i k := by
  apply Subtype.ext
  funext j
  exact D.cutWeight_atCut i k j

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
theorem average_switch_atCut (v : D.Label → X) (z : Fin P.size → X) (i : Fin P.size) (k : ℕ) :
    (⨍ s in P.cell i, switchSimple (weightedCut (D.left i) (D.right i) (D.weights i) k)
      (D.partition.index.map (D.values v)) (P.index.map z) s ∂colouringMeasure) =
      predictionColour (D.prefixWeights i k) (fun j => v ⟨i, j⟩) (z i) := by
  rw [D.average_cell_switch, D.cutWeights_atCut]

end Publication9.ColourPartition.WeightedSubdivision
