module

public import Publication9.GroupedSwitching

/-! Averaging a fine switch gives its coarse prediction tuple. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators
namespace Publication9.ColourPartition.WeightedSubdivision
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {K : Set X} {P : ColourPartition} (D : P.WeightedSubdivision)

theorem average_switch_prediction (hc : Convex ℝ K) (v : D.Label → X)
    (hv : ∀ b, v b ∈ K) (z : Fin P.size → X) (hz : ∀ i, z i ∈ K) (t : ℝ) :
    Colouring.average P hc (Colouring.switch t
      (Colouring.ofIndex D.partition (D.values v) (fun k => hv (D.labelEquiv.symm k)))
      (Colouring.ofIndex P z hz)) =
    Colouring.ofIndex P (fun i => predictionColour (D.cutWeights i t) (fun j => v ⟨i, j⟩) (z i))
      (fun i => predictionColour_mem hc _ _ (fun j => hv ⟨i, j⟩) (hz i)) := by
  unfold Colouring.ofIndex
  erw [Colouring.switch_ofSimple, Colouring.average_ofSimple]
  apply Subtype.ext
  change simpleColourL1 _ = simpleColourL1 _
  apply congrArg simpleColourL1
  ext s
  exact D.average_cell_switch v z (P.index s) t

end Publication9.ColourPartition.WeightedSubdivision
