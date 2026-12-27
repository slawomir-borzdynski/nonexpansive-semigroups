module
public import Publication9.CutEndpoints

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace Publication9
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The norm of a prediction colour is bounded by the same convex combination of distances. -/
theorem predictionColour_norm_sub_le {n : ℕ} (θ : PredictionWeights n)
    (v : Fin n → X) (c z : X) :
    ‖predictionColour θ v c - z‖ ≤
      (1 - ∑ j, θ.val j) * ‖c - z‖ + ∑ j, θ.val j * ‖v j - z‖ := by
  have he : predictionColour θ v c - z =
      (1 - ∑ j, θ.val j) • (c - z) + ∑ j, θ.val j • (v j - z) := by
    simp only [predictionColour, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      sub_smul, one_smul]
    abel
  rw [he]
  calc
    _ ≤ ‖(1 - ∑ j, θ.val j) • (c - z)‖ + ∑ j, ‖θ.val j • (v j - z)‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ = _ := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr θ.property.2)]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [norm_smul, Real.norm_of_nonneg (θ.property.1 j)]

namespace ColourPartition.WeightedSubdivision
variable {P : ColourPartition} (D : WeightedSubdivision P)

/-- At the right endpoint, the current child's own contribution to its distance is zero. -/
theorem prefix_prediction_norm_sub_le (i : Fin P.size) (j : Fin (D.count i))
    (v : Fin (D.count i) → X) (c : X) (B : ℝ)
    (hc : ‖c - v j‖ ≤ B) (hv : ∀ b, b.val < j.val → ‖v b - v j‖ ≤ B) :
    ‖predictionColour (D.prefixWeights i (j.val + 1)) v c - v j‖ ≤ (1 - D.weights i j) * B := by
  let θ := D.prefixWeights i (j.val + 1)
  have hj : θ.val j = D.weights i j := by simp [θ, prefixWeights]
  have hs : ∑ b, θ.val b * ‖v b - v j‖ ≤ ((∑ b, θ.val b) - D.weights i j) * B := by
    calc
      _ ≤ ∑ b, (θ.val b * B - if b = j then D.weights i j * B else 0) := by
        apply Finset.sum_le_sum
        intro b _
        by_cases hb : b = j
        · subst b
          simp only [sub_self, norm_zero, mul_zero, ite_true, hj, sub_self]
          exact le_rfl
        · simp only [hb, ite_false, sub_zero]
          by_cases hlt : b.val < j.val + 1
          · have hprior : b.val < j.val := by
              have hne : b.val ≠ j.val := fun h => hb (Fin.ext h)
              omega
            exact mul_le_mul_of_nonneg_left (hv b hprior) (θ.property.1 b)
          · have hz : θ.val b = 0 := by simp only [θ, prefixWeights, hlt, ite_false]
            simp only [hz, zero_mul, le_refl]
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
  calc
    _ ≤ (1 - ∑ b, θ.val b) * ‖c - v j‖ + ∑ b, θ.val b * ‖v b - v j‖ :=
      predictionColour_norm_sub_le θ v c (v j)
    _ ≤ (1 - ∑ b, θ.val b) * B + ((∑ b, θ.val b) - D.weights i j) * B :=
      add_le_add (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr θ.property.2)) hs
    _ = _ := by ring

variable [CompleteSpace X]
theorem average_switch_right_norm_sub_le (v : D.Label → X) (z : Fin P.size → X)
    (i : Fin P.size) (j : Fin (D.count i)) (B : ℝ)
    (hz : ‖z i - v ⟨i, j⟩‖ ≤ B)
    (hv : ∀ b : Fin (D.count i), b.val < j.val → ‖v ⟨i, b⟩ - v ⟨i, j⟩‖ ≤ B) :
    ‖(⨍ s in P.cell i, switchSimple (weightedCut (D.left i) (D.right i) (D.weights i) (j.val + 1))
      (D.partition.index.map (D.values v)) (P.index.map z) s ∂colouringMeasure) - v ⟨i, j⟩‖ ≤
      (1 - D.weights i j) * B := by
  rw [D.average_switch_atCut]
  exact D.prefix_prediction_norm_sub_le i j (fun b => v ⟨i, b⟩) (z i) B hz hv

end ColourPartition.WeightedSubdivision
end Publication9
