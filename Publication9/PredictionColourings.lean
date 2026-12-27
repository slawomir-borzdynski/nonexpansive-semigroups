module

public import Publication9.PredictionWeights
public import Publication9.Colourings

/-! Supplied past cells need not be identified with the numerical order of Fin. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators
local infixr:25 " →ₛ " => MeasureTheory.SimpleFunc
namespace Publication9
variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X} {n : ℕ}

structure PredictionData (K : Set X) (n : ℕ) (ι : Type) where
  partition : ColourPartition
  active : Fin partition.size
  past : Finset (Fin partition.size)
  mean : Fin partition.size → X
  mean_mem : ∀ i ∈ past, mean i ∈ K
  prior : Fin n → X
  prior_mem : ∀ j, prior j ∈ K
  reference : ι → Fin partition.size → X
  reference_mem : ∀ ξ i, reference ξ i ∈ K

namespace PredictionData

def simple (D : PredictionData K n ι) (θ : PredictionWeights n) (ξ : ι) : ℝ →ₛ X :=
  D.partition.index.map (fun i => if i = D.active then
    predictionColour θ D.prior (D.reference ξ D.active)
    else if i ∈ D.past then D.mean i else D.reference ξ i)

theorem simple_mem (D : PredictionData K n ι) (hc : Convex ℝ K)
    (θ : PredictionWeights n) (ξ : ι) (t : ℝ) : D.simple θ ξ t ∈ K := by
  change (if D.partition.index t = D.active then _ else if D.partition.index t ∈ D.past then _ else _) ∈ K
  split_ifs with ha hp
  · exact predictionColour_mem hc θ D.prior D.prior_mem (D.reference_mem ξ D.active)
  · exact D.mean_mem _ hp
  · exact D.reference_mem ξ _

def colouring (D : PredictionData K n ι) (hc : Convex ℝ K)
    (θ : PredictionWeights n) (ξ : ι) : Colouring K :=
  Colouring.ofSimple (D.simple θ ξ) (D.partition.step.map _) (D.simple_mem hc θ ξ)

theorem colouring_dist (D : PredictionData K n ι) (hc : Convex ℝ K)
    (θ θ' : PredictionWeights n) (ξ : ι) :
    dist (D.colouring hc θ ξ) (D.colouring hc θ' ξ) =
      colouringMeasure.real (D.partition.cell D.active) *
        ‖predictionColour θ D.prior (D.reference ξ D.active) -
          predictionColour θ' D.prior (D.reference ξ D.active)‖ := by
  let N := ‖predictionColour θ D.prior (D.reference ξ D.active) -
    predictionColour θ' D.prior (D.reference ξ D.active)‖
  have heq (t : ℝ) : ‖D.simple θ ξ t - D.simple θ' ξ t‖ =
      if D.partition.index t = D.active then N else 0 := by
    change ‖(if D.partition.index t = D.active then _ else if D.partition.index t ∈ D.past then _ else _) -
      (if D.partition.index t = D.active then _ else if D.partition.index t ∈ D.past then _ else _)‖ = _
    by_cases ha : D.partition.index t = D.active
    · simp only [ha, ite_true, N]
    · by_cases hp : D.partition.index t ∈ D.past <;> simp [ha, hp]
  change dist (simpleColourL1 (D.simple θ ξ)) (simpleColourL1 (D.simple θ' ξ)) = _
  rw [simpleColourL1_dist]
  calc
    _ = ∫ t, (if D.partition.index t = D.active then N else 0) ∂colouringMeasure :=
      integral_congr_ae (Eventually.of_forall heq)
    _ = _ := by
      rw [D.partition.integral_index (fun i => if i = D.active then N else 0)]
      simp [N]

theorem colouring_dist_le (D : PredictionData K n ι) (hc : Convex ℝ K)
    (hdiam : ∀ ξ j, ‖D.prior j - D.reference ξ D.active‖ ≤ 1)
    (θ θ' : PredictionWeights n) (ξ : ι) :
    dist (D.colouring hc θ ξ) (D.colouring hc θ' ξ) ≤
      colouringMeasure.real (D.partition.cell D.active) * ∑ j, |θ.val j - θ'.val j| := by
  rw [D.colouring_dist]
  exact mul_le_mul_of_nonneg_left (predictionColour_dist_le θ θ' D.prior _ (hdiam ξ))
    (measureReal_nonneg)

end PredictionData
end Publication9
