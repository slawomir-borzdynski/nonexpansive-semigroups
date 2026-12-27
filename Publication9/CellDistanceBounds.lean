module
public import Publication9.EndpointMeanBounds
public import Publication9.AveragingResponse

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace Publication9

namespace ColourPartition
/-- The coarse-cell masses form a probability vector. -/
theorem cell_real_sum (P : ColourPartition) : ∑ i, colouringMeasure.real (P.cell i) = 1 := by
  have h := P.integral_index (fun _ => (1 : ℝ))
  simpa using h.symm
end ColourPartition

variable {X : Type} [NormedAddCommGroup X] {K : Set X}
namespace Colouring

/-- Exact L¹ distance of two coarse-cell-constant colourings. -/
theorem ofIndex_dist (P : ColourPartition) (v z : Fin P.size → X)
    (hv : ∀ i, v i ∈ K) (hz : ∀ i, z i ∈ K) :
    dist (ofIndex P v hv) (ofIndex P z hz) =
      ∑ i, colouringMeasure.real (P.cell i) * ‖v i - z i‖ := by
  change dist (simpleColourL1 (P.index.map v)) (simpleColourL1 (P.index.map z)) = _
  rw [simpleColourL1_dist]
  exact P.integral_index (fun i => ‖v i - z i‖)

/-- An improved bound on one cell saves precisely that cell's weighted mass. -/
theorem cell_improvement_dist_le (P : ColourPartition) (v z : Fin P.size → X)
    (hv : ∀ i, v i ∈ K) (hz : ∀ i, z i ∈ K) (a : Fin P.size) (w B : ℝ)
    (ha : ‖v a - z a‖ ≤ (1 - w) * B)
    (ho : ∀ i, i ≠ a → ‖v i - z i‖ ≤ B) :
    dist (ofIndex P v hv) (ofIndex P z hz) ≤
      (1 - colouringMeasure.real (P.cell a) * w) * B := by
  rw [ofIndex_dist]
  calc
    _ ≤ ∑ i, (colouringMeasure.real (P.cell i) * B -
        if i = a then colouringMeasure.real (P.cell a) * w * B else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i = a
      · subst i
        simp only [ite_true]
        calc
          _ ≤ colouringMeasure.real (P.cell a) * ((1 - w) * B) :=
            mul_le_mul_of_nonneg_left ha measureReal_nonneg
          _ = _ := by ring
      · simp only [hi, ite_false, sub_zero]
        exact mul_le_mul_of_nonneg_left (ho i hi) measureReal_nonneg
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, P.cell_real_sum]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul]
      ring

end Colouring
namespace ColourResponse

theorem cell_improvement_dist_le (R : ColourResponse K) (P : ColourPartition)
    (v z : Fin P.size → X) (hv : ∀ i, v i ∈ K) (hz : ∀ i, z i ∈ K)
    (a : Fin P.size) (w B : ℝ) (ha : ‖v a - z a‖ ≤ (1 - w) * B)
    (ho : ∀ i, i ≠ a → ‖v i - z i‖ ≤ B) :
    dist (R.toFun (Colouring.ofIndex P v hv)) (R.toFun (Colouring.ofIndex P z hz)) ≤
      (1 - colouringMeasure.real (P.cell a) * w) * B := by
  have hn : dist (R.toFun (Colouring.ofIndex P v hv)) (R.toFun (Colouring.ofIndex P z hz)) ≤
      dist (Colouring.ofIndex P v hv) (Colouring.ofIndex P z hz) := by
    simpa only [one_mul, NNReal.coe_one] using R.nonexpansive.dist_le_mul _ _
  exact hn.trans (Colouring.cell_improvement_dist_le P v z hv hz a w B ha ho)

/-- The width factor can be dropped from the nonnegative error allowance. -/
theorem cell_improvement_with_error (R : ColourResponse K) (P : ColourPartition)
    (v z : Fin P.size → X) (hv : ∀ i, v i ∈ K) (hz : ∀ i, z i ∈ K)
    (a : Fin P.size) (w ρ e : ℝ) (hw : 0 ≤ w) (he : 0 ≤ e)
    (ha : ‖v a - z a‖ ≤ (1 - w) * (ρ + e))
    (ho : ∀ i, i ≠ a → ‖v i - z i‖ ≤ ρ + e) :
    dist (R.toFun (Colouring.ofIndex P v hv)) (R.toFun (Colouring.ofIndex P z hz)) ≤
      (1 - colouringMeasure.real (P.cell a) * w) * ρ + e := by
  apply (R.cell_improvement_dist_le P v z hv hz a w (ρ + e) ha ho).trans
  nlinarith [mul_nonneg (mul_nonneg (measureReal_nonneg (μ := colouringMeasure) (s := P.cell a)) hw) he]

end ColourResponse
end Publication9
