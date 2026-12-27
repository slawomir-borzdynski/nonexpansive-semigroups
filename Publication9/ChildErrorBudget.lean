module
public import Publication9.SubdivisionVariation

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace Publication9.ColourPartition

/-- Errors are fixed before the adaptive list lengths are known. -/
def childError (P : ColourPartition) (ρ : ℝ) (i : Fin P.size) (n : ℕ) : ℝ :=
  (ρ / 16 * colouringMeasure.real (P.cell i)) * (1 / 2 : ℝ) ^ n

theorem childError_pos (P : ColourPartition) {ρ : ℝ} (hρ : 0 < ρ)
    (i : Fin P.size) (n : ℕ) : 0 < P.childError ρ i n := by
  unfold childError
  have hm : 0 < colouringMeasure.real (P.cell i) :=
    ENNReal.toReal_pos (ne_of_gt (P.cell_measure_pos i)) (measure_ne_top _ _)
  positivity

theorem sum_childError_le (P : ColourPartition) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (i : Fin P.size) (n : ℕ) :
    (∑ j : Fin n, P.childError ρ i j.val) ≤ ρ / 8 * colouringMeasure.real (P.cell i) := by
  unfold childError
  rw [← Finset.mul_sum]
  have hs : (∑ j : Fin n, (1 / 2 : ℝ) ^ j.val) ≤ 2 := by
    simpa only [Fin.sum_univ_eq_sum_range] using sum_geometric_two_le n
  have hc : 0 ≤ ρ / 16 * colouringMeasure.real (P.cell i) :=
    mul_nonneg (div_nonneg hρ (by norm_num)) measureReal_nonneg
  calc
    _ ≤ (ρ / 16 * colouringMeasure.real (P.cell i)) * 2 := mul_le_mul_of_nonneg_left hs hc
    _ = _ := by ring

namespace WeightedSubdivision
/-- Every finite subdivision satisfies the same total error budget. -/
theorem sum_childError_le (D : WeightedSubdivision P) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∑ b : D.Label, P.childError ρ b.1 b.2.val) ≤ ρ / 8 := by
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ i : Fin P.size, ρ / 8 * colouringMeasure.real (P.cell i) :=
      Finset.sum_le_sum (fun i _ => P.sum_childError_le hρ i (D.count i))
    _ = ρ / 8 := by rw [← Finset.mul_sum, P.cell_real_sum, mul_one]
end WeightedSubdivision
end Publication9.ColourPartition
