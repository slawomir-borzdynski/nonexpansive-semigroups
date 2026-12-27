module
public import Publication9.CellDistanceBounds
public import Publication9.VariationBounds

@[expose] public section
noncomputable section
open Set
open scoped BigOperators ENNReal
namespace Publication9
variable {X : Type} [NormedAddCommGroup X]

/-- The midpoint identity turns candidate separation into separation of curve increments. -/
theorem switching_increment_lower_bound [NormedSpace ℝ X]
    (y p q a b : X) (ρ L e : ℝ)
    (hsep : ρ - e / 2 < ‖y - (1 / 2 : ℝ) • (p + b)‖)
    (hright : ‖y - q‖ ≤ (1 - L) * ρ + e / 2)
    (hleft : ‖y - a‖ ≤ ρ + e / 2) :
    ρ * L - 2 * e ≤ ‖(q - p) - (b - a)‖ := by
  have hid : (2 : ℝ) • (y - (1 / 2 : ℝ) • (p + b)) =
      (y - q) + ((q - p) - (b - a)) + (y - a) := by module
  have hn : 2 * ‖y - (1 / 2 : ℝ) • (p + b)‖ ≤
      (‖y - q‖ + ‖(q - p) - (b - a)‖) + ‖y - a‖ := by
    calc
      _ = ‖(2 : ℝ) • (y - (1 / 2 : ℝ) • (p + b))‖ := by rw [norm_smul]; norm_num
      _ = _ := congrArg norm hid
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  nlinarith

/-- Any supplied finite ordered grid gives a lower bound for total variation. -/
theorem ofReal_sum_norm_increments_le_variation (f : ℝ → X) (n : ℕ) (u : ℕ → ℝ)
    (hu : MonotoneOn u (Iic n)) (hmem : ∀ k ≤ n, u k ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (∑ k ∈ Finset.range n, ‖f (u (k + 1)) - f (u k)‖) ≤
      eVariationOn f (Icc (0 : ℝ) 1) := by
  have h := eVariationOn.sum_le_of_monotoneOn_Iic (f := f) hu hmem
  simpa only [edist_dist, dist_eq_norm, ← ENNReal.ofReal_sum_of_nonneg
    (fun k _ => norm_nonneg (f (u (k + 1)) - f (u k)))] using h

/-- Summed increment separation contradicts small variation, once the geometric grid is supplied. -/
theorem variation_lower_of_increment_bounds (f : ℝ → X) (n : ℕ) (u : ℕ → ℝ)
    (hu : MonotoneOn u (Iic n)) (hmem : ∀ k ≤ n, u k ∈ Icc (0 : ℝ) 1)
    (ρ : ℝ) (width err : ℕ → ℝ) (hwidth : ∑ k ∈ Finset.range n, width k = 1)
    (hbudget : ∑ k ∈ Finset.range n, err k ≤ ρ / 8)
    (hinc : ∀ k < n, ρ * width k - 2 * err k ≤ ‖f (u (k + 1)) - f (u k)‖) :
    ENNReal.ofReal (3 * ρ / 4) ≤ eVariationOn f (Icc (0 : ℝ) 1) := by
  have hs : ρ - 2 * ∑ k ∈ Finset.range n, err k ≤
      ∑ k ∈ Finset.range n, ‖f (u (k + 1)) - f (u k)‖ := by
    calc
      _ = ∑ k ∈ Finset.range n, (ρ * width k - 2 * err k) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hwidth, mul_one]
      _ ≤ _ := Finset.sum_le_sum (fun k hk => hinc k (Finset.mem_range.mp hk))
  have hnum : 3 * ρ / 4 ≤ ∑ k ∈ Finset.range n, ‖f (u (k + 1)) - f (u k)‖ := by linarith
  exact (ENNReal.ofReal_le_ofReal hnum).trans (ofReal_sum_norm_increments_le_variation f n u hu hmem)

end Publication9
