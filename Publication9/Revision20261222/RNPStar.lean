module

public import Publication9.Revision20261222.Trees
public import Publication9.ApproximateBush

/-! The implication from the RNP following Definition 2.2. -/

@[expose] public section
noncomputable section
open Set
open scoped NNReal
namespace Publication9.Revision20261222
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem hasStar_of_boundedSetDentability (h : HasBoundedSetDentability X) : HasStar X := by
  intro D hne hb ε hε
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hb
  obtain ⟨z, hz⟩ := hne
  let M : ℝ≥0 := ⟨B, (norm_nonneg z).trans (hB z hz)⟩
  obtain ⟨f, a, x, hx, hfx, hball⟩ :=
    exists_small_slice_of_boundedSetDentability h (C := D) ⟨z, hz⟩ M hB (half_pos hε)
  let A := {y ∈ D | a < f y}
  have hs : IsSlice D A := ⟨⟨x, hx, hfx⟩, f, a, rfl⟩
  apply hasStarOn_of_small_slice hs
  intro u hu v hv
  calc
    ‖v - u‖ ≤ ‖v - x‖ + ‖u - x‖ := by
      simpa only [dist_eq_norm] using dist_triangle_right v u x
    _ < ε / 2 + ε / 2 := add_lt_add (hball v hv.1 hv.2) (hball u hu.1 hu.2)
    _ = ε := add_halves ε

/-- The RNP formulated via vector measure densities implies property (*). -/
theorem hasStar_of_rnp [CompleteSpace X] (h : HasRNP X) : HasStar X := by
  exact hasStar_of_boundedSetDentability (boundedSetDentability_of_rnp h)

end Publication9.Revision20261222
