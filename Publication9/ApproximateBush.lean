module

public import Publication9.BushPrimitiveOscillation
public import Mathlib.Analysis.LocallyConvex.Separation

/-! A geometric part of the missing converse RNP bridge. Closed convex-hull
splittings become exact after an arbitrarily small open thickening. No claim
relating failure of vector-measure RNP to these splittings is assumed here. -/
@[expose] public section
noncomputable section
open Set
open scoped BigOperators NNReal
namespace Publication9
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Open norm neighbourhood, with an explicit witness in the original set. -/
def openNormThickening (C : Set X) (r : ℝ) : Set X :=
  {x | ∃ y ∈ C, ‖x - y‖ < r}

omit [NormedSpace ℝ X] in
theorem subset_openNormThickening (C : Set X) {r : ℝ} (hr : 0 < r) :
    C ⊆ openNormThickening C r := by
  intro x hx
  exact ⟨x, hx, by simpa using hr⟩

omit [NormedSpace ℝ X] in
theorem norm_le_of_mem_openNormThickening {C : Set X} {r M : ℝ}
    (hM : ∀ x ∈ C, ‖x‖ ≤ M) {x : X} (hx : x ∈ openNormThickening C r) :
    ‖x‖ ≤ M + r := by
  obtain ⟨y, hy, hxy⟩ := hx
  have hnorm : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa using norm_add_le (x - y) y
  linarith [hM y hy]

/-- The correction of a finite approximate mean is common to all successors;
openness leaves room for it while retaining half the separation. -/
theorem hasBushSplittings_openNormThickening {C : Set X} {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r)
    (hC : ∀ x ∈ C, x ∈ closure (convexHull ℝ {y ∈ C | ε ≤ ‖y - x‖})) :
    HasBushSplittings (openNormThickening C r) (ε / 2) := by
  classical
  intro x hx
  obtain ⟨c, hc, hxc⟩ := hx
  let η := min (r - ‖x - c‖) (min (ε / 2) r)
  have hη : 0 < η := lt_min (sub_pos.mpr hxc) (lt_min (half_pos hε) hr)
  obtain ⟨z, hz, hcz⟩ := Metric.mem_closure_iff.mp (hC c hc) η hη
  have hcz' : ‖c - z‖ < η := by simpa only [dist_eq_norm] using hcz
  have hmargin : ‖c - z‖ < r - ‖x - c‖ :=
    hcz'.trans_le (min_le_left _ _)
  have hhalf : ‖z - c‖ < ε / 2 := by
    rw [norm_sub_rev]
    exact hcz'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  apply bushSplit_nonempty_iff.mpr
  obtain ⟨ι, _, p, w, hp, _, hw, hs, hmean⟩ :=
    eq_pos_convex_span_of_mem_convexHull hz
  refine mem_convexHull_of_exists_fintype w (fun i => p i + (x - z))
    (fun i => (hw i).le) hs ?_ ?_
  · intro i
    have hpi := hp (mem_range_self i)
    refine ⟨⟨p i, hpi.1, ?_⟩, ?_⟩
    · have heq : p i + (x - z) - p i = x - z := by abel
      rw [heq]
      calc
        ‖x - z‖ ≤ ‖x - c‖ + ‖c - z‖ := by
          simpa using norm_add_le (x - c) (c - z)
        _ < r := by linarith
    · have heq : p i + (x - z) - x = p i - z := by abel
      rw [heq]
      have htri : ‖p i - c‖ ≤ ‖p i - z‖ + ‖z - c‖ := by
        simpa using norm_add_le (p i - z) (z - c)
      linarith [hpi.2]
  · simp_rw [smul_add]
    rw [Finset.sum_add_distrib, hmean, ← Finset.sum_smul, hs, one_smul]
    abel

/-- A bounded non-dentable set supplies the exact interface used by the curves. -/
theorem exists_bounded_exact_bush_of_closedConvexHull {C : Set X} {ε : ℝ}
    (hne : C.Nonempty) (hε : 0 < ε) (M : ℝ≥0) (hM : ∀ x ∈ C, ‖x‖ ≤ M)
    (hC : ∀ x ∈ C, x ∈ closure (convexHull ℝ {y ∈ C | ε ≤ ‖y - x‖})) :
    ∃ B : Set X, B.Nonempty ∧ (∀ x ∈ B, ‖x‖ ≤ (M + 1 : ℝ≥0)) ∧
      HasBushSplittings B (ε / 2) := by
  refine ⟨openNormThickening C 1, ?_, ?_, ?_⟩
  · exact hne.mono (subset_openNormThickening C zero_lt_one)
  · intro x hx
    simpa using norm_le_of_mem_openNormThickening hM hx
  · exact hasBushSplittings_openNormThickening hε zero_lt_one hC

/-- Stability forces the usual closed-convex-hull dentability conclusion for
every bounded nonempty set. The remaining analytic bridge is dentability⇒RNP. -/
theorem exists_point_outside_closedConvexHull_of_variationStability [CompleteSpace X]
    (h : HasPiecewiseAffineVariationStability X) {C : Set X} (hne : C.Nonempty)
    (M : ℝ≥0) (hM : ∀ x ∈ C, ‖x‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ C, x ∉ closure (convexHull ℝ {y ∈ C | ε ≤ ‖y - x‖}) := by
  by_contra! hC
  obtain ⟨B, hB, hbound, hsplit⟩ :=
    exists_bounded_exact_bush_of_closedConvexHull hne hε M hM hC
  exact not_piecewiseAffineVariationStability_of_bush hB (half_pos hε) (M + 1) hbound hsplit h

/-- Norm dentability of every bounded nonempty set, expressed using closed
convex hulls of points outside a ball. This is a geometric property, not a
replacement definition of `HasRNP`. -/
def HasBoundedSetDentability (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ C : Set X, C.Nonempty → ∀ M : ℝ≥0, (∀ x ∈ C, ‖x‖ ≤ M) →
    ∀ ε : ℝ, 0 < ε → ∃ x ∈ C,
      x ∉ closure (convexHull ℝ {y ∈ C | ε ≤ ‖y - x‖})

theorem boundedSetDentability_of_variationStability [CompleteSpace X]
    (h : HasPiecewiseAffineVariationStability X) : HasBoundedSetDentability X := by
  intro C hne M hM ε hε
  exact exists_point_outside_closedConvexHull_of_variationStability h hne M hM hε

/-- The direction from the original vector-measure definition is already
available through the proved variation-stability theorem. -/
theorem boundedSetDentability_of_rnp [CompleteSpace X] (h : HasRNP X) :
    HasBoundedSetDentability X := by
  exact boundedSetDentability_of_variationStability (variation_stability_conditions_of_rnp h).2

/-- A separating functional gives a nonempty slice contained in an arbitrarily
small ball. No closedness or convexity assumption on C is needed. -/
theorem exists_small_slice_of_boundedSetDentability (h : HasBoundedSetDentability X)
    {C : Set X} (hne : C.Nonempty) (M : ℝ≥0) (hM : ∀ x ∈ C, ‖x‖ ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : StrongDual ℝ X) (a : ℝ) (x : X), x ∈ C ∧ a < f x ∧
      ∀ y ∈ C, a < f y → ‖y - x‖ < ε := by
  obtain ⟨x, hx, hout⟩ := h C hne M hM ε hε
  obtain ⟨f, a, hfar, hfx⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ {y ∈ C | ε ≤ ‖y - x‖}).closure isClosed_closure hout
  refine ⟨f, a, x, hx, hfx, ?_⟩
  intro y hy hfy
  by_contra! hdist
  have hyfar : y ∈ closure (convexHull ℝ {y ∈ C | ε ≤ ‖y - x‖}) :=
    subset_closure (subset_convexHull ℝ _ ⟨hy, hdist⟩)
  exact (hfar y hyfar).not_gt hfy

theorem exists_small_slice_of_variationStability [CompleteSpace X]
    (h : HasPiecewiseAffineVariationStability X) {C : Set X} (hne : C.Nonempty)
    (M : ℝ≥0) (hM : ∀ x ∈ C, ‖x‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : StrongDual ℝ X) (a : ℝ) (x : X), x ∈ C ∧ a < f x ∧
      ∀ y ∈ C, a < f y → ‖y - x‖ < ε := by
  exact exists_small_slice_of_boundedSetDentability
    (boundedSetDentability_of_variationStability h) hne M hM hε

end Publication9
