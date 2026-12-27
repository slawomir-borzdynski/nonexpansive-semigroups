module

public import Publication9.FiniteDeformationEstimates

/-! Switching contradiction with the finite diagonal approximation obligation explicit. -/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Semigroup S] [Nonempty S] {K : Set X}

/-- The entire analytic contradiction; finite diagonal approximation remains explicit. -/
theorem not_flatProfiles_of_finite_diagonal_approximation
    (hRNP : HasRNP X) (T : NonexpansiveAction S K) (L : Set (Ultrafilter S))
    (hw : WeaklyCompact K) (hc : Convex ℝ K) (hd : Metric.diam K = 1)
    (hLR : LeftReversible S) (hsurj : ∀ s, LeftTranslate s '' L = L)
    (y x : K) (ω₀ : Ultrafilter S) (hω₀ : ω₀ ∈ L)
    (hweak : WeakTendsto (fun a => T.map a y.val) (ω₀ : Filter S) x.val)
    (happrox : ∀ η : ℝ, 0 < η → ∃ E : FiniteActionResponseData T L,
      ‖(E.response.toFun (fun _ => x)).val - y.val‖ ≤ η)
    (r : ℝ) (hr : 0 < r) : ¬ FlatProfiles T L y.val r := by
  intro hflat
  obtain ⟨D, Γ, hΓ, ε, hε, hstable⟩ :=
    exists_variation_stable_finite_action_curve_from hRNP T L hw hc hd ⟨ω₀, hω₀⟩ y x
      (r / 2) (half_pos hr)
  obtain ⟨O, R, B, hmesh, heq, hclose, hfinite⟩ :=
    D.exists_ordered_deformation hw hc hd y x Γ hΓ hsurj r hr hflat ω₀ hω₀ hweak
      (ε / 8) (ε / 8) (by positivity) (by positivity)
  let D₀ := D.refine hc O.partition R
  let N : ℝ := Fintype.card B.Label
  let η : ℝ := min (ε / 8) (r / (16 * (N + 1)))
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨E, hE⟩ := happrox η hη
  obtain ⟨D', β, hβ, hlip, hb⟩ :=
    B.exists_finite_block_curve D₀.element D₀.orbit D₀.ultrafilter_mem E hw hd hLR hsurj
      η hη.le hE
  have huniform := B.block_uniform_close E.partition β hlip (ε / 8) η
    (fun i => (hmesh i).le) hb
  have hβΓ : ∀ t ∈ Icc (0 : ℝ) 1, ‖β t - Γ t‖ < ε := by
    intro t ht
    have H := norm_sub_le_norm_sub_add_norm_sub (β t) (B.gamma t) (Γ t)
    have hηε : η ≤ ε / 8 := min_le_left _ _
    linarith [huniform t ht, hclose t ht]
  have hlower := B.block_variation_lower E.partition β Γ η (3 * r / 4) hb hfinite
  have hηr : 16 * (N + 1) * η ≤ r := by
    have H : η ≤ r / (16 * (N + 1)) := min_le_right _ _
    have hp : 0 < 16 * (N + 1) := by positivity
    have H' := (le_div_iff₀ hp).mp H
    nlinarith
  have hlarge : r / 2 ≤ 3 * r / 4 - 2 * N * η := by nlinarith [hη.le]
  exact (not_lt_of_ge ((ENNReal.ofReal_le_ofReal hlarge).trans hlower))
    (hstable D' β hβ hβΓ)

end Publication9
