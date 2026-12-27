module

public import Publication9.Adaptive
public import Publication9.GoebelKarlovitz
public import Publication9.VariationStability

/-! Verified analytic wrappers used by the current manuscript.
The former resolvent statement is preserved in Archive/ResolventStatements.lean. -/

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal

namespace Publication9
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- External Goebel--Karlovitz lemma, needed by the single-map branch. -/
theorem goebel_karlovitz (C : Set X) (hC : C.Nonempty)
    (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (T : X → X) (hm : MapsTo T C C) (hn : IsNonexpansiveOn C T)
    (hmin : MinimalForMap C T) (y : ℕ → X) (hy : ∀ n, y n ∈ C)
    (happrox : Tendsto (fun n => ‖T (y n) - y n‖) atTop (𝓝 0)) :
    ∀ p ∈ C, Tendsto (fun n => ‖y n - p‖) atTop (𝓝 (Metric.diam C)) := by
  exact goebel_karlovitz_of_minimal C hC hw hc T hm hn hmin y hy happrox

/-- Main.tex `lem:variation-stability`, using extended total variation. -/
theorem variation_stability (hRNP : HasRNP X) (R : Set (ℝ → X))
    (hne : R.Nonempty) (M : ℝ≥0)
    (hlip : ∀ γ ∈ R, LipschitzOnWith M γ (Icc 0 1))
    (c : ℝ) (hc : 0 < c) :
    ∃ γ ∈ R, ∃ ε : ℝ, 0 < ε ∧
      ∀ β ∈ R, (∀ t ∈ Icc (0 : ℝ) 1, ‖β t - γ t‖ < ε) →
        eVariationOn (fun t => β t - γ t) (Icc (0 : ℝ) 1) < ENNReal.ofReal c := by
  exact variation_stability_of_rnp hRNP R hne M hlip c hc

end Publication9
