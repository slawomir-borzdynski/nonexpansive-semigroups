module

public import Publication9.FiniteSwitchingObstruction
public import Publication9.FiniteDiagonalDensity
public import Publication9.UltrafilterLeftReversibility
public import Publication9.GoebelKarlovitz

/-! Full switching obstruction from minimality and a flat orbit profile. -/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Semigroup S] [Nonempty S]

/-- The finite density theorem discharges the last hypothesis of the analytic contradiction. -/
theorem switching_obstruction_finite (hRNP : HasRNP X)
    (K : Set X) (hw : WeaklyCompact K) (hc : Convex ℝ K) (hd : Metric.diam K = 1)
    (T : NonexpansiveAction S K) (hmin : MinimalInvariant T)
    (L : Set (Ultrafilter S)) (hL : L.Nonempty) (hsurj : ∀ s, LeftTranslate s '' L = L)
    (y : K) (r : ℝ) (hr : 0 < r) (hflat : FlatProfiles T L y.val r) : False := by
  obtain ⟨ω₀, hω₀⟩ := hL
  obtain ⟨x, hx, hweak⟩ := hw.exists_weak_ultrafilter_limit
    (fun a => T.map a y.val) (fun a => T.mapsTo a y.property) ω₀
  let x₀ : K := ⟨x, hx⟩
  have hLR := leftReversible_of_ultrafilter_surjective L ⟨ω₀, hω₀⟩ hsurj
  apply not_flatProfiles_of_finite_diagonal_approximation hRNP T L hw hc hd hLR hsurj
    y x₀ ω₀ hω₀ hweak ?_ r hr hflat
  intro η hη
  obtain ⟨E, hE⟩ := finite_diagonal_dense T L hw.isClosed hc hmin hLR ω₀ hω₀ x₀ y η hη
  exact ⟨E, hE.le⟩
end Publication9
