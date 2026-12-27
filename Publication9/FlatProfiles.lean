module

public import Publication9.AmenableProfiles
public import Publication9.RcProfiles

/-! Constant-sequence instance of Main-2026-12-11.tex `lem:profiles`.
The compact dynamical and analytic inputs are separated into leaf modules. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- Main.tex `lem:profiles`; compactness is in the ultrafilter topology. -/
theorem flat_profiles [Semigroup S] [Nonempty S] (hAR : InAR S) (K : Set X)
    (hne : K.Nonempty) (hw : WeaklyCompact K) (hc : Convex ℝ K)
    (T : NonexpansiveAction S K) (hmin : MinimalInvariant T) :
    ∃ L : Set (Ultrafilter S), L.Nonempty ∧ IsCompact L ∧
      (∀ s, LeftTranslate s '' L = L) ∧
      ∃ ρ : X → ℝ, ∀ x ∈ K,
        Metric.diam K / 2 ≤ ρ x ∧ FlatProfiles T L x (ρ x) := by
  classical
  obtain ⟨L, hL, hsurj⟩ := exists_minimal_ultrafilter_action_of_inAR hAR
  have hex (x : X) (hx : x ∈ K) :
      ∃ r : ℝ, Metric.diam K / 2 ≤ r ∧ FlatProfiles T L x r := by
    obtain ⟨F⟩ := T.exists_distanceFamily hw hx
    let P : CompactActionProfiles T (LeftTranslate (S := S)) L (Metric.diam K) := {
      profile := F.profile
      continuous := F.continuous
      lipschitz := F.lipschitz
      convex := fun ω _ => (F.convex ω).subset (subset_univ K) hc
      nonneg := fun ω _ p _ => F.nonneg ω p
      upper := fun ω _ p hp => F.le_diam hw.isBounded (fun s => T.mapsTo s hx) ω hp
      shift := fun s ω _ p hp => UltrafilterDistanceFamily.action_shift_le T hx F s ω hp }
    have hconstant : ∃ r : ℝ, ∀ ω ∈ L, ∀ p ∈ K, P.profile ω p = r := by
      rcases hAR with hAmen | hRc
      · obtain ⟨m⟩ := hAmen
        exact P.constant_of_amenable hL continuous_leftTranslate leftTranslate_mul
          hne hw.isClosed hmin Metric.diam_nonneg m
      · exact P.constant_of_rightReversibleModuloRc hL continuous_leftTranslate
          leftTranslate_mul hsurj hRc.2 hne hw.isClosed hmin
    obtain ⟨r, hr⟩ := hconstant
    exact ⟨r, UltrafilterDistanceFamily.flatProfiles_and_radius T F hne hL.1 r hr⟩
  choose r hr using hex
  refine ⟨L, hL.1, hL.2.1, hsurj, (fun x => if hx : x ∈ K then r x hx else 0), ?_⟩
  intro x hx
  simp only [dite_eq_left hx]
  exact hr x hx

end Publication9
