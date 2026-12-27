module

public import Publication9.SequenceProfileRadius

/-! The AFPS remark following `lem:profiles`, Main-2026-12-12.tex.
No amenability or reversibility assumption is needed for this result. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Semigroup S]

/-- AFPS distances converge to the relative radius on a minimal domain. -/
theorem semigroup_afps_radius {K : Set X} (hne : K.Nonempty)
    (hw : WeaklyCompact K) (hc : Convex ℝ K)
    (T : NonexpansiveAction S K) (hmin : MinimalInvariant T)
    (u : ℕ → X) (hu : ∀ n, u n ∈ K)
    (happrox : ∀ s, Tendsto (fun n => ‖T.map s (u n) - u n‖) atTop (𝓝 0)) :
    ∀ p ∈ K, Tendsto (fun n => ‖u n - p‖) atTop (𝓝 (relativeChebyshevRadius K)) := by
  intro p hp
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro ω hω
  obtain ⟨F⟩ := exists_ultrafilterDistanceFamily hw.isBounded u hu
  have hnoninc : ∀ s q, q ∈ K → F.profile ω (T.map s q) ≤ F.profile ω q := by
    intro s q hq
    have hdefect := (happrox s).mono_left hω
    have hbound (n : ℕ) : dist (T.map s q) (u n) ≤
        dist q (u n) + ‖T.map s (u n) - u n‖ := by
      calc
        _ ≤ dist (T.map s q) (T.map s (u n)) + dist (T.map s (u n)) (u n) :=
          dist_triangle _ _ _
        _ ≤ _ := by
          simpa only [dist_eq_norm] using
            add_le_add (T.nonexpansive s q hq (u n) (hu n)) (le_refl ‖T.map s (u n) - u n‖)
    have h := le_of_tendsto_of_tendsto (F.tendsto ω (T.map s q))
      ((F.tendsto ω q).add hdefect) (Eventually.of_forall hbound)
    simpa only [add_zero] using h
  have hconst := hmin.convex_function_constant hw.isClosed
    (fun q => F.profile ω q) (F.lipschitz ω).continuous.continuousOn
    ((F.convex ω).subset (subset_univ K) hc) hnoninc
  let G : SequenceDistanceFamily (fun n : ℕ => fun _ : ℕ => u n) := {
    profile := F.profile
    tendsto := fun η q => by
      simpa only [sequenceDistance, limsup_const] using F.tendsto η q
    continuous := F.continuous
    lipschitz := F.lipschitz
    convex := F.convex }
  have heq := G.radius_eq_of_constant hne hw (fun n _ => hu n) ω (F.profile ω p)
    (fun q hq => hconst q hq p hp)
  have ht := F.tendsto ω p
  rw [heq] at ht
  simpa only [dist_eq_norm, norm_sub_rev] using ht

/-- Its limsup formulation is consistent with the full sequential profiles. -/
theorem semigroup_afps_sequenceDistance {K : Set X} (hne : K.Nonempty)
    (hw : WeaklyCompact K) (hc : Convex ℝ K)
    (T : NonexpansiveAction S K) (hmin : MinimalInvariant T)
    (u : ℕ → X) (hu : ∀ n, u n ∈ K)
    (happrox : ∀ s, Tendsto (fun n => ‖T.map s (u n) - u n‖) atTop (𝓝 0)) :
    ∀ p ∈ K, sequenceDistance u p = relativeChebyshevRadius K := by
  intro p hp
  have h := (semigroup_afps_radius hne hw hc T hmin u hu happrox p hp).limsup_eq
  simpa only [sequenceDistance, dist_eq_norm, norm_sub_rev] using h

end Publication9
