module

public import Publication9.SequenceDistanceProfiles
public import Publication9.WeakCurveLimits

/-! Identification of constant sequential profiles with the relative
Chebyshev radius, completing `lem:profiles` of Main-2026-12-12.tex. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Relative Chebyshev radius, expressed by its admissible center radii. -/
def relativeChebyshevRadius (K : Set X) : ℝ :=
  sInf {r : ℝ | ∃ c ∈ K, ∀ p ∈ K, dist c p ≤ r}

namespace SequenceDistanceFamily
variable {K : Set X} {u : S → ℕ → X} (F : SequenceDistanceFamily u)

/-- Two weak limits give a center; no weak continuity of an action is used. -/
theorem exists_center_of_constant (hw : WeaklyCompact K) (hu : ∀ s n, u s n ∈ K)
    (ω : Ultrafilter S) (r : ℝ) (hr : ∀ p ∈ K, F.profile ω p = r) :
    ∃ c ∈ K, ∀ p ∈ K, dist c p ≤ r := by
  let η : Ultrafilter ℕ := Ultrafilter.of atTop
  choose a ha hweak using fun s => hw.exists_weak_ultrafilter_limit (u s) (hu s) η
  obtain ⟨c, hc, hcw⟩ := hw.exists_weak_ultrafilter_limit a ha ω
  have hinner (s : S) (p : X) : dist (a s) p ≤ sequenceDistance (u s) p := by
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hw.isBounded
    have hb : atTop.IsBoundedUnder (· ≤ ·) (fun n => dist p (u s n)) := by
      refine ⟨‖p‖ + B, ?_⟩
      change ∀ᶠ n in atTop, dist p (u s n) ≤ ‖p‖ + B
      exact Eventually.of_forall fun n => by
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl (hB _ (hu s n)))
    apply le_of_forall_pos_le_add
    intro ε hε
    have hevent : ∀ᶠ n in atTop, dist p (u s n) < sequenceDistance (u s) p + ε :=
      eventually_lt_of_limsup_lt (by change sequenceDistance (u s) p < _; linarith) hb
    have hevent' := hevent.filter_mono (Ultrafilter.of_le (atTop : Filter ℕ))
    have h := norm_sub_le_of_weakTendsto (hweak s)
      (show WeakTendsto (fun _ : ℕ => p) (η : Filter ℕ) p from tendsto_const_nhds)
      (hevent'.mono fun n hn => by simpa only [dist_eq_norm, norm_sub_rev] using hn.le)
    simpa only [dist_eq_norm] using h
  refine ⟨c, hc, ?_⟩
  intro p hp
  apply le_of_forall_pos_le_add
  intro ε hε
  have ht := F.tendsto ω p
  rw [hr p hp] at ht
  have hevent := ht.eventually (gt_mem_nhds (show r < r + ε by linarith))
  have h := norm_sub_le_of_weakTendsto hcw
    (show WeakTendsto (fun _ : S => p) (ω : Filter S) p from tendsto_const_nhds)
    (hevent.mono fun s hs => by
      simpa only [dist_eq_norm] using (hinner s p).trans hs.le)
  simpa only [dist_eq_norm] using h

/-- Constancy determines the radius, rather than only a diameter lower bound. -/
theorem radius_eq_of_constant (hne : K.Nonempty) (hw : WeaklyCompact K)
    (hu : ∀ s n, u s n ∈ K) (ω : Ultrafilter S)
    (r : ℝ) (hr : ∀ p ∈ K, F.profile ω p = r) :
    r = relativeChebyshevRadius K := by
  obtain ⟨c, hc, hcr⟩ := F.exists_center_of_constant hw hu ω r hr
  have hb : BddBelow {R : ℝ | ∃ c ∈ K, ∀ p ∈ K, dist c p ≤ R} := by
    refine ⟨0, ?_⟩
    rintro R ⟨z, hz, hR⟩
    simpa only [dist_self] using hR z hz
  apply le_antisymm
  · apply le_csInf (show {R : ℝ | ∃ c ∈ K, ∀ p ∈ K, dist c p ≤ R}.Nonempty from
      ⟨r, c, hc, hcr⟩)
    rintro R ⟨p, hp, hR⟩
    have h := le_of_tendsto (F.tendsto ω p) (Eventually.of_forall fun s =>
      sequenceDistance_le hw.isBounded (u s) (hu s) p R (fun n => hR (u s n) (hu s n)))
    rwa [hr p hp] at h
  · exact csInf_le hb ⟨c, hc, hcr⟩

end SequenceDistanceFamily

/-- Full generalized Goebel--Karlovitz lemma, with one L for every sequence. -/
theorem full_sequence_profiles [Semigroup S] [Nonempty S] (hAR : InAR S)
    (K : Set X) (hne : K.Nonempty) (hw : WeaklyCompact K) (hc : Convex ℝ K)
    (T : NonexpansiveAction S K) (hmin : MinimalInvariant T) :
    ∃ L : Set (Ultrafilter S), L.Nonempty ∧ IsCompact L ∧
      (∀ s, LeftTranslate s '' L = L) ∧
      ∀ (u : ℕ → X), (∀ n, u n ∈ K) →
        ∀ ω ∈ L, ∀ p ∈ K,
          Tendsto (fun s => limsup (fun n => ‖T.map s (u n) - p‖) atTop)
            (ω : Filter S) (𝓝 (relativeChebyshevRadius K)) := by
  obtain ⟨L, hneL, hcomp, hsurj, hseq⟩ := constant_sequence_profiles hAR K hne hw hc T hmin
  refine ⟨L, hneL, hcomp, hsurj, ?_⟩
  intro u hu ω hω p hp
  obtain ⟨F, r, hr⟩ := hseq u hu
  have heq := F.radius_eq_of_constant hne hw (fun s n => T.mapsTo s (hu n)) ω r (hr ω hω)
  have ht := F.tendsto ω p
  rw [hr ω hω p hp, heq] at ht
  simpa only [sequenceDistance, dist_eq_norm, norm_sub_rev] using ht

end Publication9
