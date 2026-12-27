module

public import Publication9.SequenceProfileRadius
public import Publication9.ManuscriptClasses

/-! The minimum and the common-ultrafilter quantifiers in `lem:profiles`
of Main-2026-12-12.tex, without any RNP assumption. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A constant profile attains the infimum defining the relative radius. -/
theorem SequenceDistanceFamily.isLeast_radius_of_constant
    {K : Set X} {u : S → ℕ → X} (F : SequenceDistanceFamily u)
    (hne : K.Nonempty) (hw : WeaklyCompact K) (hu : ∀ s n, u s n ∈ K)
    (ω : Ultrafilter S) (r : ℝ) (hr : ∀ p ∈ K, F.profile ω p = r) :
    IsLeast {R : ℝ | ∃ c ∈ K, ∀ p ∈ K, dist c p ≤ R}
      (relativeChebyshevRadius K) := by
  obtain ⟨c, hc, hcr⟩ := F.exists_center_of_constant hw hu ω r hr
  have heq := F.radius_eq_of_constant hne hw hu ω r hr
  refine ⟨heq ▸ ⟨c, hc, hcr⟩, ?_⟩
  have hb : BddBelow {R : ℝ | ∃ c ∈ K, ∀ p ∈ K, dist c p ≤ R} := by
    refine ⟨0, ?_⟩
    rintro R ⟨z, hz, hR⟩
    simpa only [dist_self] using hR z hz
  intro R hR
  exact csInf_le hb hR

/-- The relative Chebyshev radius is a minimum, not only an infimum. -/
theorem exists_chebyshev_center_of_minimal [Semigroup S] [Nonempty S]
    (hAR : InAR0 S) (K : Set X) (hne : K.Nonempty) (hw : WeaklyCompact K)
    (hc : Convex ℝ K) (T : NonexpansiveAction S K) (hmin : MinimalInvariant T) :
    IsLeast {R : ℝ | ∃ c ∈ K, ∀ p ∈ K, dist c p ≤ R}
      (relativeChebyshevRadius K) := by
  obtain ⟨L, hL, _, _, hseq⟩ := constant_sequence_profiles hAR K hne hw hc T hmin
  obtain ⟨a, ha⟩ := hne
  obtain ⟨ω, hω⟩ := hL
  obtain ⟨F, r, hr⟩ := hseq (fun _ => a) (fun _ => ha)
  exact F.isLeast_radius_of_constant ⟨a, ha⟩ hw (fun s _ => T.mapsTo s ha) ω r (hr ω hω)

/-- The attained admissible radius is exactly min over centers of sup distances. -/
theorem relativeChebyshevRadius_minimum {K : Set X} (hne : K.Nonempty)
    (hb : Bornology.IsBounded K)
    (hmin : IsLeast {R : ℝ | ∃ c ∈ K, ∀ p ∈ K, dist c p ≤ R}
      (relativeChebyshevRadius K)) :
    ∃ c ∈ K, sSup ((fun q => dist c q) '' K) = relativeChebyshevRadius K ∧
      ∀ p ∈ K, relativeChebyshevRadius K ≤ sSup ((fun q => dist p q) '' K) := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hb
  have hbounded (p : X) : BddAbove ((fun q => dist p q) '' K) := by
    refine ⟨‖p‖ + B, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    change dist p q ≤ ‖p‖ + B
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hB q hq))
  have hlower (p : X) (hp : p ∈ K) :
      relativeChebyshevRadius K ≤ sSup ((fun q => dist p q) '' K) := by
    apply hmin.2
    exact ⟨p, hp, fun q hq => le_csSup (hbounded p) ⟨q, hq, rfl⟩⟩
  obtain ⟨c, hc, hcr⟩ := hmin.1
  refine ⟨c, hc, le_antisymm ?_ (hlower c hc), hlower⟩
  apply csSup_le (hne.image _)
  rintro _ ⟨q, hq, rfl⟩
  exact hcr q hq

/-- Full sequential profiles with one L for all sequences and an attained radius. -/
theorem manuscript_sequence_profiles [Semigroup S] [Nonempty S] (hAR : InAR0 S)
    (K : Set X) (hne : K.Nonempty) (hw : WeaklyCompact K) (hc : Convex ℝ K)
    (T : NonexpansiveAction S K) (hmin : MinimalInvariant T) :
    IsLeast {R : ℝ | ∃ c ∈ K, ∀ p ∈ K, dist c p ≤ R}
      (relativeChebyshevRadius K) ∧
    (∃ c ∈ K, sSup ((fun q => dist c q) '' K) = relativeChebyshevRadius K ∧
      ∀ p ∈ K, relativeChebyshevRadius K ≤ sSup ((fun q => dist p q) '' K)) ∧
    ∃ L : Set (Ultrafilter S), L.Nonempty ∧ IsCompact L ∧
      (∀ s, LeftTranslate s '' L = L) ∧
      ∀ (u : ℕ → X), (∀ n, u n ∈ K) →
        ∀ ω ∈ L, ∀ p ∈ K,
          Tendsto (fun s => limsup (fun n => ‖T.map s (u n) - p‖) atTop)
            (ω : Filter S) (𝓝 (relativeChebyshevRadius K)) := by
  have hr := exists_chebyshev_center_of_minimal hAR K hne hw hc T hmin
  exact ⟨hr, relativeChebyshevRadius_minimum hne hw.isBounded hr,
    full_sequence_profiles hAR K hne hw hc T hmin⟩

end Publication9
