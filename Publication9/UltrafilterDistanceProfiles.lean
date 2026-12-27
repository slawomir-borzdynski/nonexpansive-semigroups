module

public import Publication9.MinimalActionMean
public import Publication9.GoebelKarlovitz

/-! Continuous ultrafilter distance families for the constant-sequence case
of Main-2026-12-11.tex `lem:profiles`. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9
variable {S : Type} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The same orbit has compatible continuous distance profiles at all ultrafilters. -/
structure UltrafilterDistanceFamily (orbit : S → X) where
  profile : Ultrafilter S → X → ℝ
  tendsto : ∀ (ω : Ultrafilter S) (p : X), Tendsto (fun s => dist p (orbit s)) (ω : Filter S) (𝓝 (profile ω p))
  continuous : ∀ (p : X), Continuous (fun ω => profile ω p)
  lipschitz : ∀ (ω : Ultrafilter S), LipschitzWith 1 (profile ω)
  convex : ∀ (ω : Ultrafilter S), ConvexOn ℝ univ (profile ω)

/-- Compact real intervals give simultaneous continuous extensions of all distances. -/
theorem exists_ultrafilterDistanceFamily [Nonempty S] {C : Set X}
    (hb : Bornology.IsBounded C) (orbit : S → X) (ho : ∀ s, orbit s ∈ C) :
    Nonempty (UltrafilterDistanceFamily orbit) := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hb
  let φ (p : X) (s : S) : Icc (0 : ℝ) (‖p‖ + B) :=
    ⟨dist p (orbit s), dist_nonneg, by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add (le_refl _) (hB _ (ho s)))⟩
  let f (ω : Ultrafilter S) (p : X) : ℝ :=
    ((Ultrafilter.extend (φ p) ω : Icc (0 : ℝ) (‖p‖ + B)) : ℝ)
  have ht (ω : Ultrafilter S) (p : X) :
      Tendsto (fun s => dist p (orbit s)) (ω : Filter S) (𝓝 (f ω p)) := by
    have hφ : Tendsto (φ p) (ω : Filter S) (𝓝 (Ultrafilter.extend (φ p) ω)) :=
      ultrafilter_extend_eq_iff.mp rfl
    exact continuous_subtype_val.continuousAt.tendsto.comp hφ
  refine ⟨⟨f, ht, ?_, ?_, ?_⟩⟩
  · intro p
    exact continuous_subtype_val.comp (continuous_ultrafilter_extend (φ p))
  · intro ω
    apply LipschitzWith.of_dist_le_mul
    intro p q
    simp only [NNReal.coe_one, one_mul]
    exact le_of_tendsto ((ht ω p).dist (ht ω q))
      (Eventually.of_forall fun s => dist_dist_dist_le_left p q (orbit s))
  · intro ω
    refine ⟨convex_univ, ?_⟩
    intro p _ q _ a b ha hb hab
    exact le_of_tendsto_of_tendsto (ht ω (a • p + b • q))
      (((ht ω p).const_mul a).add ((ht ω q).const_mul b))
      (Eventually.of_forall fun s => (convexOn_dist (orbit s) convex_univ).2
        (mem_univ p) (mem_univ q) ha hb hab)

namespace NonexpansiveAction
variable [Semigroup S] [Nonempty S] {K : Set X}

/-- Distance-family input for each starting point of the action. -/
theorem exists_distanceFamily (T : NonexpansiveAction S K) (hw : WeaklyCompact K)
    {x : X} (hx : x ∈ K) : Nonempty (UltrafilterDistanceFamily (fun s => T.map s x)) :=
  exists_ultrafilterDistanceFamily hw.isBounded _ (fun s => T.mapsTo s hx)

end NonexpansiveAction

namespace UltrafilterDistanceFamily
variable {orbit : S → X} (F : UltrafilterDistanceFamily orbit)

/-- A distance profile is nonnegative. -/
theorem nonneg (ω : Ultrafilter S) (p : X) : 0 ≤ F.profile ω p := by
  exact ge_of_tendsto (F.tendsto ω p) (Eventually.of_forall fun _ => dist_nonneg)

/-- The diameter bounds the profile on a bounded invariant domain. -/
theorem le_diam {C : Set X} (hb : Bornology.IsBounded C) (ho : ∀ s, orbit s ∈ C)
    (ω : Ultrafilter S) {p : X} (hp : p ∈ C) : F.profile ω p ≤ Metric.diam C := by
  exact le_of_tendsto (F.tendsto ω p)
    (Eventually.of_forall fun s => Metric.dist_le_diam_of_mem hb hp (ho s))

/-- A constant profile automatically has at least half the diameter. -/
theorem half_diam_le {C : Set X} (hne : C.Nonempty)
    (ω : Ultrafilter S) (r : ℝ) (hr : ∀ p ∈ C, F.profile ω p = r) :
    Metric.diam C / 2 ≤ r := by
  have hd : Metric.diam C ≤ r + r :=
    Metric.diam_le_of_forall_dist_le_of_nonempty hne (fun p hp q hq => by
      have h := ge_of_tendsto ((F.tendsto ω p).add (F.tendsto ω q))
        (Eventually.of_forall fun s => dist_triangle_right p q (orbit s))
      rwa [hr p hp, hr q hq] at h)
  linarith

/-- The nonexpansive shift inequality; no continuity of the action is assumed. -/
theorem action_shift_le [Semigroup S] {K : Set X}
    (T : NonexpansiveAction S K) {x : X} (hx : x ∈ K)
    (F : UltrafilterDistanceFamily (fun t => T.map t x))
    (s : S) (ω : Ultrafilter S) {p : X} (hp : p ∈ K) :
    F.profile (LeftTranslate s ω) (T.map s p) ≤ F.profile ω p := by
  have ht := (tendsto_leftTranslate_iff
    (fun t => dist (T.map s p) (T.map t x)) s ω _).mp
      (F.tendsto (LeftTranslate s ω) (T.map s p))
  apply le_of_tendsto_of_tendsto ht (F.tendsto ω p)
  exact Eventually.of_forall fun t => by
    change dist (T.map s p) (T.map (s * t) x) ≤ dist p (T.map t x)
    rw [T.mul_apply s t x hx, dist_eq_norm, dist_eq_norm]
    exact T.nonexpansive s p hp (T.map t x) (T.mapsTo t hx)

/-- Constant values give precisely the profile and radius contract used by Rebase. -/
theorem flatProfiles_and_radius [Semigroup S] {K : Set X}
    (T : NonexpansiveAction S K) {x : X}
    (F : UltrafilterDistanceFamily (fun t => T.map t x))
    (hne : K.Nonempty) {L : Set (Ultrafilter S)} (hL : L.Nonempty)
    (r : ℝ) (hr : ∀ ω ∈ L, ∀ p ∈ K, F.profile ω p = r) :
    Metric.diam K / 2 ≤ r ∧ FlatProfiles T L x r := by
  obtain ⟨ω, hω⟩ := hL
  refine ⟨F.half_diam_le hne ω r (hr ω hω), ?_⟩
  intro η hη p hp
  have ht := F.tendsto η p
  rw [hr η hη p hp] at ht
  simpa only [dist_eq_norm, norm_sub_rev] using ht

end UltrafilterDistanceFamily

/-- The entire analytic distance-family input is available for every orbit. -/
theorem NonexpansiveAction.exists_distanceFamily_with_shift [Semigroup S] [Nonempty S]
    {K : Set X} (T : NonexpansiveAction S K) (hw : WeaklyCompact K)
    {x : X} (hx : x ∈ K) :
    ∃ F : UltrafilterDistanceFamily (fun t => T.map t x),
      ∀ s ω p, p ∈ K → F.profile (LeftTranslate s ω) (T.map s p) ≤ F.profile ω p := by
  obtain ⟨F⟩ := T.exists_distanceFamily hw hx
  exact ⟨F, fun s ω _ hp => UltrafilterDistanceFamily.action_shift_le T hx F s ω hp⟩

end Publication9
