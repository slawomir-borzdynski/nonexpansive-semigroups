module

public import Publication9.FlatProfiles

/-! Distance profiles for arbitrary sequences, Main-2026-12-12.tex `lem:profiles`.
The inner limit is the real limsup along atTop, not an arbitrarily chosen
ultrafilter limit or a constant-sequence specialization. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The asymptotic distance of a bounded sequence from a point. -/
def sequenceDistance (u : ℕ → X) (p : X) : ℝ :=
  limsup (fun n => dist p (u n)) atTop

/-- A fixed upper bound on the sequence bounds its asymptotic distance. -/
theorem sequenceDistance_nonneg {K : Set X} (hb : Bornology.IsBounded K)
    (u : ℕ → X) (hu : ∀ n, u n ∈ K) (p : X) : 0 ≤ sequenceDistance u p := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hb
  have hbounded (q : X) : atTop.IsBoundedUnder (· ≤ ·) (fun n => dist q (u n)) :=
    by
      refine ⟨‖q‖ + B, ?_⟩
      change ∀ᶠ n in atTop, dist q (u n) ≤ ‖q‖ + B
      exact Eventually.of_forall fun n => by
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl (hB _ (hu n)))
  exact le_limsup_of_le (hbounded p) (fun b hb => by
    obtain ⟨n, hn⟩ := hb.exists
    exact dist_nonneg.trans hn)

theorem sequenceDistance_le {K : Set X} (hb : Bornology.IsBounded K)
    (u : ℕ → X) (hu : ∀ n, u n ∈ K) (p : X) (R : ℝ)
    (hR : ∀ n, dist p (u n) ≤ R) : sequenceDistance u p ≤ R := by
  exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop (fun n => dist_nonneg))
    (Eventually.of_forall hR)

theorem sequenceDistance_lipschitz {K : Set X} (hb : Bornology.IsBounded K)
    (u : ℕ → X) (hu : ∀ n, u n ∈ K) : LipschitzWith 1 (sequenceDistance u) := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hb
  have hbounded (q : X) : atTop.IsBoundedUnder (· ≤ ·) (fun n => dist q (u n)) :=
    by
      refine ⟨‖q‖ + B, ?_⟩
      change ∀ᶠ n in atTop, dist q (u n) ≤ ‖q‖ + B
      exact Eventually.of_forall fun n => by
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl (hB _ (hu n)))
  have hle (p q : X) : sequenceDistance u p ≤ sequenceDistance u q + dist p q := by
    apply (limsup_le_iff' (isCoboundedUnder_le_of_le atTop (fun n => dist_nonneg))
      (hbounded p)).2
    intro a ha
    have hq : ∀ᶠ n in atTop, dist q (u n) < a - dist p q :=
      eventually_lt_of_limsup_lt (by change sequenceDistance u q < _; linarith) (hbounded q)
    exact hq.mono (fun n hn => (dist_triangle p q (u n)).trans (by linarith))
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  apply abs_le.mpr
  constructor
  · have h := hle q p
    rw [dist_comm q p] at h
    linarith
  · linarith [hle p q]

theorem sequenceDistance_convex {K : Set X} (hb : Bornology.IsBounded K)
    (u : ℕ → X) (hu : ∀ n, u n ∈ K) : ConvexOn ℝ univ (sequenceDistance u) := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hb
  have hbounded (q : X) : atTop.IsBoundedUnder (· ≤ ·) (fun n => dist q (u n)) :=
    by
      refine ⟨‖q‖ + B, ?_⟩
      change ∀ᶠ n in atTop, dist q (u n) ≤ ‖q‖ + B
      exact Eventually.of_forall fun n => by
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl (hB _ (hu n)))
  refine ⟨convex_univ, ?_⟩
  intro p _ q _ a b ha hb hab
  change sequenceDistance u (a • p + b • q) ≤ a * sequenceDistance u p + b * sequenceDistance u q
  apply le_of_forall_pos_le_add
  intro ε hε
  have hp : ∀ᶠ n in atTop, dist p (u n) < sequenceDistance u p + ε :=
    eventually_lt_of_limsup_lt (by change sequenceDistance u p < _; linarith) (hbounded p)
  have hq : ∀ᶠ n in atTop, dist q (u n) < sequenceDistance u q + ε :=
    eventually_lt_of_limsup_lt (by change sequenceDistance u q < _; linarith) (hbounded q)
  apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop (fun n => dist_nonneg))
  filter_upwards [hp, hq] with n hn hm
  have hconv := (convexOn_dist (u n) convex_univ).2 (mem_univ p) (mem_univ q) ha hb hab
  change dist (a • p + b • q) (u n) ≤ a * dist p (u n) + b * dist q (u n) at hconv
  have hmul := add_le_add (mul_le_mul_of_nonneg_left hn.le ha) (mul_le_mul_of_nonneg_left hm.le hb)
  nlinarith [hconv.trans hmul]

/-- Simultaneous continuous extensions of all sequential limsup distances. -/
structure SequenceDistanceFamily (u : S → ℕ → X) where
  profile : Ultrafilter S → X → ℝ
  tendsto : ∀ (ω : Ultrafilter S) (p : X),
    Tendsto (fun s => sequenceDistance (u s) p) (ω : Filter S) (𝓝 (profile ω p))
  continuous : ∀ p, Continuous (fun ω => profile ω p)
  lipschitz : ∀ ω, LipschitzWith 1 (profile ω)
  convex : ∀ ω, ConvexOn ℝ univ (profile ω)

/-- No common weak limit of the sequence is assumed. -/
theorem exists_sequenceDistanceFamily [Nonempty S] {K : Set X}
    (hb : Bornology.IsBounded K) (u : S → ℕ → X) (hu : ∀ s n, u s n ∈ K) :
    Nonempty (SequenceDistanceFamily u) := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hb
  let φ (p : X) (s : S) : Icc (0 : ℝ) (‖p‖ + B) :=
    ⟨sequenceDistance (u s) p, sequenceDistance_nonneg hb (u s) (hu s) p,
      sequenceDistance_le hb (u s) (hu s) p (‖p‖ + B) (fun n => by
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl (hB _ (hu s n))))⟩
  let f (ω : Ultrafilter S) (p : X) : ℝ :=
    ((Ultrafilter.extend (φ p) ω : Icc (0 : ℝ) (‖p‖ + B)) : ℝ)
  have ht (ω : Ultrafilter S) (p : X) :
      Tendsto (fun s => sequenceDistance (u s) p) (ω : Filter S) (𝓝 (f ω p)) := by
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
      (Eventually.of_forall fun s => by
        simpa only [NNReal.coe_one, one_mul] using
          (sequenceDistance_lipschitz hb (u s) (hu s)).dist_le_mul p q)
  · intro ω
    refine ⟨convex_univ, ?_⟩
    intro p _ q _ a b ha hb' hab
    exact le_of_tendsto_of_tendsto (ht ω (a • p + b • q))
      (((ht ω p).const_mul a).add ((ht ω q).const_mul b))
      (Eventually.of_forall fun s => (sequenceDistance_convex hb (u s) (hu s)).2
        (mem_univ p) (mem_univ q) ha hb' hab)

namespace SequenceDistanceFamily
variable {u : S → ℕ → X} (F : SequenceDistanceFamily u)

theorem nonneg {K : Set X} (hb : Bornology.IsBounded K) (hu : ∀ s n, u s n ∈ K)
    (ω : Ultrafilter S) (p : X) : 0 ≤ F.profile ω p :=
  ge_of_tendsto (F.tendsto ω p) (Eventually.of_forall fun s =>
    sequenceDistance_nonneg hb (u s) (hu s) p)

theorem le_diam {K : Set X} (hb : Bornology.IsBounded K) (hu : ∀ s n, u s n ∈ K)
    (ω : Ultrafilter S) {p : X} (hp : p ∈ K) : F.profile ω p ≤ Metric.diam K :=
  le_of_tendsto (F.tendsto ω p) (Eventually.of_forall fun s =>
    sequenceDistance_le hb (u s) (hu s) p (Metric.diam K)
      (fun n => Metric.dist_le_diam_of_mem hb hp (hu s n)))

end SequenceDistanceFamily

namespace NonexpansiveAction
variable [Semigroup S] [Nonempty S] {K : Set X}

/-- The nonexpansive shift passes through both the limsup and outer limit. -/
theorem sequence_profile_shift (T : NonexpansiveAction S K) (hw : WeaklyCompact K)
    (u : ℕ → X) (hu : ∀ n, u n ∈ K)
    (F : SequenceDistanceFamily (fun s n => T.map s (u n)))
    (s : S) (ω : Ultrafilter S) {p : X} (hp : p ∈ K) :
    F.profile (LeftTranslate s ω) (T.map s p) ≤ F.profile ω p := by
  have ht := (tendsto_leftTranslate_iff
    (fun t => sequenceDistance (fun n => T.map t (u n)) (T.map s p)) s ω _).mp
      (F.tendsto (LeftTranslate s ω) (T.map s p))
  apply le_of_tendsto_of_tendsto ht (F.tendsto ω p)
  apply Eventually.of_forall
  intro t
  have hb : atTop.IsBoundedUnder (· ≤ ·) (fun n => dist p (T.map t (u n))) := by
    refine ⟨Metric.diam K, ?_⟩
    change ∀ᶠ n in atTop, dist p (T.map t (u n)) ≤ Metric.diam K
    exact Eventually.of_forall fun n => Metric.dist_le_diam_of_mem hw.isBounded hp (T.mapsTo t (hu n))
  exact limsup_le_limsup
    (Eventually.of_forall fun n => by
      change dist (T.map s p) (T.map (s * t) (u n)) ≤ dist p (T.map t (u n))
      rw [T.mul_apply s t (u n) (hu n), dist_eq_norm, dist_eq_norm]
      exact T.nonexpansive s p hp (T.map t (u n)) (T.mapsTo t (hu n)))
    (isCoboundedUnder_le_of_le atTop (fun n => dist_nonneg)) hb

end NonexpansiveAction

/-- The same compact minimal L makes every sequential profile constant. -/
theorem constant_sequence_profiles [Semigroup S] [Nonempty S] (hAR : InAR S)
    (K : Set X) (hne : K.Nonempty) (hw : WeaklyCompact K) (hc : Convex ℝ K)
    (T : NonexpansiveAction S K) (hmin : MinimalInvariant T) :
    ∃ L : Set (Ultrafilter S), L.Nonempty ∧ IsCompact L ∧
      (∀ s, LeftTranslate s '' L = L) ∧
      ∀ (u : ℕ → X), (∀ n, u n ∈ K) →
        ∃ F : SequenceDistanceFamily (fun s n => T.map s (u n)),
          ∃ r : ℝ, ∀ ω ∈ L, ∀ p ∈ K, F.profile ω p = r := by
  obtain ⟨L, hL, hsurj⟩ := exists_minimal_ultrafilter_action_of_inAR hAR
  refine ⟨L, hL.1, hL.2.1, hsurj, ?_⟩
  intro u hu
  obtain ⟨F⟩ := exists_sequenceDistanceFamily hw.isBounded
    (fun s n => T.map s (u n)) (fun s n => T.mapsTo s (hu n))
  let P : CompactActionProfiles T (LeftTranslate (S := S)) L (Metric.diam K) := {
    profile := F.profile
    continuous := F.continuous
    lipschitz := F.lipschitz
    convex := fun ω _ => (F.convex ω).subset (subset_univ K) hc
    nonneg := fun ω _ p _ => F.nonneg hw.isBounded (fun s n => T.mapsTo s (hu n)) ω p
    upper := fun ω _ p hp => F.le_diam hw.isBounded (fun s n => T.mapsTo s (hu n)) ω hp
    shift := fun s ω _ p hp => T.sequence_profile_shift hw u hu F s ω hp }
  refine ⟨F, ?_⟩
  rcases hAR with hAmen | hRc
  · obtain ⟨m⟩ := hAmen
    exact P.constant_of_amenable hL continuous_leftTranslate leftTranslate_mul
      hne hw.isClosed hmin Metric.diam_nonneg m
  · exact P.constant_of_rightReversibleModuloRc hL continuous_leftTranslate
      leftTranslate_mul hsurj hRc.2 hne hw.isClosed hmin

end Publication9
