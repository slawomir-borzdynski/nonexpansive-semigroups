module

public import Publication9.Basic

/-! Uniform distance-profile estimates on norm-compact test sets, as used
in Main.tex when choosing the candidates in eq:candidate and eq:reference. -/

@[expose] public section
noncomputable section
open Set Filter Topology

namespace Publication9

/-- Pointwise convergence of distance profiles to a constant is uniform on compact sets. -/
theorem eventually_uniform_dist_profile {ι X : Type*} [PseudoMetricSpace X]
    (f : ι → X) (l : Filter ι) {Q : Set X} (hQ : IsCompact Q) (ρ : ℝ)
    (hlim : ∀ p ∈ Q, Tendsto (fun i => dist (f i) p) l (𝓝 ρ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ p ∈ Q, |dist (f i) p - ρ| < ε := by
  obtain ⟨E, hEQ, hE, hcover⟩ := hQ.finite_cover_balls (show 0 < ε / 2 by linarith)
  have hevent : ∀ᶠ i in l, ∀ q ∈ E, |dist (f i) q - ρ| < ε / 2 := by
    apply hE.eventually_all.mpr
    intro q hq
    simpa only [Real.dist_eq] using
      Metric.tendsto_nhds.mp (hlim q (hEQ hq)) (ε / 2) (by linarith)
  filter_upwards [hevent] with i hi
  intro p hp
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (hcover hp)
  have hpq' : dist p q < ε / 2 := hpq
  have hdist : |dist (f i) p - dist (f i) q| ≤ dist p q := by
    simpa only [dist_comm] using abs_dist_sub_le p q (f i)
  calc
    |dist (f i) p - ρ| ≤ |dist (f i) p - dist (f i) q| + |dist (f i) q - ρ| :=
      abs_sub_le _ _ _
    _ ≤ dist p q + |dist (f i) q - ρ| := add_le_add hdist le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add hpq' (hi q hq)
    _ = ε := by ring

variable {ι X : Type*} [NormedAddCommGroup X]

/-- Norm notation for the compact distance-profile estimate. -/
theorem eventually_uniform_norm_profile (f : ι → X) (l : Filter ι)
    {Q : Set X} (hQ : IsCompact Q) (ρ : ℝ)
    (hlim : ∀ p ∈ Q, Tendsto (fun i => ‖f i - p‖) l (𝓝 ρ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ p ∈ Q, |‖f i - p‖ - ρ| < ε := by
  simpa only [dist_eq_norm] using
    eventually_uniform_dist_profile f l hQ ρ (by simpa only [dist_eq_norm] using hlim) hε

/-- One filter event gives both lower separation and upper distance bounds. -/
theorem eventually_norm_profile_bounds (f : ι → X) (l : Filter ι)
    {Q : Set X} (hQ : IsCompact Q) (ρ : ℝ)
    (hlim : ∀ p ∈ Q, Tendsto (fun i => ‖f i - p‖) l (𝓝 ρ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ p ∈ Q, ρ - ε < ‖f i - p‖ ∧ ‖f i - p‖ < ρ + ε := by
  filter_upwards [eventually_uniform_norm_profile f l hQ ρ hlim hε] with i hi
  intro p hp
  have h := abs_lt.mp (hi p hp)
  constructor <;> linarith

/-- Compactness turns the pointwise strict lower bounds into strict separation
from the whole test set, as in eq:candidate. -/
theorem eventually_infDist_gt (f : ι → X) (l : Filter ι)
    {Q : Set X} (hQ : IsCompact Q) (hne : Q.Nonempty) (ρ : ℝ)
    (hlim : ∀ p ∈ Q, Tendsto (fun i => ‖f i - p‖) l (𝓝 ρ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ρ - ε < Metric.infDist (f i) Q := by
  filter_upwards [eventually_norm_profile_bounds f l hQ ρ hlim hε] with i hi
  obtain ⟨p, hp, heq⟩ := hQ.exists_infDist_eq_dist hne (f i)
  rw [heq, dist_eq_norm]
  exact (hi p hp).1

/-- Additional finitely many reference points can be imposed in the same event. -/
theorem eventually_norm_profile_bounds_with_finite (f : ι → X) (l : Filter ι)
    {Q : Set X} (hQ : IsCompact Q) (E : Finset X) (ρ : ℝ)
    (hQlim : ∀ p ∈ Q, Tendsto (fun i => ‖f i - p‖) l (𝓝 ρ))
    (hElim : ∀ p ∈ E, Tendsto (fun i => ‖f i - p‖) l (𝓝 ρ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l,
      (∀ p ∈ Q, ρ - ε < ‖f i - p‖ ∧ ‖f i - p‖ < ρ + ε) ∧
      (∀ p ∈ E, ρ - ε < ‖f i - p‖ ∧ ‖f i - p‖ < ρ + ε) := by
  have hlim : ∀ p ∈ Q ∪ (E : Set X), Tendsto (fun i => ‖f i - p‖) l (𝓝 ρ) := by
    intro p hp
    rcases hp with hp | hp
    · exact hQlim p hp
    · exact hElim p hp
  filter_upwards [eventually_norm_profile_bounds f l (hQ.union E.finite_toSet.isCompact)
    ρ hlim hε] with i hi
  exact ⟨fun p hp => hi p (Or.inl hp), fun p hp => hi p (Or.inr hp)⟩

end Publication9
