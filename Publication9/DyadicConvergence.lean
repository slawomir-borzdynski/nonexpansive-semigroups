module

public import Publication9.DyadicSlopes
public import Publication9.RNPCurve

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace Publication9
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Lebesgue differentiation along the closed dyadic cells. -/
theorem ae_tendsto_dyadicAverage {g : ℝ → X} (hg : Integrable g volume) :
    ∀ᵐ t ∂volume,
      Tendsto (fun n => ⨍ s in Icc (dyadicLeft n t) (dyadicRight n t), g s)
        atTop (𝓝 (g t)) := by
  have hwidth : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hradius : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n / 2) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using hwidth.div_const 2, Eventually.of_forall (fun n => by
      change 0 < (2 : ℝ)⁻¹ ^ n / 2
      positivity)⟩
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hg.locallyIntegrable 1] with t ht
  have hcell (n : ℕ) :
      Metric.closedBall (dyadicLeft n t + (2 : ℝ)⁻¹ ^ n / 2) ((2 : ℝ)⁻¹ ^ n / 2) =
        Icc (dyadicLeft n t) (dyadicRight n t) := by
    rw [Real.closedBall_eq_Icc, dyadicRight]
    congr 1 <;> ring
  have hmem : ∀ᶠ n : ℕ in atTop,
      t ∈ Metric.closedBall (dyadicLeft n t + (2 : ℝ)⁻¹ ^ n / 2)
        (1 * ((2 : ℝ)⁻¹ ^ n / 2)) := by
    filter_upwards [] with n
    rw [one_mul, hcell]
    exact ⟨(dyadic_cell_bounds n t).1, (dyadic_cell_bounds n t).2.le⟩
  simpa only [hcell] using ht (fun n => dyadicLeft n t + (2 : ℝ)⁻¹ ^ n / 2)
    (fun n => (2 : ℝ)⁻¹ ^ n / 2) hradius hmem

/-- The dyadic slopes converge in L¹ to a density representing the curve. -/
theorem dyadicSlope_tendsto_L1 {γ g : ℝ → X} {M : ℝ≥0}
    (hγ : LipschitzOnWith M γ (Icc 0 1)) (hg : Integrable g volume)
    (hrep : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      γ b - γ a = ∫ s in Ioc a b, g s) :
    Tendsto (fun n => ∫ t in Ico (0 : ℝ) 1, ‖dyadicSlope γ n t - g t‖)
      atTop (𝓝 0) := by
  have hae : ∀ᵐ t ∂volume.restrict (Ico (0 : ℝ) 1),
      Tendsto (fun n => dyadicSlope γ n t) atTop (𝓝 (g t)) := by
    filter_upwards [(ae_tendsto_dyadicAverage hg).filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ico] with t ht hunit
    simpa only [dyadicSlope_eq_average hrep _ hunit] using ht
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun t => ‖dyadicSlope γ n t - g t‖)
      (volume.restrict (Ico (0 : ℝ) 1)) := by
    exact ((dyadicSlope_stronglyMeasurable hγ n).aestronglyMeasurable.sub
      hg.aestronglyMeasurable).norm.restrict
  have hbound : Integrable (fun t => (M : ℝ) + ‖g t‖)
      (volume.restrict (Ico (0 : ℝ) 1)) :=
    (integrable_const _).add hg.norm.integrableOn
  have hlim := tendsto_integral_of_dominated_convergence (fun t => (M : ℝ) + ‖g t‖)
    hmeas hbound (fun n => Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add_left (dyadicSlope_norm_le hγ n t) _)))
    (hae.mono (fun t ht => by simpa using (ht.sub tendsto_const_nhds).norm))
  simpa using hlim

/-- The dyadic slopes as elements of Bochner L¹ on the unit interval. -/
def dyadicSlopeL1 {γ : ℝ → X} {M : ℝ≥0}
    (hγ : LipschitzOnWith M γ (Icc 0 1)) (n : ℕ) :
    ℝ →₁[volume.restrict (Ico (0 : ℝ) 1)] X :=
  (dyadicSlope_integrable hγ n).toL1 _

/-- Norm-topology formulation of dyadic slope convergence. -/
theorem tendsto_dyadicSlopeL1 {γ g : ℝ → X} {M : ℝ≥0}
    (hγ : LipschitzOnWith M γ (Icc 0 1)) (hg : Integrable g volume)
    (hrep : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      γ b - γ a = ∫ s in Ioc a b, g s) :
    Tendsto (dyadicSlopeL1 hγ) atTop
      (𝓝 ((hg.mono_measure (Measure.restrict_le_self (s := Ico (0 : ℝ) 1))).toL1 g)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hgOn : Integrable g (volume.restrict (Ico (0 : ℝ) 1)) :=
    hg.mono_measure Measure.restrict_le_self
  have heq (n : ℕ) : dist (dyadicSlopeL1 hγ n) (hgOn.toL1 g) =
      ∫ t in Ico (0 : ℝ) 1, ‖dyadicSlope γ n t - g t‖ := by
    have hm := ((dyadicSlope_integrable hγ n).sub hgOn).norm.aestronglyMeasurable
    rw [dist_eq_norm, dyadicSlopeL1, ← Integrable.toL1_sub,
      Integrable.norm_toL1_eq_lintegral_norm]
    simpa only [Pi.sub_apply] using
      (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => norm_nonneg _)) hm).symm
  simpa only [heq] using dyadicSlope_tendsto_L1 hγ hg hrep

/-- The RNP supplies the L¹ limit of dyadic slopes on the unit interval. -/
theorem exists_dyadicSlope_limit (hRNP : HasRNP X) (γ : ℝ → X) (M : ℝ≥0)
    (hγ : LipschitzOnWith M γ (Icc 0 1)) :
    ∃ g : ℝ → X, Integrable g volume ∧
      (∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
        γ b - γ a = ∫ s in Ioc a b, g s) ∧
      Tendsto (fun n => ∫ t in Ico (0 : ℝ) 1, ‖dyadicSlope γ n t - g t‖)
        atTop (𝓝 0) := by
  obtain ⟨g, hg, hrep⟩ := exists_integral_curve_increments hRNP γ M hγ
  exact ⟨g, hg, hrep, dyadicSlope_tendsto_L1 hγ hg hrep⟩

end Publication9
