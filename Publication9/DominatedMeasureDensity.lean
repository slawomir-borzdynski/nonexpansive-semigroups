module

public import Publication9.DominatedMeasureApproximation

/-! Summable corrections turn dominated approximations into an exact density. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped BigOperators NNReal ENNReal
namespace Publication9
variable {Ω X : Type} [MeasurableSpace Ω]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem exists_density_of_geometric_corrections (μ : Measure Ω) [IsFiniteMeasure μ]
    (ν : VectorMeasure Ω X) (M : ℝ≥0) (u : ℕ → Ω → X)
    (hu : ∀ n, Integrable (u n) μ)
    (hbound : ∀ n ω, ‖u n ω‖ ≤ ((1 : ℝ) / 2) ^ n * M)
    (hres : ∀ n B, MeasurableSet B →
      ‖ν B - ∑ k ∈ Finset.range n, ∫ ω in B, u k ω ∂μ‖ ≤
        ((1 : ℝ) / 2) ^ n * M * μ.real B) :
    ∃ g : Ω → X, Integrable g μ ∧
      ∀ B, MeasurableSet B → ν B = ∫ ω in B, g ω ∂μ := by
  let g : Ω → X := fun ω => ∑' n, u n ω
  have hs : HasSum (fun n : ℕ => ((1 : ℝ) / 2) ^ n * M) (2 * M) :=
    hasSum_geometric_two.mul_right (M : ℝ)
  have husum (ω : Ω) : Summable (fun n => u n ω) :=
    hs.summable.of_norm_bounded (fun n => hbound n ω)
  have hgnorm (ω : Ω) : ‖g ω‖ ≤ 2 * M :=
    (husum ω).hasSum.norm_le_of_bounded hs (fun n => hbound n ω)
  have hgmeas : AEStronglyMeasurable g μ := by
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n ω => ∑ k ∈ Finset.range n, u k ω)
    · intro n
      have hm := Finset.aestronglyMeasurable_sum (Finset.range n)
        (fun k _ => (hu k).aestronglyMeasurable)
      convert hm using 1
      ext ω
      exact (Finset.sum_apply ω (Finset.range n) u).symm
    · exact ae_of_all μ (fun ω => (husum ω).hasSum.tendsto_sum_nat)
  have hg : Integrable g μ :=
    ⟨hgmeas, HasFiniteIntegral.of_bounded (ae_of_all μ hgnorm)⟩
  refine ⟨g, hg, ?_⟩
  intro B hB
  have hint : HasSum (fun n => ∫ ω in B, u n ω ∂μ) (∫ ω in B, g ω ∂μ) := by
    apply hasSum_integral_of_dominated_convergence
      (fun n (_ : Ω) => ((1 : ℝ) / 2) ^ n * M)
    · exact fun n => (hu n).aestronglyMeasurable.restrict
    · exact fun n => ae_of_all _ (fun ω => hbound n ω)
    · exact ae_of_all _ (fun _ => hs.summable)
    · simpa only [hs.tsum_eq] using (integrable_const (2 * (M : ℝ)) :
        Integrable (fun _ : Ω => 2 * (M : ℝ)) (μ.restrict B))
    · exact ae_of_all _ (fun ω => (husum ω).hasSum)
  have hpow : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have herr : Tendsto
      (fun n => ‖ν B - ∑ k ∈ Finset.range n, ∫ ω in B, u k ω ∂μ‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => hres n B hB)
    simpa using (hpow.mul_const (M : ℝ)).mul_const (μ.real B)
  have hlim : Tendsto (fun n => ∑ k ∈ Finset.range n, ∫ ω in B, u k ω ∂μ)
      atTop (𝓝 (ν B)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [norm_sub_rev] using herr
  exact tendsto_nhds_unique hlim hint.tendsto_sum_nat

/-- Dentability gives a density for every norm-dominated vector measure. -/
theorem exists_density_of_dentability_dominated (h : HasBoundedSetDentability X)
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : VectorMeasure Ω X) (M : ℝ≥0)
    (hM : ∀ A, MeasurableSet A → ‖ν A‖ ≤ (M : ℝ) * μ.real A) :
    ∃ g : Ω → X, Integrable g μ ∧
      ∀ B, MeasurableSet B → ν B = ∫ ω in B, g ω ∂μ := by
  classical
  let K : ℝ≥0 := M + 1
  have hK : 0 < (K : ℝ) := by dsimp [K]; positivity
  have hMK : (M : ℝ) ≤ K := by simp [K]
  have hνK : ∀ B, MeasurableSet B → ‖ν B‖ ≤ (K : ℝ) * μ.real B := by
    intro B hB
    exact (hM B hB).trans (mul_le_mul_of_nonneg_right hMK (measureReal_nonneg))
  let V := {σ : VectorMeasure Ω X //
    ∀ B, MeasurableSet B → ‖σ B‖ ≤ (K : ℝ) * μ.real B}
  have happ (v : V) := exists_dominated_density_approximation h μ v.val K v.property
    (ε := (K : ℝ) / 2) (by positivity)
  choose d hdint hdnorm hderr using happ
  let F : V → V := fun v => ⟨(2 : ℝ) • (v.val - μ.withDensityᵥ (d v)), by
    intro B hB
    rw [smul_apply, sub_apply, withDensityᵥ_apply (hdint v) hB, norm_smul]
    norm_num only [Real.norm_ofNat]
    have hb := hderr v B hB
    linarith⟩
  let r : ℕ → V := Nat.rec ⟨ν, hνK⟩ (fun _ v => F v)
  let u : ℕ → Ω → X := fun n ω => ((1 : ℝ) / 2) ^ n • d (r n) ω
  have hu : ∀ n, Integrable (u n) μ := fun n => (hdint (r n)).smul _
  have hubound : ∀ n ω, ‖u n ω‖ ≤ ((1 : ℝ) / 2) ^ n * K := by
    intro n ω
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hdnorm (r n) ω) (by positivity)
  have htel : ∀ n B, MeasurableSet B →
      ν B - ∑ k ∈ Finset.range n, ∫ ω in B, u k ω ∂μ =
        ((1 : ℝ) / 2) ^ n • (r n).val B := by
    intro n
    induction n with
    | zero => intro B _; simp [r]
    | succ n ih =>
      intro B hB
      have hr : (r (n + 1)).val B =
          (2 : ℝ) • ((r n).val B - ∫ ω in B, d (r n) ω ∂μ) := by
        change ((2 : ℝ) • ((r n).val - μ.withDensityᵥ (d (r n)))) B = _
        rw [smul_apply, sub_apply, withDensityᵥ_apply (hdint (r n)) hB]
      calc
        ν B - ∑ k ∈ Finset.range (n + 1), ∫ ω in B, u k ω ∂μ =
            (ν B - ∑ k ∈ Finset.range n, ∫ ω in B, u k ω ∂μ) -
              ∫ ω in B, u n ω ∂μ := by rw [Finset.sum_range_succ]; abel
        _ = ((1 : ℝ) / 2) ^ n • (r n).val B -
              ((1 : ℝ) / 2) ^ n • ∫ ω in B, d (r n) ω ∂μ := by
          rw [ih B hB]
          rw [show (fun ω => u n ω) = (fun ω => ((1 : ℝ) / 2) ^ n • d (r n) ω) from rfl,
            integral_smul]
        _ = ((1 : ℝ) / 2) ^ (n + 1) • (r (n + 1)).val B := by
          rw [hr, smul_smul, pow_succ]
          rw [show ((1 : ℝ) / 2) ^ n * (1 / 2) * 2 = (1 / 2) ^ n from by ring,
            smul_sub]
  apply exists_density_of_geometric_corrections μ ν K u hu hubound
  intro n B hB
  rw [htel n B hB, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left ((r n).property B hB) (by positivity)).trans_eq
    (mul_assoc _ _ _).symm

end Publication9
