module

public import Publication9.DyadicConvergence

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal BigOperators

namespace Publication9
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem dyadicSlope_dist_le (γ β : ℝ → X) (n : ℕ) {ε : ℝ}
    (hε : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - β t‖ ≤ ε) (t : ℝ) :
    ‖dyadicSlope γ n t - dyadicSlope β n t‖ ≤ (2 : ℝ) ^ (n + 1) * ε := by
  let a := (projIcc 0 1 zero_le_one (dyadicLeft n t))
  let b := (projIcc 0 1 zero_le_one (dyadicRight n t))
  have hid : (γ b - γ a) - (β b - β a) = (γ b - β b) - (γ a - β a) := by abel
  change ‖(2 : ℝ) ^ n • (γ b - γ a) - (2 : ℝ) ^ n • (β b - β a)‖ ≤ _
  rw [← smul_sub, hid, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (2 : ℝ) ^ n * (‖γ b - β b‖ + ‖γ a - β a‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ (2 : ℝ) ^ n * (ε + ε) :=
      mul_le_mul_of_nonneg_left (add_le_add (hε b b.property) (hε a a.property)) (by positivity)
    _ = _ := by rw [pow_succ]; ring

theorem dyadicSlopeL1_dist_le {γ β : ℝ → X} {M N : ℝ≥0}
    (hγ : LipschitzOnWith M γ (Icc 0 1)) (hβ : LipschitzOnWith N β (Icc 0 1))
    (n : ℕ) {ε : ℝ} (hε : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - β t‖ ≤ ε) :
    dist (dyadicSlopeL1 hγ n) (dyadicSlopeL1 hβ n) ≤ (2 : ℝ) ^ (n + 1) * ε := by
  have hm := ((dyadicSlope_integrable hγ n).sub (dyadicSlope_integrable hβ n)).norm
  rw [dist_eq_norm, dyadicSlopeL1, dyadicSlopeL1, ← Integrable.toL1_sub,
    Integrable.norm_toL1_eq_lintegral_norm]
  rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => norm_nonneg _))
    hm.aestronglyMeasurable]
  have h := integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
    (integrable_const (μ := volume.restrict (Ico (0 : ℝ) 1)) ((2 : ℝ) ^ (n + 1) * ε))
    (Eventually.of_forall (dyadicSlope_dist_le γ β n hε))
  simpa only [Pi.sub_apply, integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ico,
    sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul] using h

/-- The nth dyadic approximation on the space of M-Lipschitz continuous curves. -/
def unitDyadicSlope (M : ℝ≥0) (n : ℕ)
    (γ : {γ : C(Icc (0 : ℝ) 1, X) // LipschitzWith M γ}) :
    ℝ →₁[volume.restrict (Ico (0 : ℝ) 1)] X :=
  dyadicSlopeL1 (M := M) (γ := fun t => γ.val (projIcc 0 1 zero_le_one t))
    (by
      intro a ha b hb
      simpa only [projIcc_of_mem zero_le_one ha, projIcc_of_mem zero_le_one hb, Subtype.edist_eq] using
        γ.property (⟨a, ha⟩ : Icc (0 : ℝ) 1) (⟨b, hb⟩ : Icc (0 : ℝ) 1)) n

theorem unitDyadicSlope_lipschitz (M : ℝ≥0) (n : ℕ) :
    LipschitzWith ((2 : ℝ≥0) ^ (n + 1)) (unitDyadicSlope (X := X) M n) := by
  apply LipschitzWith.of_dist_le_mul
  intro γ β
  unfold unitDyadicSlope
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖γ.val (projIcc 0 1 zero_le_one t) - β.val (projIcc 0 1 zero_le_one t)‖ ≤ dist γ β := by
    intro t ht
    simpa only [dist_eq_norm, Subtype.dist_eq] using
      ContinuousMap.dist_apply_le_dist (f := γ.val) (g := β.val) (projIcc 0 1 zero_le_one t)
  simpa only [NNReal.coe_pow, NNReal.coe_ofNat] using
    dyadicSlopeL1_dist_le _ _ n hbound

theorem unitDyadicSlope_continuous (M : ℝ≥0) (n : ℕ) :
    Continuous (unitDyadicSlope (X := X) M n) :=
  (unitDyadicSlope_lipschitz M n).continuous

/-- Total variation is bounded by the integral of the norm of an increment density. -/
theorem variation_le_integral_density {γ g : ℝ → X} (hg : Integrable g volume)
    (hrep : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      γ b - γ a = ∫ s in Ioc a b, g s) :
    eVariationOn γ (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, ‖g t‖) := by
  simp only [eVariationOn, iSup_le_iff]
  rintro ⟨n, u, hu, hus⟩
  have hsum : ∑ i ∈ Finset.range n, ‖γ (u (i+1)) - γ (u i)‖ ≤
      ∫ t in Ioc (0 : ℝ) 1, ‖g t‖ := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, ∫ t in u i..u (i+1), ‖g t‖ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [hrep _ _ (hus i) (hus (i+1)) (hu (Nat.le_succ i)),
          intervalIntegral.integral_of_le (hu (Nat.le_succ i))]
        exact norm_integral_le_integral_norm _
      _ = ∫ t in u 0..u n, ‖g t‖ :=
        intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hg.norm.intervalIntegrable)
      _ ≤ ∫ t in Ioc (0 : ℝ) 1, ‖g t‖ := by
        rw [intervalIntegral.integral_of_le (hu (Nat.zero_le n))]
        exact setIntegral_mono_set hg.norm.integrableOn
          (Eventually.of_forall (fun _ => norm_nonneg _))
          (Ioc_subset_Ioc (hus 0).1 (hus n).2).eventuallySubset
  simpa only [edist_dist, dist_eq_norm, ← ENNReal.ofReal_sum_of_nonneg
    (fun i _ => norm_nonneg _)] using ENNReal.ofReal_le_ofReal hsum

theorem variation_sub_le_integral_density {γ β g h : ℝ → X}
    (hg : Integrable g volume) (hh : Integrable h volume)
    (hγ : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      γ b - γ a = ∫ s in Ioc a b, g s)
    (hβ : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      β b - β a = ∫ s in Ioc a b, h s) :
    eVariationOn (fun t => γ t - β t) (Icc (0 : ℝ) 1) ≤
      ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, ‖g t - h t‖) := by
  apply variation_le_integral_density (hg.sub hh)
  intro a b ha hb hab
  change _ = ∫ s in Ioc a b, g s - h s
  rw [integral_sub hg.integrableOn hh.integrableOn, ← hγ a b ha hb hab, ← hβ a b ha hb hab]
  abel

end Publication9
