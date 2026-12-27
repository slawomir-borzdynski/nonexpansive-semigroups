module

public import Publication9.Basic

/-! Integral representation of Lipschitz curves on the unit interval from the
vector-measure definition of the Radon–Nikodým property. -/

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace Publication9

variable {X : Type} [NormedAddCommGroup X] [CompleteSpace X]

/-- The clamped curve has the original increments on the unit interval.
Its increment content extends to a vector measure whose variation is dominated
by the Lipschitz constant times Lebesgue measure restricted to `(0,1]`. -/
theorem exists_curve_vectorMeasure (γ : ℝ → X) (M : ℝ≥0)
    (hγ : LipschitzOnWith M γ (Icc 0 1)) :
    ∃ ν : VectorMeasure ℝ X,
      (∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
        ν (Ioc a b) = γ b - γ a) ∧
      ν.variation ≤ (M : ℝ≥0∞) • volume.restrict (Ioc (0 : ℝ) 1) := by
  let p (t : ℝ) := max 0 (min t 1)
  have hp (t : ℝ) : p t ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hp_mono : Monotone p := fun _ _ hab => max_le_max_left _ (min_le_min_right _ hab)
  have hp_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : p t = t := by
    simp [p, min_eq_left ht.2, max_eq_right ht.1]
  let μ : Measure ℝ := (M : ℝ≥0∞) • volume.restrict (Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := (volume.restrict (Ioc (0 : ℝ) 1)).smul_finite ENNReal.coe_ne_top
  let m := AddContent.onIoc (γ ∘ p)
  have hm : ∀ s ∈ {s | ∃ a b : ℝ, a ≤ b ∧ s = Ioc a b}, ‖m s‖ₑ ≤ μ s := by
    rintro s ⟨a, b, hab, rfl⟩
    have hμ : μ (Ioc a b) = (M : ℝ≥0∞) * volume (Ioc a b ∩ Ioc (0 : ℝ) 1) := by
      simp only [μ, smul_apply, Measure.restrict_apply measurableSet_Ioc, smul_eq_mul]
    rw [AddContent.onIoc_apply hab, Function.comp_apply, Function.comp_apply, ← ofReal_norm, hμ,
      Ioc_inter_Ioc, Real.volume_Ioc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul M.coe_nonneg]
    by_cases hb : min b 1 ≤ 0
    · have hpb : p b = 0 := max_eq_left hb
      have hpa : p a = 0 := le_antisymm (hpb ▸ hp_mono hab) (hp a).1
      simp [hpb, hpa]
    by_cases ha : 1 ≤ a
    · have hpa : p a = 1 := by simp [p, min_eq_right ha]
      have hpb : p b = 1 := le_antisymm (hp b).2 (hpa ▸ hp_mono hab)
      simp [hpb, hpa]
    apply ENNReal.ofReal_le_ofReal
    have hdist := hγ.dist_le_mul (p b) (hp b) (p a) (hp a)
    rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hp_mono hab))] at hdist
    simpa only [p, max_eq_right (le_of_not_ge hb), min_eq_left (le_of_not_ge ha),
      max_comm a 0] using hdist
  have hBorel : (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.generateFrom {s | ∃ a b : ℝ, a ≤ b ∧ s = Ioc a b} := by
    rw [BorelSpace.measurable_eq (α := ℝ)]
    convert borel_eq_generateFrom_Ioc_le ℝ using 2
    simp only [eq_comm]
  obtain ⟨ν, hν, hbound⟩ :=
    VectorMeasure.exists_extension_of_isSetSemiring_of_le_measure_of_generateFrom
      IsSetSemiring.Ioc hm hBorel
  refine ⟨ν, ?_, VectorMeasure.variation_le_of_forall_eNorm_le (fun s _ => hbound s)⟩
  intro a b ha hb hab
  rw [hν _ ⟨a, b, hab, rfl⟩, AddContent.onIoc_apply hab]
  simp only [Function.comp_apply, hp_eq ha, hp_eq hb]

/-- A Lipschitz curve in an RNP space has a Bochner-integrable density for
every increment on `[0,1]`. The density is extended by zero off `(0,1]`. -/
theorem exists_integral_curve_increments [NormedSpace ℝ X] (hRNP : HasRNP X) (γ : ℝ → X)
    (M : ℝ≥0) (hγ : LipschitzOnWith M γ (Icc 0 1)) :
    ∃ g : ℝ → X, Integrable g volume ∧
      ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
        γ b - γ a = ∫ t in Ioc a b, g t := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  obtain ⟨ν, hν, hbound⟩ := exists_curve_vectorMeasure γ M hγ
  change ν.variation ≤ (M : ℝ≥0∞) • μ at hbound
  have : IsFiniteMeasure ((M : ℝ≥0∞) • μ) := μ.smul_finite ENNReal.coe_ne_top
  have hfinite : ν.variation univ < ∞ :=
    (hbound univ).trans_lt (measure_lt_top _ _)
  have hac (s : Set ℝ) (_ : MeasurableSet s) (hs : μ s = 0) : ν s = 0 := by
    apply eNorm_eq_zero.mp
    apply le_antisymm _ bot_le
    exact (ν.eNorm_measure_le_variation s).trans (by simpa [smul_apply, hs] using hbound s)
  obtain ⟨g, hg, hrep⟩ := hRNP ℝ inferInstance μ inferInstance ν hfinite hac
  refine ⟨(Ioc (0 : ℝ) 1).indicator g, (integrable_indicator_iff measurableSet_Ioc).mpr hg, ?_⟩
  intro a b ha hb hab
  have hsub : Ioc a b ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc ha.1 hb.2
  rw [← hν a b ha hb hab, hrep _ measurableSet_Ioc, show μ.restrict (Ioc a b) =
    volume.restrict (Ioc a b) from Measure.restrict_restrict_of_subset hsub]
  exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => (indicator_of_mem (hsub ht) g).symm)

end Publication9
