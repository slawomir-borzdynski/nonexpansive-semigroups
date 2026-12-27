module

public import Publication9.DominatedMeasureDensity

/-! The converse vector-measure RNP bridge and the complete variation-stability
characterization of the frozen manuscript, Proposition `rnp-characterization`. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Publication9
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Dentability implies the original vector-measure definition of RNP. -/
theorem rnp_of_boundedSetDentability (h : HasBoundedSetDentability X) : HasRNP X := by
  intro Ω m μ hμ ν hvar hnull
  let : IsFiniteMeasure μ := hμ
  let : IsFiniteMeasure ν.variation := ⟨hvar⟩
  have hdom : ∀ A, MeasurableSet A → ‖ν A‖ ≤ (1 : ℝ) * ν.variation.real A := by
    intro A _
    simpa using (VectorMeasure.norm_measure_le_variation (μ := ν) (E := A))
  obtain ⟨g, hg, hval⟩ :=
    exists_density_of_dentability_dominated h ν.variation ν 1 hdom
  have hac : ν.variation ≪ μ := by
    apply Measure.AbsolutelyContinuous.mk
    intro A hA hz
    apply (VectorMeasure.variation_apply_eq_zero (μ := ν) hA).mpr
    intro B hBA hB
    exact hnull B hB (measure_mono_null hBA hz)
  have hv : ν.variation.withDensityᵥ g = ν := by
    ext A hA
    rw [withDensityᵥ_apply hg hA]
    exact (hval A hA).symm
  let f : Ω → X := fun ω => (ν.variation.rnDeriv μ ω).toReal • g ω
  have hf : Integrable f μ := (integrable_rnDeriv_smul_iff hac).mpr hg
  have hfν : μ.withDensityᵥ f = ν := (withDensityᵥ_rnDeriv_smul hac hg).trans hv
  refine ⟨f, hf, ?_⟩
  intro A hA
  have heq := congrArg (fun v : VectorMeasure Ω X => v A) hfν
  rw [withDensityᵥ_apply hf hA] at heq
  exact heq.symm

theorem rnp_iff_boundedSetDentability : HasRNP X ↔ HasBoundedSetDentability X :=
  ⟨boundedSetDentability_of_rnp, rnp_of_boundedSetDentability⟩

theorem rnp_of_piecewiseAffineVariationStability (h : HasPiecewiseAffineVariationStability X) :
    HasRNP X :=
  rnp_of_boundedSetDentability (boundedSetDentability_of_variationStability h)

theorem rnp_iff_piecewiseAffineVariationStability :
    HasRNP X ↔ HasPiecewiseAffineVariationStability X :=
  ⟨fun h => (variation_stability_conditions_of_rnp h).2,
    rnp_of_piecewiseAffineVariationStability⟩

theorem rnp_iff_unitIntervalVariationStability :
    HasRNP X ↔ HasUnitIntervalVariationStability X := by
  refine ⟨fun h => (variation_stability_conditions_of_rnp h).1, ?_⟩
  intro h
  exact rnp_of_piecewiseAffineVariationStability (h.mono (fun _ _ => True.intro))

/-- The three conditions of the frozen Proposition `rnp-characterization`.
No additional geometric, measure-theoretic or continuity hypothesis is used. -/
theorem rnp_variation_stability_characterization :
    (HasRNP X ↔ HasUnitIntervalVariationStability X) ∧
    (HasUnitIntervalVariationStability X ↔ HasPiecewiseAffineVariationStability X) :=
  ⟨rnp_iff_unitIntervalVariationStability,
    rnp_iff_unitIntervalVariationStability.symm.trans rnp_iff_piecewiseAffineVariationStability⟩

end Publication9
