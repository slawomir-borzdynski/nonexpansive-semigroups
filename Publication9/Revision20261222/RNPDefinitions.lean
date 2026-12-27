module

public import Publication9.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

/-! Trzy definicje RNP przez miary wektorowe są równoważne: HasRNP z gęstością względem każdej
skończonej miary dominującej, gęstość względem wariacji (Main-2026-12-27.tex, wiersz 121)
oraz warunek (c) Goela dla miar z ‖ν(A)‖ ≤ μ(A) i miary probabilistycznej μ. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Publication9.Revision20261222

/-- Każda miara o ograniczonej wariacji ma gęstość Bochnera względem swojej wariacji. -/
def HasVariationDensity (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (ν : VectorMeasure Ω X), ν.variation univ < ∞ →
    ∃ g : Ω → X, Integrable g ν.variation ∧
      ∀ A, MeasurableSet A → ν A = ∫ ω in A, g ω ∂ν.variation

/-- Warunek (c) Goela: miary wektorowe zdominowane przez miarę probabilistyczną. -/
def HasDominatedDensity (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ →
    ∀ ν : VectorMeasure Ω X, (∀ A, MeasurableSet A → ‖ν A‖ ≤ μ.real A) →
      ∃ g : Ω → X, Integrable g μ ∧ ∀ A, MeasurableSet A → ν A = ∫ ω in A, g ω ∂μ

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
theorem eq_zero_of_variation_eq_zero {Ω : Type} [MeasurableSpace Ω] (ν : VectorMeasure Ω X)
    {A : Set Ω} (h : ν.variation A = 0) : ν A = 0 := by
  have h1 := ν.eNorm_measure_le_variation A
  rwa [h, nonpos_iff_eq_zero, eNorm_eq_zero] at h1

/-- Definicja z wiersza 121 i definicja używana w Lean oznaczają tę samą własność. -/
theorem rnp_definitions_tfae :
    List.TFAE [HasRNP X, HasVariationDensity X, HasDominatedDensity X] := by
  tfae_have 1 → 3 := by
    intro h Ω m μ hμ ν hν
    have hle : ν.variation ≤ μ := VectorMeasure.variation_le_of_forall_eNorm_le fun A hA => by
      rw [← ofReal_norm, ← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hν A hA)
    refine h Ω m μ inferInstance ν ((hle univ).trans_lt (measure_lt_top μ univ)) fun A _ h0 => ?_
    exact eq_zero_of_variation_eq_zero ν (le_antisymm ((hle A).trans h0.le) zero_le)
  tfae_have 3 → 2 := by
    intro h Ω m ν hν
    by_cases hc : ν.variation univ = 0
    · have h0 : ν.variation = 0 := Measure.measure_univ_eq_zero.mp hc
      refine ⟨0, integrable_zero _ _ _, fun A _ => ?_⟩
      rw [eq_zero_of_variation_eq_zero ν (by rw [h0]; rfl)]
      simp
    · let c := ν.variation univ
      have hc0 : 0 < c.toReal := ENNReal.toReal_pos hc hν.ne
      have hP : IsProbabilityMeasure (c⁻¹ • ν.variation) := by
        refine ⟨?_⟩
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.inv_mul_cancel hc hν.ne
      obtain ⟨g, hg, hν'⟩ := h Ω m (c⁻¹ • ν.variation) hP (c.toReal⁻¹ • ν) fun A _ => by
        rw [measureReal_ennreal_smul_apply, ENNReal.toReal_inv, smul_apply, norm_smul,
          Real.norm_of_nonneg (inv_pos.mpr hc0).le]
        refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hc0).le
        have hfin : ν.variation A ≠ ∞ := ((measure_mono (subset_univ A)).trans_lt hν).ne
        exact VectorMeasure.norm_measure_le_variation hfin
      refine ⟨g, (integrable_smul_measure (ENNReal.inv_ne_zero.mpr hν.ne)
        (ENNReal.inv_ne_top.mpr hc)).mp hg, fun A hA => ?_⟩
      have h1 := hν' A hA
      rw [Measure.restrict_smul, integral_smul_measure, smul_apply,
        ENNReal.toReal_inv] at h1
      exact smul_right_injective X (inv_pos.mpr hc0).ne' h1
  tfae_have 2 → 1 := by
    intro h Ω m μ hμ ν hν hac
    obtain ⟨g, hg, hd⟩ := h Ω m ν hν
    have : IsFiniteMeasure ν.variation := ⟨hν⟩
    have hvar : ν.variation ≪ μ := by
      refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
      refine le_antisymm ?_ zero_le
      refine (VectorMeasure.variation_apply_le_of_forall_eNorm_le (m := 0) hA
        fun E hE hEA => ?_).trans (by simp)
      rw [hac E hE (measure_mono_null hEA h0)]
      simp
    refine ⟨fun ω => (ν.variation.rnDeriv μ ω).toReal • g ω,
      (integrable_rnDeriv_smul_iff hvar).mpr hg, fun A hA => ?_⟩
    rw [hd A hA, setIntegral_rnDeriv_smul hvar hA]
  tfae_finish

end Publication9.Revision20261222
