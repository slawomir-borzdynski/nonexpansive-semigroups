module

public import Publication9.UnitIntervalVariation
public import Publication9.Colourings

/-! The three conditions in `prop:rnp-characterization` of the frozen
Main-2026-12-12.tex. The reverse implication to the vector-measure definition
of RNP is not asserted here. -/
@[expose] public section
noncomputable section
open Set
open scoped NNReal
namespace Publication9
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A finite interval partition on each closed cell of which the curve is affine.
Using closed cells enforces agreement of the affine pieces at their endpoints. -/
def IsPiecewiseAffineUnitCurve (γ : Icc (0 : ℝ) 1 → X) : Prop :=
  ∃ P : ColourPartition, ∀ i : Fin P.size, ∃ a b : ℝ, ∃ v c : X,
    a < b ∧ P.cell i ∩ Ioc (0 : ℝ) 1 = Ioc a b ∧
    ∀ t : Icc (0 : ℝ) 1,
      (t : ℝ) ∈ Icc a b → γ t = (t : ℝ) • v + c

/-- The real-variation conclusion for every nonempty uniformly Lipschitz family
whose members satisfy `P`. Bounds and positive tolerances are universally quantified. -/
def HasVariationStabilityFor (P : (Icc (0 : ℝ) 1 → X) → Prop) : Prop :=
  ∀ R : Set (Icc (0 : ℝ) 1 → X), R.Nonempty → (∀ γ ∈ R, P γ) →
    ∀ M : ℝ≥0, (∀ γ ∈ R, LipschitzWith M γ) →
      ∀ c : ℝ, 0 < c → ∃ γ ∈ R, ∃ δ : ℝ, 0 < δ ∧
        ∀ β ∈ R, (∀ t, ‖β t - γ t‖ < δ) →
          unitIntervalVariation (fun t => β t - γ t) < c

abbrev HasUnitIntervalVariationStability (X : Type) [NormedAddCommGroup X]
    [NormedSpace ℝ X] : Prop :=
  HasVariationStabilityFor (X := X) (fun _ => True)

abbrev HasPiecewiseAffineVariationStability (X : Type) [NormedAddCommGroup X]
    [NormedSpace ℝ X] : Prop :=
  HasVariationStabilityFor (X := X) IsPiecewiseAffineUnitCurve

omit [NormedSpace ℝ X] in
theorem HasVariationStabilityFor.mono {P Q : (Icc (0 : ℝ) 1 → X) → Prop}
    (h : HasVariationStabilityFor P) (hQP : ∀ γ, Q γ → P γ) :
    HasVariationStabilityFor Q := by
  intro R hR hQ M hM c hc
  exact h R hR (fun γ hγ => hQP γ (hQ γ hγ)) M hM c hc

/-- Conditions (1)⇒(2)⇒(3), with the original vector-measure RNP hypothesis. -/
theorem variation_stability_conditions_of_rnp [CompleteSpace X] (h : HasRNP X) :
    HasUnitIntervalVariationStability X ∧ HasPiecewiseAffineVariationStability X := by
  have hall : HasUnitIntervalVariationStability X := by
    intro R hR _ M hM c hc
    exact unitInterval_variation_stability_of_rnp h R hR M hM c hc
  exact ⟨hall, hall.mono (fun _ _ => True.intro)⟩

omit [NormedSpace ℝ X] in
/-- A single uniformly oscillating family contradicts stability. This interface
does not assume or conclude the existence of a bush in a space without RNP. -/
theorem not_variationStabilityFor_of_oscillation
    {P : (Icc (0 : ℝ) 1 → X) → Prop} (R : Set (Icc (0 : ℝ) 1 → X))
    (hR : R.Nonempty) (hP : ∀ γ ∈ R, P γ) (M : ℝ≥0)
    (hM : ∀ γ ∈ R, LipschitzWith M γ) (c : ℝ) (hc : 0 < c)
    (hosc : ∀ γ ∈ R, ∀ δ : ℝ, 0 < δ → ∃ β ∈ R,
      (∀ t, ‖β t - γ t‖ < δ) ∧ c ≤ unitIntervalVariation (fun t => β t - γ t)) :
    ¬ HasVariationStabilityFor P := by
  intro h
  obtain ⟨γ, hγ, δ, hδ, hsmall⟩ := h R hR hP M hM c hc
  obtain ⟨β, hβ, hnear, hlarge⟩ := hosc γ hγ δ hδ
  exact (hsmall β hβ hnear).not_ge hlarge

end Publication9
