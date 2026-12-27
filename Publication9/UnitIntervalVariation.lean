module

public import Publication9.VariationStability

/-! Bridges for the real variation and the domain [0,1] used in
Main-2026-12-12.tex, `lem:variation-stability`. No change to ambient curves
in the existing construction is needed. -/
@[expose] public section
noncomputable section
open Set
open scoped NNReal
namespace Publication9
variable {X : Type} [NormedAddCommGroup X]

/-- Real total variation on the actual unit-interval domain. -/
def unitIntervalVariation (γ : Icc (0 : ℝ) 1 → X) : ℝ :=
  (eVariationOn γ univ).toReal

/-- Extend a curve constantly beyond its endpoints. -/
def extendUnitCurve (γ : Icc (0 : ℝ) 1 → X) (t : ℝ) : X :=
  γ (projIcc 0 1 zero_le_one t)

theorem eVariationOn_restrict_unit (γ : ℝ → X) :
    eVariationOn (fun t : Icc (0 : ℝ) 1 => γ t) univ =
      eVariationOn γ (Icc (0 : ℝ) 1) := by
  simpa only [Function.comp_def, image_univ, Subtype.range_coe] using
    eVariationOn.comp_eq_of_monotoneOn γ (t := univ)
      (fun t : Icc (0 : ℝ) 1 => (t : ℝ)) (fun _ _ _ _ hab => hab)

theorem lipschitz_restrict_unit_iff (γ : ℝ → X) (M : ℝ≥0) :
    LipschitzWith M (fun t : Icc (0 : ℝ) 1 => γ t) ↔
      LipschitzOnWith M γ (Icc (0 : ℝ) 1) := by
  constructor
  · intro h a ha b hb
    exact h (⟨a, ha⟩ : Icc (0 : ℝ) 1) (⟨b, hb⟩ : Icc (0 : ℝ) 1)
  · intro h a b
    exact h a.property b.property

theorem eVariationOn_extend_unit (γ : Icc (0 : ℝ) 1 → X) :
    eVariationOn (extendUnitCurve γ) (Icc (0 : ℝ) 1) = eVariationOn γ univ := by
  rw [← eVariationOn_restrict_unit]
  congr 1
  funext t
  simp only [extendUnitCurve, projIcc_of_mem zero_le_one t.property]

theorem boundedVariationOn_lipschitz_unit {γ : ℝ → X} {M : ℝ≥0}
    (hγ : LipschitzOnWith M γ (Icc 0 1)) : BoundedVariationOn γ (Icc 0 1) := by
  exact hγ.comp_boundedVariationOn (mapsTo_id _) (BoundedVariationOn.id_Icc 0 1)

/-- Converting to real variation preserves strict positive bounds when finite. -/
theorem realVariation_lt_iff {γ : Icc (0 : ℝ) 1 → X}
    (hγ : BoundedVariationOn γ univ) {c : ℝ} (hc : 0 < c) :
    unitIntervalVariation γ < c ↔ eVariationOn γ univ < ENNReal.ofReal c := by
  simpa only [unitIntervalVariation, ENNReal.toReal_ofReal hc.le] using
    ENNReal.toReal_lt_toReal hγ (ENNReal.ofReal_ne_top (r := c))

/-- `lem:variation-stability` with real variation and curves defined on [0,1]. -/
theorem unitInterval_variation_stability_of_rnp [NormedSpace ℝ X] [CompleteSpace X]
    (hRNP : HasRNP X) (R : Set (Icc (0 : ℝ) 1 → X)) (hne : R.Nonempty)
    (M : ℝ≥0) (hlip : ∀ γ ∈ R, LipschitzWith M γ) (c : ℝ) (hc : 0 < c) :
    ∃ γ ∈ R, ∃ ε : ℝ, 0 < ε ∧
      ∀ β ∈ R, (∀ t, ‖β t - γ t‖ < ε) →
        unitIntervalVariation (fun t => β t - γ t) < c := by
  have hExt (γ : Icc (0 : ℝ) 1 → X) (hγ : γ ∈ R) :
      LipschitzOnWith M (extendUnitCurve γ) (Icc 0 1) := by
    apply (lipschitz_restrict_unit_iff _ _).mp
    intro a b
    simpa only [extendUnitCurve, projIcc_of_mem zero_le_one a.property,
      projIcc_of_mem zero_le_one b.property] using hlip γ hγ a b
  obtain ⟨_, ⟨γ, hγ, rfl⟩, ε, hε, hstable⟩ :=
    variation_stability_of_rnp hRNP (extendUnitCurve '' R)
      (hne.image _) M (by rintro _ ⟨β, hβ, rfl⟩; exact hExt β hβ) c hc
  refine ⟨γ, hγ, ε, hε, ?_⟩
  intro β hβ hnear
  have hsmall := hstable (extendUnitCurve β) ⟨β, hβ, rfl⟩
    (fun t _ => hnear (projIcc 0 1 zero_le_one t))
  change eVariationOn (extendUnitCurve (fun t => β t - γ t)) (Icc 0 1) < _ at hsmall
  rw [eVariationOn_extend_unit] at hsmall
  exact (realVariation_lt_iff (ne_top_of_lt (hsmall.trans ENNReal.ofReal_lt_top)) hc).mpr hsmall

end Publication9
