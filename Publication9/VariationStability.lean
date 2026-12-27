module

public import Publication9.VariationBounds
public import Publication9.BaireOscillation

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace Publication9
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- The L¹ distance of two increment densities bounds the variation of the difference. -/
theorem variation_sub_le_density_dist {γ β g h : ℝ → X}
    (hg : Integrable g volume) (hh : Integrable h volume)
    (hγ : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      γ b - γ a = ∫ s in Ioc a b, g s)
    (hβ : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      β b - β a = ∫ s in Ioc a b, h s) :
    eVariationOn (fun t => γ t - β t) (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal
      (dist ((hg.mono_measure (Measure.restrict_le_self (s := Ico (0 : ℝ) 1))).toL1 g)
        ((hh.mono_measure (Measure.restrict_le_self (s := Ico (0 : ℝ) 1))).toL1 h)) := by
  have hgOn : Integrable g (volume.restrict (Ico (0 : ℝ) 1)) := hg.mono_measure Measure.restrict_le_self
  have hhOn : Integrable h (volume.restrict (Ico (0 : ℝ) 1)) := hh.mono_measure Measure.restrict_le_self
  have heq : dist ((hg.mono_measure (Measure.restrict_le_self (s := Ico (0 : ℝ) 1))).toL1 g)
      ((hh.mono_measure (Measure.restrict_le_self (s := Ico (0 : ℝ) 1))).toL1 h) =
      ∫ t in Ioc (0 : ℝ) 1, ‖g t - h t‖ := by
    rw [dist_eq_norm, ← Integrable.toL1_sub, Integrable.norm_toL1_eq_lintegral_norm]
    rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => norm_nonneg _))
      ((hgOn.sub hhOn).norm.aestronglyMeasurable)]
    exact integral_Ico_eq_integral_Ioc
  rw [heq]
  exact variation_sub_le_integral_density hg hh hγ hβ

/-- Stability in variation, obtained from the RNP and Baire's theorem. -/
theorem variation_stability_of_rnp (hRNP : HasRNP X) (R : Set (ℝ → X))
    (hne : R.Nonempty) (M : ℝ≥0)
    (hlip : ∀ γ ∈ R, LipschitzOnWith M γ (Icc 0 1))
    (c : ℝ) (hc : 0 < c) :
    ∃ γ ∈ R, ∃ ε : ℝ, 0 < ε ∧
      ∀ β ∈ R, (∀ t ∈ Icc (0 : ℝ) 1, ‖β t - γ t‖ < ε) →
        eVariationOn (fun t => β t - γ t) (Icc (0 : ℝ) 1) < ENNReal.ofReal c := by
  let L := {γ : C(Icc (0 : ℝ) 1, X) // LipschitzWith M γ}
  have hclosed : IsClosed {γ : C(Icc (0 : ℝ) 1, X) | LipschitzWith M γ} :=
    (isClosed_setOfPred_lipschitzWith M).preimage continuous_coeFun
  have : CompleteSpace L := hclosed.completeSpace_coe
  let ext : L → ℝ → X := fun γ t => γ.val (projIcc 0 1 zero_le_one t)
  have hext (γ : L) : LipschitzOnWith M (ext γ) (Icc 0 1) := by
    intro a ha b hb
    simpa only [ext, projIcc_of_mem zero_le_one ha, projIcc_of_mem zero_le_one hb,
      Subtype.edist_eq] using γ.property (⟨a, ha⟩ : Icc (0 : ℝ) 1) (⟨b, hb⟩ : Icc (0 : ℝ) 1)
  choose g hg hrep using fun γ : L => exists_integral_curve_increments hRNP (ext γ) M (hext γ)
  let D : L → ℝ →₁[volume.restrict (Ico (0 : ℝ) 1)] X :=
    fun γ => ((hg γ).mono_measure Measure.restrict_le_self).toL1 (g γ)
  have hlim (γ : L) : Tendsto (fun n => unitDyadicSlope M n γ) atTop (𝓝 (D γ)) :=
    tendsto_dyadicSlopeL1 (hext γ) (hg γ) (hrep γ)
  let embed : R → L := fun γ =>
    ⟨⟨fun t => γ.val t, (hlip γ.val γ.property).continuousOn.domRestrict⟩,
      fun a b => (hlip γ.val γ.property) a.property b.property⟩
  have hS : (range embed).Nonempty := by
    obtain ⟨γ, hγ⟩ := hne
    exact ⟨embed ⟨γ, hγ⟩, mem_range_self _⟩
  obtain ⟨a, ha, ε, hε, hosc⟩ := exists_mem_small_oscillation D
    (unitDyadicSlope M) (unitDyadicSlope_continuous M) hlim (range embed) hS hc
  obtain ⟨γ, rfl⟩ := ha
  refine ⟨γ.val, γ.property, ε, hε, ?_⟩
  intro β hβ hnear
  let b := embed ⟨β, hβ⟩
  have hdist : dist b (embed γ) < ε := by
    change dist b.val (embed γ).val < ε
    apply ContinuousMap.dist_lt_iff_of_nonempty.mpr
    intro t
    change dist (β t.val) (γ.val t.val) < ε
    simpa only [dist_eq_norm] using hnear t.val t.property
  have hsmall := hosc b (mem_range_self _) hdist
  have hvar := variation_sub_le_density_dist (hg b) (hg (embed γ)) (hrep b) (hrep (embed γ))
  have heq : eVariationOn (fun t => ext b t - ext (embed γ) t) (Icc (0 : ℝ) 1) =
      eVariationOn (fun t => β t - γ.val t) (Icc (0 : ℝ) 1) := by
    apply eVariationOn.congr
    intro t ht
    simp only [ext, b, embed, projIcc_of_mem zero_le_one ht]
    rfl
  rw [heq] at hvar
  exact hvar.trans_lt (ENNReal.ofReal_lt_ofReal_iff hc |>.mpr hsmall)

end Publication9
