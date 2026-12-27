module

public import Publication9.RNPCurve
public import Publication9.Revision20261222.DentabilityVariation
public import Publication9.Revision20261222.SubspaceProperty
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Krok 1 dowodu propozycji 5.2 (Main-2026-12-27.tex, wiersze 726–738): gdy V(C) ma RNP,
krzywe lipschitzowskie w C są różniczkowalne prawie wszędzie, a ich rodziny o wspólnej stałej
Lipschitza są stabilne w wahaniu. Zbiór C nie musi być ograniczony ani domknięty. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal unitInterval
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X]

theorem eVariationOn_sub_le (f g : ℝ → X) (s : Set ℝ) :
    eVariationOn (fun t => f t - g t) s ≤ eVariationOn f s + eVariationOn g s := by
  refine iSup_le fun p => ?_
  calc _ ≤ ∑ i ∈ Finset.range p.1, (edist (f (p.2.1 (i + 1))) (f (p.2.1 i)) +
        edist (g (p.2.1 (i + 1))) (g (p.2.1 i))) := Finset.sum_le_sum fun i _ => by
        rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
        exact ENNReal.ofReal_le_ofReal (dist_sub_sub_le _ _ _ _)
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (eVariationOn.sum_le (f := f) p.2.2.1 p.2.2.2)
        (eVariationOn.sum_le (f := g) p.2.2.1 p.2.2.2)

theorem lipschitzWith_extendUnitCurve {γ : I → X} {M : ℝ≥0} (h : LipschitzWith M γ) :
    LipschitzWith M (extendUnitCurve γ) := by
  have h1 := h.comp (LipschitzWith.projIcc (zero_le_one (α := ℝ)))
  rwa [mul_one] at h1

variable [NormedSpace ℝ X] {C : Set X}

/-- Krzywa w C przesunięta o punkt c ∈ C, jako krzywa w V(C). -/
def shiftedCurve (c : C) (γ : C(I, X)) (hγ : ∀ t, γ t ∈ C) (t : ℝ) : differenceSpan C :=
  ⟨extendUnitCurve γ t - c, sub_mem_differenceSpan (hγ _) c.2⟩

theorem lipschitzWith_shiftedCurve (c : C) {γ : C(I, X)} (hγ : ∀ t, γ t ∈ C) {M : ℝ≥0}
    (h : LipschitzWith M γ) : LipschitzWith M (shiftedCurve c γ hγ) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  have h1 := (lipschitzWith_extendUnitCurve h).dist_le_mul s t
  rw [← dist_sub_right _ _ (c : X)] at h1
  exact h1

/-- (i) ⇒ (ii) w propozycji 5.2. -/
theorem ae_differentiable_of_rnp [CompleteSpace X] (h : HasRNP (differenceSpan C)) {γ : C(I, X)}
    {M : ℝ≥0} (hM : LipschitzWith M γ) (hγ : ∀ t, γ t ∈ C) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      DifferentiableWithinAt ℝ (extendUnitCurve γ) (Icc 0 1) t := by
  have : CompleteSpace (differenceSpan C) := (isClosed_differenceSpan C).completeSpace_coe
  let c : C := ⟨γ 0, hγ 0⟩
  let g := shiftedCurve c γ hγ
  obtain ⟨f, hf, hinc⟩ := exists_integral_curve_increments h g M
    (lipschitzWith_shiftedCurve c hγ hM).lipschitzOnWith
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hf.locallyIntegrable] with t ht hmem
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have he : EqOn (extendUnitCurve γ)
      (fun x => extendUnitCurve γ 0 + (differenceSpan C).subtypeL (∫ s in (0 : ℝ)..x, f s))
      (Icc 0 1) := by
    intro x hx
    have h1 := congrArg ((↑) : differenceSpan C → X) (hinc 0 x h0 hx hx.1)
    rw [← intervalIntegral.integral_of_le hx.1] at h1
    change extendUnitCurve γ x - γ 0 - (extendUnitCurve γ 0 - γ 0) = _ at h1
    rw [sub_sub_sub_cancel_right] at h1
    change _ = extendUnitCurve γ 0 + ((∫ s in (0 : ℝ)..x, f s : differenceSpan C) : X)
    rw [← h1, add_sub_cancel]
  refine DifferentiableWithinAt.congr ?_ he (he hmem)
  exact (((differenceSpan C).subtypeL.differentiableAt.comp t (ht 0).differentiableAt).const_add
    _).differentiableWithinAt

/-- (i) ⇒ (iv) w propozycji 5.2. -/
theorem stable_of_rnp [CompleteSpace X] (h : HasRNP (differenceSpan C)) {R : Set C(I, X)}
    (hne : R.Nonempty) {M : ℝ≥0} (hR : ∀ γ ∈ R, LipschitzWith M γ ∧ ∀ t, γ t ∈ C) :
    StableInVariation R := by
  intro ε hε
  have : CompleteSpace (differenceSpan C) := (isClosed_differenceSpan C).completeSpace_coe
  obtain ⟨γ₀, h₀⟩ := hne
  let c : C := ⟨γ₀ 0, (hR γ₀ h₀).2 0⟩
  obtain ⟨_, ⟨γ, hγ, rfl⟩, δ, hδ, hs⟩ := variation_stability_of_rnp h
    {g | ∃ γ, ∃ hγ : γ ∈ R, g = shiftedCurve c γ (hR γ hγ).2} ⟨_, γ₀, h₀, rfl⟩ M
    (by
      rintro _ ⟨γ, hγ, rfl⟩
      exact (lipschitzWith_shiftedCurve c _ (hR γ hγ).1).lipschitzOnWith) (ε / 2) (half_pos hε)
  have key (η : C(I, X)) (hη : η ∈ R ∩ Metric.ball γ δ) :
      eVariationOn (fun t => extendUnitCurve η t - extendUnitCurve γ t) (Icc 0 1) <
        ENNReal.ofReal (ε / 2) := by
    have h1 := hs _ ⟨η, hη.1, rfl⟩ fun t _ => ?_
    · refine lt_of_eq_of_lt ?_ h1
      refine iSup_congr fun p => Finset.sum_congr rfl fun i _ => ?_
      change edist _ _ = edist (α := X) (_ - (c : X) - (_ - (c : X))) (_ - (c : X) - (_ - (c : X)))
      rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
    · change ‖extendUnitCurve η t - (c : X) - (extendUnitCurve γ t - (c : X))‖ < δ
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
      exact (ContinuousMap.dist_apply_le_dist _).trans_lt hη.2
  refine ⟨Metric.ball γ δ, Metric.isOpen_ball, ⟨γ, hγ, Metric.mem_ball_self hδ⟩,
    fun η₁ h1 η₂ h2 => ?_⟩
  rw [curveVariation_eq]
  have he : extendUnitCurve (η₂ - η₁) = fun t =>
      (extendUnitCurve η₂ t - extendUnitCurve γ t) -
        (extendUnitCurve η₁ t - extendUnitCurve γ t) := by
    funext t
    rw [sub_sub_sub_cancel_right]
    rfl
  rw [he]
  calc _ ≤ _ := eVariationOn_sub_le _ _ _
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
      ENNReal.add_lt_add (key η₂ h2) (key η₁ h1)
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end Publication9.Revision20261222
