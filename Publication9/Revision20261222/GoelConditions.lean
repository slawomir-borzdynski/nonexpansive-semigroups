module

public import Publication9.Revision20261222.ReflexiveRNP
public import Publication9.Revision20261222.RNPDefinitions
public import Publication9.Revision20261222.ExampleCurve
public import Publication9.Revision20261222.MinimalLoops
public import Publication9.Revision20261222.RetractFactor
public import Publication9.Revision20261222.CZeroStar

/-! Porównanie z warunkami (a)–(d) Goela, wersja autorska v3 z 24 XII 2026
(Main-2026-12-27.tex, akapity po propozycji 5.2). Z oznacza domkniętą rzeczywistą otoczkę
liniową C. Warunki (b), (c) i (d) są równoważne RNP przestrzeni V(C), a (a) daje (c). -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal unitInterval ZeroAtInfty
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X}

/-- Domknięta rzeczywista otoczka liniowa zbioru C, u Goela Z. -/
abbrev closedRealSpan (C : Set X) : Submodule ℝ X := (Submodule.span ℝ C).topologicalClosure

/-- Różniczkowalność prawie wszędzie daje warunek (d) Goela. -/
theorem lipschitzCurveCondition_of_ae
    (h : ∀ (M : ℝ≥0) (γ : C(I, X)), LipschitzWith M γ → (∀ t, γ t ∈ C) →
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        DifferentiableWithinAt ℝ (extendUnitCurve γ) (Icc 0 1) t) :
    LipschitzCurveCondition C := by
  intro M η hη hm
  have h1 := h M (unitCurve η hη.continuousOn) (lipschitzWith_unitCurve hη) fun t => hm t.2
  have heq := extendUnitCurve_unitCurve hη.continuousOn
  have h2 : ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → DifferentiableWithinAt ℝ η (Icc 0 1) t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h1] with t ht hI
    exact (ht hI).congr (fun s hs => (heq hs).symm) (heq hI).symm
  have h3 : volume (Icc (0 : ℝ) 1) ≤
      volume {t ∈ Icc (0 : ℝ) 1 | DifferentiableWithinAt ℝ η (Icc 0 1) t} := by
    refine measure_mono_ae ?_
    filter_upwards [h2] with t ht hI using ⟨hI, ht hI⟩
  exact lt_of_lt_of_le (by simp) h3

/-- Warunki (b), (c) i (d) Goela są równoważne RNP przestrzeni V(C). -/
theorem goel_conditions_tfae [CompleteSpace X] (hn : C.Nonempty) (hcl : IsClosed C)
    (hc : Convex ℝ C) : List.TFAE [
      HasRNP (differenceSpan C),
      ∀ B : Set (closedRealSpan C), B.Nonempty → Bornology.IsBounded B → Dentable B,
      HasRNP (closedRealSpan C),
      LipschitzCurveCondition C] := by
  have : CompleteSpace (closedRealSpan C) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hP := curves_in_convex_set_tfae hn hcl hc
  tfae_have 1 ↔ 3 := (hasRNP_closedSpan_iff_differenceSpan hn).symm
  tfae_have 2 ↔ 3 := rnp_iff_small_slices.symm
  tfae_have 1 → 4 := fun h => lipschitzCurveCondition_of_ae ((hP.out 1 2).mp h)
  tfae_have 4 → 1 := by
    refine fun h => (hP.out 3 1).mp fun γ hγ hC _ => ?_
    have h1 := h 1 (extendUnitCurve γ) (lipschitzWith_extendUnitCurve hγ).lipschitzOnWith
      fun t ht => by
        rw [extendUnitCurve_apply _ ht]
        exact hC _
    obtain ⟨t, ht, hd⟩ := nonempty_of_measure_ne_zero h1.ne'
    exact ⟨t, ht, hd⟩
  tfae_finish

/-- Warunek (a) Goela daje warunek (c). W tekście cytowanie [Pisier, Corollary 2.11]. -/
theorem hasRNP_closedRealSpan_of_reflexive [CompleteSpace X]
    (h : BanachReflexive (closedRealSpan C)) : HasRNP (closedRealSpan C) := by
  have : CompleteSpace (closedRealSpan C) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact hasRNP_of_reflexive h

/-- Którykolwiek z warunków (a)–(d) Goela dla zbioru C. -/
def GoelCondition (C : Set X) : Prop :=
  BanachReflexive (closedRealSpan C) ∨
  (∀ B : Set (closedRealSpan C), B.Nonempty → Bornology.IsBounded B → Dentable B) ∨
  HasRNP (closedRealSpan C) ∨ LipschitzCurveCondition C

theorem goelCondition_iff [CompleteSpace X] (hn : C.Nonempty) (hcl : IsClosed C)
    (hc : Convex ℝ C) : GoelCondition C ↔ HasRNP (differenceSpan C) := by
  have hT := goel_conditions_tfae hn hcl hc
  refine ⟨?_, fun h => Or.inr (Or.inr (Or.inl ((hT.out 1 3).mp h)))⟩
  rintro (h | h | h | h)
  · exact (hT.out 3 1).mp (hasRNP_closedRealSpan_of_reflexive h)
  · exact (hT.out 2 1).mp h
  · exact (hT.out 3 1).mp h
  · exact (hT.out 4 1).mp h

theorem GoelCondition.normalStructureStar [CompleteSpace X] (h : GoelCondition C)
    (hn : C.Nonempty) (hcl : IsClosed C) (hc : Convex ℝ C) : HasNormalStructureStar C := by
  have : CompleteSpace (differenceSpan C) := (isClosed_differenceSpan C).completeSpace_coe
  exact fun D hD _ _ _ _ =>
    (hasStar_of_rnp ((goelCondition_iff hn hcl hc).mp h)).of_submodule_le (differenceSpan_mono hD)

/-- Proposition B.1 Goela, także dla nieograniczonego C, z pętlami w dowolnym punkcie. -/
theorem goel_proposition_B1 [CompleteSpace X] (hcl : IsClosed C) (hc : Convex ℝ C) :
    (HasRNP X ∨ HasRNP (closedRealSpan C) →
      ∀ (M : ℝ≥0) (γ : C(I, X)), LipschitzWith M γ → (∀ t, γ t ∈ C) →
        ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
          DifferentiableWithinAt ℝ (extendUnitCurve γ) (Icc 0 1) t) ∧
    (¬ HasRNP (closedRealSpan C) → ∀ p ∈ C, ∃ γ : C(I, X), UnitLoop C p γ ∧
      NowhereDifferentiable γ) := by
  have : CompleteSpace (closedRealSpan C) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  constructor
  · intro h M γ hM hγ
    have hn : C.Nonempty := ⟨γ 0, hγ 0⟩
    have h1 : HasRNP (closedRealSpan C) := h.elim (fun h => hasRNP_submodule h _) id
    exact ae_differentiable_of_rnp ((hasRNP_closedSpan_iff_differenceSpan hn).mp h1) hM hγ
  · intro h p hp
    exact (exists_loops_of_not_rnp hcl hc
      (fun h1 => h ((hasRNP_closedSpan_iff_differenceSpan ⟨p, hp⟩).mpr h1)) hp).1

variable {S : Type} [Semigroup S] [Nonempty S]

/-- Twierdzenie 1.1 Goela przy każdym z warunków (a)–(d), rzeczywista przestrzeń X. Część (3)
dotyczy działania na retrakcie D i zawiera części (1) i (2) dla D = C. -/
theorem goel_theorem_1_1 [CompleteSpace X] (h : GoelCondition C) (hn : C.Nonempty)
    (hw : WeaklyCompact C) (hc : Convex ℝ C) (hLR : LeftReversible S) :
    (∀ T : NonexpansiveAction S C, (CommonFixed T).Nonempty ∧ ∃ P : X → X,
      IsRetraction C (CommonFixed T) P ∧
        ∀ M ⊆ C, IsClosed M → Convex ℝ M → Invariant T M → MapsTo P M M) ∧
    ∀ (D : Set X) (R : X → X) (_ : IsRetraction C D R) (T : NonexpansiveAction S D),
      (CommonFixed T).Nonempty ∧ ∃ P : X → X, IsRetraction C (CommonFixed T) P ∧
        ∀ M ⊆ D, IsClosed M → Convex ℝ M → Invariant T M → MapsTo P M M := by
  have hs := h.normalStructureStar hn hw.isClosed hc
  obtain ⟨d⟩ := ‹Nonempty S›
  have : Nonempty S := ⟨d⟩
  refine ⟨fun T => retraction_of_image_subset T hLR hn hw hc hw hc hs d (T.mapsTo d),
    fun D R hR T => ?_⟩
  obtain ⟨hf, P, hP⟩ := factor_retraction_on_retract T hR hLR hn hw hc hw hc hs
    (fun _ : Unit => D) (iUnion_const D).symm
    fun _ => factorsThroughPower_one T d ((T.mapsTo d).mono_right hR.1)
  exact ⟨hf, P, hP.ambient, hP.preserves⟩

/-- Twierdzenie 1.4(2) Goela: prawostronna średnia niezmiennicza daje QT_s = T_sQ = Q. -/
theorem goel_theorem_1_4 [CompleteSpace X] (h : GoelCondition C) (hn : C.Nonempty)
    (hw : WeaklyCompact C) (hc : Convex ℝ C) (hLR : LeftReversible S) (hr : RightAmenable S)
    (T : NonexpansiveAction S C) : ∃ Q : X → X, IsRetraction C (CommonFixed T) Q ∧
      (∀ s, ∀ x ∈ C, T.map s (Q x) = Q x ∧ Q (T.map s x) = Q x) ∧
        ∀ M ⊆ C, IsClosed M → Convex ℝ M → Invariant T M → MapsTo Q M M := by
  have hs := h.normalStructureStar hn hw.isClosed hc
  obtain ⟨d⟩ := ‹Nonempty S›
  have : Nonempty S := ⟨d⟩
  have hR : IsRetraction C C id :=
    ⟨Subset.rfl, mapsTo_id C, fun _ _ => rfl, fun _ _ _ _ => le_rfl⟩
  obtain ⟨_, Q, hQ, hid⟩ := rightAmenable_factor_retraction T hR hLR hr hn hw hc hw hc hs
    (fun _ : Unit => C) (iUnion_const C).symm
    fun _ => factorsThroughPower_one T d (T.mapsTo d)
  exact ⟨Q, hQ.ambient, hid, hQ.preserves⟩

/-- Pytanie 10.2 Goela dla c₀: odpowiedź twierdząca, także z retrakcją zachowującą zbiory
niezmiennicze. -/
theorem goel_question_10_2 {C : Set C₀(ℕ, ℝ)} (hn : C.Nonempty) (hw : WeaklyCompact C)
    (hc : Convex ℝ C) (hLR : LeftReversible S) (T : NonexpansiveAction S C) :
    (CommonFixed T).Nonempty ∧ ∃ P : C₀(ℕ, ℝ) → C₀(ℕ, ℝ), IsRetraction C (CommonFixed T) P ∧
      ∀ M ⊆ C, IsClosed M → Convex ℝ M → Invariant T M → MapsTo P M M := by
  obtain ⟨P, hP, hM⟩ := cZero_rf0InvLR hn hw hc S hLR T
  obtain ⟨x, hx⟩ := hn
  exact ⟨⟨P x, hP.2.1 hx⟩, P, hP, hM⟩

/-- Sympleks H nie spełnia żadnego z warunków (a)–(d), choć c₀ spełnia (*). -/
theorem goel_conditions_fail_exampleHZero :
    ¬ BanachReflexive (closedRealSpan exampleHZero) ∧
    ¬ (∀ B : Set (closedRealSpan exampleHZero), B.Nonempty → Bornology.IsBounded B →
      Dentable B) ∧
    ¬ HasRNP (closedRealSpan exampleHZero) ∧ ¬ LipschitzCurveCondition exampleHZero ∧
    HasStar C₀(ℕ, ℝ) := by
  have h4 := not_lipschitzCurveCondition_exampleHZero
  have hT := goel_conditions_tfae ⟨0, zero_mem_nullSimplex _⟩ weaklyCompact_exampleHZero.isClosed
    (convex_nullSimplex _)
  have h3 : ¬ HasRNP (closedRealSpan exampleHZero) := fun h => h4 ((hT.out 3 4).mp h)
  exact ⟨fun h => h3 (hasRNP_closedRealSpan_of_reflexive h), fun h => h4 ((hT.out 2 4).mp h), h3,
    h4, hasStar_cZero⟩

section Complex

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Słabe topologie przestrzeni zespolonej i jej urzeczywistnienia są równe. -/
def weakSpaceRealification : WeakSpace ℂ Y ≃ₜ WeakSpace ℝ Y where
  toFun x := toWeakSpace ℝ Y ((toWeakSpace ℂ Y).symm x)
  invFun x := toWeakSpace ℂ Y ((toWeakSpace ℝ Y).symm x)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine WeakBilin.continuous_of_continuous_eval _ fun f => ?_
    have h := Complex.continuous_re.comp (WeakBilin.eval_continuous (topDualPairing ℂ Y).flip
      (StrongDual.extendRCLike (𝕜 := ℂ) f))
    exact h.congr fun x => StrongDual.re_extendRCLike_apply (𝕜 := ℂ) f x
  continuous_invFun := by
    refine WeakBilin.continuous_of_continuous_eval _ fun g => ?_
    have h1 := WeakBilin.eval_continuous (topDualPairing ℝ Y).flip
      (Complex.reCLM.comp (g.restrictScalars ℝ))
    have h2 := WeakBilin.eval_continuous (topDualPairing ℝ Y).flip
      (Complex.imCLM.comp (g.restrictScalars ℝ))
    refine ((Complex.continuous_ofReal.comp h1).add
      ((Complex.continuous_ofReal.comp h2).mul_const Complex.I)).congr fun x => ?_
    exact Complex.re_add_im _

/-- Słaba zwartość nad ℂ i nad ℝ oznacza to samo. -/
theorem weaklyCompact_iff_complex {C : Set Y} :
    IsCompact (toWeakSpace ℂ Y '' C) ↔ WeaklyCompact C := by
  rw [WeaklyCompact, ← weakSpaceRealification.isCompact_image, image_image]
  rfl

/-- Twierdzenie 1.1 Goela dla zespolonej przestrzeni Banacha. -/
theorem goel_theorem_1_1_complex [CompleteSpace Y] {C : Set Y} (h : GoelCondition C)
    (hn : C.Nonempty) (hw : IsCompact (toWeakSpace ℂ Y '' C)) (hc : Convex ℝ C)
    (hLR : LeftReversible S) :
    (∀ T : NonexpansiveAction S C, (CommonFixed T).Nonempty ∧ ∃ P : Y → Y,
      IsRetraction C (CommonFixed T) P ∧
        ∀ M ⊆ C, IsClosed M → Convex ℝ M → Invariant T M → MapsTo P M M) ∧
    ∀ (D : Set Y) (R : Y → Y) (_ : IsRetraction C D R) (T : NonexpansiveAction S D),
      (CommonFixed T).Nonempty ∧ ∃ P : Y → Y, IsRetraction C (CommonFixed T) P ∧
        ∀ M ⊆ D, IsClosed M → Convex ℝ M → Invariant T M → MapsTo P M M :=
  goel_theorem_1_1 h hn (weaklyCompact_iff_complex.mp hw) hc hLR

end Complex

end Publication9.Revision20261222
