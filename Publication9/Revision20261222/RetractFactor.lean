module

public import Publication9.Revision20261222.FactorRetraction
public import Publication9.RetractionActions
public import Publication9.RightMeanBarycenter

/-! Uwagi 4.5–4.6 w Main-2026-12-22.tex, wiersze 456–469.
Podniesienie działania według Publikacji 4. W uwadze 4.6 korzystamy
z uśredniania z RightMeanBarycenter i składamy retrakcję z Uₘ. -/

@[expose] public section
noncomputable section
open Set
namespace Publication9.Revision20261222

variable {X Y S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Semigroup S]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {C D A : Set X} {R : X → X} {B : Set Y}
    {T : NonexpansiveAction S D}

theorem FactorsThroughPower.retractLift (h : FactorsThroughPower T A B)
    (hR : IsRetraction C D R) :
    FactorsThroughPower (T.retractLift hR) (C ∩ R ⁻¹' A) B := by
  obtain ⟨d, m, hm, W, L, hW, hmap, hL, haf, he⟩ := h
  refine ⟨d, m, hm, W ∘ R, L, ?_, fun _ hx => hmap hx.2, hL, haf, fun _ hx => he hx.2⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hr : dist (R x) (R y) ≤ dist x y := by
    simpa only [dist_eq_norm] using hR.2.2.2 x hx.1 y hy.1
  exact (hW.dist_le_mul (R x) hx.2 (R y) hy.2).trans (mul_le_mul_of_nonneg_left hr (by simp))

/-- Ta sama funkcja P działa na C i na retrakcie D. -/
structure RetractConclusion (T : NonexpansiveAction S D) (hR : IsRetraction C D R)
    (P : X → X) : Prop where
  ambient : IsRetraction C (CommonFixed T) P
  restricted : IsRetraction D (CommonFixed T) P
  preserves_lift : ∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant (T.retractLift hR) V →
    MapsTo P V V
  preserves : ∀ V ⊆ D, IsClosed V → Convex ℝ V → Invariant T V → MapsTo P V V

variable [Nonempty S]

theorem retractConclusion_of_lift (hR : IsRetraction C D R) {P : X → X}
    (hp : IsRetraction C (CommonFixed (T.retractLift hR)) P)
    (hv : ∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant (T.retractLift hR) V → MapsTo P V V) :
    RetractConclusion T hR P := by
  rw [T.commonFixed_retractLift hR] at hp
  refine ⟨hp, ⟨fun _ hx => hx.1, fun _ hx => hp.2.1 (hR.1 hx), hp.2.2.1,
    fun x hx y hy => hp.2.2.2 x (hR.1 hx) y (hR.1 hy)⟩, hv, ?_⟩
  intro V hV hcl hc hi
  apply hv V (hV.trans hR.1) hcl hc
  intro s x hx
  change T.map s (R x) ∈ V
  rw [hR.2.2.1 x (hV hx)]
  exact hi s hx

variable [CompleteSpace X] [CompleteSpace Y] {ι : Type} [Countable ι]

/-- Uwaga 4.5. Zbiór D nie musi być wypukły ani słabo zwarty. -/
theorem factor_retraction_on_retract (T : NonexpansiveAction S D) (hR : IsRetraction C D R)
    (hLR : LeftReversible S) (hn : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hb : WeaklyCompact B) (hcv : Convex ℝ B) (hs : HasNormalStructureStar B)
    (A : ι → Set X) (hcov : D = ⋃ i, A i) (ha : ∀ i, FactorsThroughPower T (A i) B) :
    (CommonFixed T).Nonempty ∧ ∃ P, RetractConclusion T hR P := by
  let E (i : ι) := C ∩ R ⁻¹' A i
  have hE : C = ⋃ i, E i := by
    refine Subset.antisymm ?_ (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov.subset (hR.2.1 hx))
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  obtain ⟨hf, P, hp, hv⟩ := factor_retraction (T.retractLift hR) hLR hn hw hc hb hcv hs E hE
    (fun i => (ha i).retractLift hR)
  rw [T.commonFixed_retractLift hR] at hf
  exact ⟨hf, P, retractConclusion_of_lift hR hp hv⟩

/-- Uwaga 4.6. Obie tożsamości obowiązują na całym C. -/
theorem rightAmenable_factor_retraction (T : NonexpansiveAction S D) (hR : IsRetraction C D R)
    (hLR : LeftReversible S) (hr : RightAmenable S)
    (hn : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hb : WeaklyCompact B) (hcv : Convex ℝ B) (hs : HasNormalStructureStar B)
    (A : ι → Set X) (hcov : D = ⋃ i, A i) (ha : ∀ i, FactorsThroughPower T (A i) B) :
    (CommonFixed T).Nonempty ∧ ∃ P, RetractConclusion T hR P ∧
      ∀ s, ∀ x ∈ C, T.map s (P x) = P x ∧ P (T.map s (R x)) = P x := by
  obtain ⟨hf, P, hp⟩ := factor_retraction_on_retract T hR hLR hn hw hc hb hcv hs A hcov ha
  obtain ⟨U, hu⟩ := exists_rightMeanAveraging hr C hn hw hc (T.retractLift hR)
  have hp' : IsRetraction C (CommonFixed (T.retractLift hR)) P := by
    rw [T.commonFixed_retractLift hR]
    exact hp.ambient
  obtain ⟨Q, hq, _, hright, hv⟩ :=
    ergodic_retraction_of_averaging (T.retractLift hR) hu hp' hp.preserves_lift
  have hQ := retractConclusion_of_lift (T := T) hR hq hv
  exact ⟨hf, Q, hQ, fun s x hx => ⟨(hQ.ambient.2.1 hx).2 s, hright s x hx⟩⟩

end Publication9.Revision20261222
