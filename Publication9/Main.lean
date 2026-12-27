module

public import Publication9.Rebase
public import Publication9.ActionReduction
public import Publication9.OpenAICompatibility
public import Publication9.BruckRetraction
public import Publication9.RetractionActions
public import Publication9.RightMeanBarycenter

/-! Central theorem statements of Publication 9.
The hereditary fixed-point theorem, Bruck retraction argument and ergodic
supplement are proved. The final reconciliation with the edited manuscript is separate.
-/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Main-2026-12-11.tex `thm:main`, hereditary fixed-point part. -/
theorem hereditary_fixed_points [Semigroup S] [Nonempty S] (hAR : InAR S)
    (hRNP : HasRNP X) (C : Set X) (hne : C.Nonempty)
    (hw : WeaklyCompact C) (hc : Convex ℝ C) (T : NonexpansiveAction S C) :
    ∀ V ⊆ C, V.Nonempty → IsClosed V → Convex ℝ V → Invariant T V →
      ∃ x ∈ V, ∀ s, T.map s x = x := by
  apply hereditary_fixed_points_of_normalized_obstruction T hw
  intro K hKn hKw hKc hKd U hUm
  obtain ⟨L, hLn, _, hsurj, ρ, hρ⟩ := flat_profiles hAR K hKn hKw hKc U hUm
  obtain ⟨y, hy⟩ := hKn
  obtain ⟨hρle, hflat⟩ := hρ y hy
  have hρpos : 0 < ρ y := by
    rw [hKd] at hρle
    linarith
  exact switching_obstruction hRNP K ⟨y, hy⟩ hKw hKc hKd U hUm L hLn hsurj y hy
    (ρ y) hρpos hflat

omit [CompleteSpace X] in
/-- Main-2026-12-11.tex `thm:main`, Bruck retraction argument; its proof must include the required Bruck theorem
unless an exact proved library version is available. -/
theorem retraction_principle [Semigroup S] [Nonempty S] (C : Set X) (hne : C.Nonempty)
    (hw : WeaklyCompact C) (hc : Convex ℝ C) (T : NonexpansiveAction S C)
    (hhered : ∀ V ⊆ C, V.Nonempty → IsClosed V → Convex ℝ V → Invariant T V →
      ∃ x ∈ V, ∀ s, T.map s x = x) :
    ∃ R : X → X, IsRetraction C (CommonFixed T) R ∧
      ∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant T V → MapsTo R V V := by
  exact Bruck.retraction hne hw hc T hhered

/-- Main.tex `thm:main`, including preservation of a prescribed family. -/
theorem main_preserving [Semigroup S] [Nonempty S] (hAR : InAR S) (hRNP : HasRNP X)
    (C : Set X) (hne : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (D : Set X) (hD : D.Nonempty) (R₀ : X → X) (hR₀ : IsRetraction C D R₀)
    (T : NonexpansiveAction S D) (W : Set (Set X))
    (hW : ∀ V ∈ W, V ⊆ C ∧ IsClosed V ∧ Convex ℝ V ∧
      MapsTo R₀ V V ∧ ∀ s, MapsTo (T.map s) (V ∩ D) (V ∩ D)) :
    ∃ R : X → X, IsRetraction C (CommonFixed T) R ∧
      ∀ V ∈ W, MapsTo R V V := by
  let U := T.retractLift hR₀
  obtain ⟨R, hR, hpres⟩ := retraction_principle C hne hw hc U
    (hereditary_fixed_points hAR hRNP C hne hw hc U)
  have hfix : CommonFixed U = CommonFixed T := T.commonFixed_retractLift hR₀
  refine ⟨R, hfix ▸ hR, ?_⟩
  intro V hV
  obtain ⟨hVC, hv, hvc, hR₀V, hTV⟩ := hW V hV
  apply hpres V hVC hv hvc
  intro s x hx
  exact (hTV s ⟨hR₀V hx, hR₀.2.1 (hVC hx)⟩).1

/-- Main.tex `thm:main`, RF₀ conclusion. -/
theorem main_rf0 [Semigroup S] [Nonempty S] (hAR : InAR S) (hRNP : HasRNP X)
    (C : Set X) (hne : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C) :
    HasRF0For C S := by
  intro D hD R₀ hR₀ T
  obtain ⟨R, hR, _⟩ := main_preserving hAR hRNP C hne hw hc D hD R₀ hR₀ T ∅
    (by intro V hV; exact False.elim hV)
  exact ⟨R, hR⟩

/-- Main-2026-12-11.tex, FPP consequence of `thm:main`. -/
theorem single_map_fpp (hRNP : HasRNP X) (C : Set X) (hne : C.Nonempty)
    (hw : WeaklyCompact C) (hc : Convex ℝ C) : HasFPP C := by
  intro f hm hl
  let T := iterateAction f hm hl
  obtain ⟨x, hx, hfix⟩ := hereditary_fixed_points
    (commutative_inAR (Multiplicative ℕ)) hRNP C hne hw hc T C Subset.rfl hne
    hw.isClosed hc T.mapsTo
  exact ⟨x, hx, by simpa [T, iterateAction] using hfix (Multiplicative.ofAdd 1)⟩

theorem groups_rf0 (G : Type) [Group G] (hRNP : HasRNP X)
    (C : Set X) (hne : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C) :
    HasRF0For C G := by
  exact main_rf0 (group_inAR G) hRNP C hne hw hc

omit [CompleteSpace X] in
theorem weaklyCompact_of_reflexive (h : BanachReflexive X)
    (C : Set X) (hclosed : IsClosed C) (hbounded : Bornology.IsBounded C)
    (hconvex : Convex ℝ C) : WeaklyCompact C := by
  exact OAI.ReflexiveFixedPoints.weaklyCompact_of_closed_bounded_convex
    (openAI_reflexive_of_banachReflexive h) hclosed hbounded hconvex

/-- Main-2026-12-11.tex, ergodic paragraph after `cor:ar-extension`, including the domain on which R ∘ T_s = R holds. -/
theorem ergodic_retraction [Semigroup S] [Nonempty S]
    (hAR : InAR S) (hright : RightAmenable S)
    (hRNP : HasRNP X) (C : Set X) (hne : C.Nonempty)
    (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (D : Set X) (hD : D.Nonempty) (R₀ : X → X) (hR₀ : IsRetraction C D R₀)
    (T : NonexpansiveAction S D) (W : Set (Set X))
    (hW : ∀ V ∈ W, V ⊆ C ∧ IsClosed V ∧ Convex ℝ V ∧
      MapsTo R₀ V V ∧ ∀ s, MapsTo (T.map s) (V ∩ D) (V ∩ D)) :
    ∃ R : X → X, IsRetraction C (CommonFixed T) R ∧
      (∀ s, ∀ x ∈ C, T.map s (R x) = R x) ∧
      (∀ s, ∀ x ∈ D, R (T.map s x) = R x) ∧
      ∀ V ∈ W, MapsTo R V V := by
  let A := T.retractLift hR₀
  obtain ⟨U, hU⟩ := exists_rightMeanAveraging hright C hne hw hc A
  obtain ⟨P, hP, hpres⟩ := retraction_principle C hne hw hc A
    (hereditary_fixed_points hAR hRNP C hne hw hc A)
  obtain ⟨R, hR, hleft, hrightR, hRpres⟩ :=
    ergodic_retraction_of_averaging A hU hP hpres
  have hfix : CommonFixed A = CommonFixed T := T.commonFixed_retractLift hR₀
  refine ⟨R, hfix ▸ hR, ?_, ?_, ?_⟩
  · intro s x hx
    have hRxD : R x ∈ D := (hfix ▸ hR).2.1 hx |>.1
    have h := hleft s x hx
    change T.map s (R₀ (R x)) = R x at h
    rwa [hR₀.2.2.1 _ hRxD] at h
  · intro s x hx
    have h := hrightR s x (hR₀.1 hx)
    change R (T.map s (R₀ x)) = R x at h
    rwa [hR₀.2.2.1 x hx] at h
  · intro V hV
    obtain ⟨hVC, hv, hvc, hR₀V, hTV⟩ := hW V hV
    apply hRpres V hVC hv hvc
    intro s x hx
    exact (hTV s ⟨hR₀V hx, hR₀.2.1 (hVC hx)⟩).1

end Publication9
