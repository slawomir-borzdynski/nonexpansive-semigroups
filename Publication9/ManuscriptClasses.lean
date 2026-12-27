module

public import Publication9.Main

/-! Interfaces for Main-2026-12-12.tex, `def:ar` and `prop:closure`.
The legacy predicate `InAR` denotes the base class AR₀, not its closure AR.
This leaf keeps that distinction explicit without changing the R28 dependencies.
-/
@[expose] public section
noncomputable section
open Set
namespace Publication9
variable {X S Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The base class AR₀ in the frozen manuscript. -/
abbrev InAR0 (S : Type) [Semigroup S] : Prop := InAR S

/-- Membership in A_C, including preservation of all closed convex invariant sets. -/
def InAC (C : Set X) (S : Type) [Semigroup S] : Prop :=
  ∀ T : NonexpansiveAction S C,
    ∃ R : X → X, IsRetraction C (CommonFixed T) R ∧
      ∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant T V → MapsTo R V V

/-- Pull back a representation along a semigroup homomorphism. -/
def NonexpansiveAction.pullback [Semigroup S] [Semigroup Q] {C : Set X}
    (T : NonexpansiveAction Q C) (f : S →ₙ* Q) : NonexpansiveAction S C where
  map s := T.map (f s)
  mapsTo s := T.mapsTo (f s)
  mul_apply := by
    intro s t x hx
    simpa only [map_mul] using T.mul_apply (f s) (f t) x hx
  nonexpansive s := T.nonexpansive (f s)

theorem NonexpansiveAction.commonFixed_pullback [Semigroup S] [Semigroup Q]
    {C : Set X} (T : NonexpansiveAction Q C) (f : S →ₙ* Q)
    (hf : Function.Surjective f) : CommonFixed (T.pullback f) = CommonFixed T := by
  ext x
  constructor
  · rintro ⟨hx, hfix⟩
    refine ⟨hx, ?_⟩
    intro q
    obtain ⟨s, rfl⟩ := hf q
    exact hfix s
  · rintro ⟨hx, hfix⟩
    exact ⟨hx, fun s => hfix (f s)⟩

/-- Main-2026-12-12.tex `prop:closure` (1); no compactness or RNP assumption. -/
theorem InAC.surjective_image [Semigroup S] [Semigroup Q] {C : Set X}
    (h : InAC C S) (f : S →ₙ* Q) (hf : Function.Surjective f) : InAC C Q := by
  intro T
  obtain ⟨R, hR, hpres⟩ := h (T.pullback f)
  refine ⟨R, T.commonFixed_pullback f hf ▸ hR, ?_⟩
  intro V hVC hv hvc hi
  exact hpres V hVC hv hvc (fun s => hi (f s))

/-- Retract lifting gives the RF₀ conclusion for every class A_C. -/
theorem InAC.hasRF0For [Semigroup S] [Nonempty S] {C : Set X}
    (h : InAC C S) : HasRF0For C S := by
  intro D _ R₀ hR₀ T
  obtain ⟨R, hR, _⟩ := h (T.retractLift hR₀)
  exact ⟨R, T.commonFixed_retractLift hR₀ ▸ hR⟩

/-- The already proved R28 theorem covers AR₀, the base case of `thm:main`. -/
theorem base_inAC [CompleteSpace X] [Semigroup S] [Nonempty S]
    (hbase : InAR0 S) (hRNP : HasRNP X) (C : Set X) (hne : C.Nonempty)
    (hw : WeaklyCompact C) (hc : Convex ℝ C) : InAC C S := by
  intro T
  exact retraction_principle C hne hw hc T
    (hereditary_fixed_points hbase hRNP C hne hw hc T)

/-- The base theorem also supplies the lifted retraction conclusion. -/
theorem base_rf0 [CompleteSpace X] [Semigroup S] [Nonempty S]
    (hbase : InAR0 S) (hRNP : HasRNP X) (C : Set X) (hne : C.Nonempty)
    (hw : WeaklyCompact C) (hc : Convex ℝ C) : HasRF0For C S :=
  (base_inAC hbase hRNP C hne hw hc).hasRF0For

end Publication9
