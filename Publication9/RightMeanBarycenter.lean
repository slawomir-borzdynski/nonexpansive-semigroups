module

public import Publication9.RightMeanIdentities
public import Publication9.RightMeanOrbitBounds
public import Publication9.RightMeanGeometry

/-! The averaging contract and the composition step of the ergodic supplement.
The construction of the weak barycenter from a right invariant mean is separate.
-/

@[expose] public section
noncomputable section
open Set
namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Semigroup S]

/-- Properties required of the weak barycenter map; no commutation of a nonlinear
map with a mean, or weak continuity of the action, is asserted. -/
structure InvariantAveraging {C : Set X} (T : NonexpansiveAction S C) (U : X → X) : Prop where
  mapsTo : MapsTo U C C
  nonexpansive : IsNonexpansiveOn C U
  fixes : ∀ x ∈ CommonFixed T, U x = x
  rightInvariant : ∀ s, ∀ x ∈ C, U (T.map s x) = U x
  preserves : ∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant T V → MapsTo U V V

/-- A right invariant mean yields the weak barycenter of every orbit in C. -/
theorem exists_rightMeanAveraging [Nonempty S] (hright : RightAmenable S)
    (C : Set X) (hne : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (T : NonexpansiveAction S C) : ∃ U : X → X, InvariantAveraging T U := by
  obtain ⟨m⟩ := hright
  have hb := fun x (hx : x ∈ C) (φ : StrongDual ℝ X) =>
    weaklyCompact_scalar_orbit_bounded hw T hx φ
  obtain ⟨U, hUC, hUL, hUV, hrep⟩ : ∃ U : X → X,
      MapsTo U C C ∧ IsNonexpansiveOn C U ∧
      (∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant T V → MapsTo U V V) ∧
      RightMeanRepresents m T U := by
    obtain ⟨U, hUC, hrep⟩ := exists_rightMean_map m hne hw hc T
    exact ⟨U, hUC, hrep.nonexpansive hw, hrep.preserves hw, hrep⟩
  exact ⟨U, ⟨hUC, hUL, hrep.fixes, hrep.rightInvariant hb, hUV⟩⟩

/-- Composing an averaging map with a set-preserving retraction gives both
invariance identities on C. -/
theorem ergodic_retraction_of_averaging {C : Set X} (T : NonexpansiveAction S C)
    {U P : X → X} (hU : InvariantAveraging T U)
    (hP : IsRetraction C (CommonFixed T) P)
    (hpres : ∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant T V → MapsTo P V V) :
    ∃ R : X → X, IsRetraction C (CommonFixed T) R ∧
      (∀ s, ∀ x ∈ C, T.map s (R x) = R x) ∧
      (∀ s, ∀ x ∈ C, R (T.map s x) = R x) ∧
      ∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant T V → MapsTo R V V := by
  refine ⟨P ∘ U, ⟨hP.1, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact hP.2.1 (hU.mapsTo hx)
  · intro x hx
    change P (U x) = x
    rw [hU.fixes x hx, hP.2.2.1 x hx]
  · intro x hx y hy
    exact (hP.2.2.2 (U x) (hU.mapsTo hx) (U y) (hU.mapsTo hy)).trans
      (hU.nonexpansive x hx y hy)
  · intro s x hx
    exact (hP.2.1 (hU.mapsTo hx)).2 s
  · intro s x hx
    exact congrArg P (hU.rightInvariant s x hx)
  · intro V hVC hv hvc hTV x hx
    exact hpres V hVC hv hvc hTV (hU.preserves V hVC hv hvc hTV hx)

end Publication9
