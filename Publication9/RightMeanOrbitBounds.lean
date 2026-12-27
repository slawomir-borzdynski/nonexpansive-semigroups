module

public import Publication9.Basic

/-! Scalar orbit bounds require weak compactness, not continuity of the action. -/
@[expose] public section
noncomputable section
open Set
namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Semigroup S]

theorem weaklyCompact_scalar_orbit_bounded {C : Set X} (hw : WeaklyCompact C)
    (T : NonexpansiveAction S C) {x : X} (hx : x ∈ C) (φ : StrongDual ℝ X) :
    BoundedFunction (fun t : MulOpposite S => φ (T.map t.unop x)) := by
  have hcont := (WeakBilin.eval_continuous (topDualPairing ℝ X).flip φ).norm
  obtain ⟨B, hB⟩ := (show IsCompact _ from hw).bddAbove_image hcont.continuousOn
  refine ⟨B, fun t => ?_⟩
  exact hB ⟨toWeakSpace ℝ X (T.map t.unop x),
    ⟨T.map t.unop x, T.mapsTo t.unop hx, rfl⟩, rfl⟩

end Publication9
