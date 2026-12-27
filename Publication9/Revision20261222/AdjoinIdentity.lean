module

public import Publication9.Basic

/-! Dołączenie jedynki do półgrupy z początku §3 w Main-2026-12-22.tex. -/

@[expose] public section
noncomputable section
open Set
namespace Publication9.Revision20261222

variable {S X : Type} [Semigroup S] [NormedAddCommGroup X] {C : Set X}

/-- Nowa jedynka działa identycznościowo także wtedy, gdy półgrupa miała
już element neutralny działający jako retrakcja. -/
def adjoinIdentity (T : NonexpansiveAction S C) : NonexpansiveAction (WithOne S) C where
  map := WithOne.recOneCoe (motive := fun _ => X → X) id T.map
  mapsTo := by
    intro s
    cases s using WithOne.recOneCoe with
    | one => exact mapsTo_id C
    | coe s => exact T.mapsTo s
  mul_apply := by
    intro s t x hx
    cases s using WithOne.recOneCoe with
    | one => simp only [one_mul, WithOne.recOneCoe_one, id_eq]
    | coe s =>
      cases t using WithOne.recOneCoe with
      | one => simp only [mul_one, WithOne.recOneCoe_one, id_eq]
      | coe t => exact T.mul_apply s t x hx
  nonexpansive := by
    intro s
    cases s using WithOne.recOneCoe with
    | one => exact fun _ _ _ _ => le_rfl
    | coe s => exact T.nonexpansive s

theorem withOne_leftReversible (h : LeftReversible S) : LeftReversible (WithOne S) := by
  intro s t
  cases s using WithOne.recOneCoe with
  | one => exact ⟨t, 1, (one_mul t).trans (mul_one t).symm⟩
  | coe s =>
    cases t using WithOne.recOneCoe with
    | one => exact ⟨1, ↑s, (mul_one _).trans (one_mul _).symm⟩
    | coe t =>
      obtain ⟨p, q, heq⟩ := h s t
      exact ⟨↑p, ↑q, congrArg (fun u : S => (u : WithOne S)) heq⟩

theorem invariant_adjoinIdentity (T : NonexpansiveAction S C) (V : Set X) :
    Invariant (adjoinIdentity T) V ↔ Invariant T V := by
  refine ⟨fun h s => h ↑s, fun h s => ?_⟩
  cases s using WithOne.recOneCoe with
  | one => exact mapsTo_id V
  | coe s => exact h s

theorem minimal_adjoinIdentity [NormedSpace ℝ X] {T : NonexpansiveAction S C}
    (hmin : MinimalInvariant T) :
    MinimalInvariant (adjoinIdentity T) := by
  intro V hVC hv hcl hcv hi
  exact hmin V hVC hv hcl hcv ((invariant_adjoinIdentity T V).mp hi)

theorem commonFixed_adjoinIdentity (T : NonexpansiveAction S C) :
    CommonFixed (adjoinIdentity T) = CommonFixed T := by
  ext x
  refine ⟨fun h => ⟨h.1, fun s => h.2 ↑s⟩, fun h => ⟨h.1, ?_⟩⟩
  intro s
  cases s using WithOne.recOneCoe with
  | one => rfl
  | coe s => exact h.2 s

end Publication9.Revision20261222
