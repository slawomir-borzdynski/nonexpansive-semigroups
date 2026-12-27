module

public import Publication9.BruckRetraction
public import Publication9.Algebra

/-! Actions obtained by a retraction and by iterating a single map. -/
@[expose] public section
noncomputable section
open Set
namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def NonexpansiveAction.retractLift [Semigroup S] {C D : Set X}
    (T : NonexpansiveAction S D) {R : X → X} (hR : IsRetraction C D R) :
    NonexpansiveAction S C where
  map s x := T.map s (R x)
  mapsTo := fun s _ hx => hR.1 (T.mapsTo s (hR.2.1 hx))
  mul_apply := by
    intro s t x hx
    rw [hR.2.2.1 _ (T.mapsTo t (hR.2.1 hx))]
    exact T.mul_apply s t (R x) (hR.2.1 hx)
  nonexpansive := by
    intro s x hx y hy
    exact (T.nonexpansive s (R x) (hR.2.1 hx) (R y) (hR.2.1 hy)).trans
      (hR.2.2.2 x hx y hy)

omit [NormedSpace ℝ X] in
theorem NonexpansiveAction.commonFixed_retractLift [Semigroup S] [Nonempty S]
    {C D : Set X} (T : NonexpansiveAction S D) {R : X → X} (hR : IsRetraction C D R) :
    CommonFixed (T.retractLift hR) = CommonFixed T := by
  classical
  ext x
  constructor
  · rintro ⟨hx, hfix⟩
    let s : S := Classical.choice inferInstance
    have hxD : x ∈ D := (hfix s) ▸ T.mapsTo s (hR.2.1 hx)
    refine ⟨hxD, fun t => ?_⟩
    have ht := hfix t
    change T.map t (R x) = x at ht
    rwa [hR.2.2.1 x hxD] at ht
  · rintro ⟨hx, hfix⟩
    refine ⟨hR.1 hx, fun s => ?_⟩
    change T.map s (R x) = x
    rw [hR.2.2.1 x hx]
    exact hfix s

def iterateAction {C : Set X} (f : X → X) (hm : MapsTo f C C)
    (hl : IsNonexpansiveOn C f) : NonexpansiveAction (Multiplicative ℕ) C where
  map n := f^[n.toAdd]
  mapsTo := fun n => hm.iterate n.toAdd
  mul_apply := fun s t x _ => Function.iterate_add_apply f s.toAdd t.toAdd x
  nonexpansive := by
    have hi (n : ℕ) : IsNonexpansiveOn C f^[n] := by
      induction n with
      | zero => intro x _ y _; simp
      | succ n ih =>
        intro x hx y hy
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact (hl _ (hm.iterate n hx) _ (hm.iterate n hy)).trans (ih x hx y hy)
    exact fun n => hi n.toAdd

theorem commutative_inAR (A : Type) [CommSemigroup A] [Nonempty A] : InAR A := by
  apply two_sided_inAR
  · intro a b; exact ⟨b, a, mul_comm _ _⟩
  · intro a b; exact ⟨b, a, mul_comm _ _⟩

end Publication9
