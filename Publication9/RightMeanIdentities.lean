module

public import Publication9.Basic

/-! Identities forced by a weak representation of a right invariant mean. -/
@[expose] public section
noncomputable section
open Set
namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Semigroup S]

/-- The scalar characterization of the orbit barycenter. -/
def RightMeanRepresents {C : Set X} (m : LeftInvariantMean (MulOpposite S))
    (T : NonexpansiveAction S C) (U : X → X) : Prop :=
  ∀ x ∈ C, ∀ φ : StrongDual ℝ X,
    φ (U x) = m.eval (fun t => φ (T.map t.unop x))

theorem RightMeanRepresents.unique {C : Set X} {m : LeftInvariantMean (MulOpposite S)}
    {T : NonexpansiveAction S C} {U V : X → X}
    (hU : RightMeanRepresents m T U) (hV : RightMeanRepresents m T V) :
    ∀ x ∈ C, U x = V x := by
  intro x hx
  exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    (fun φ => (hU x hx φ).trans (hV x hx φ).symm)

theorem RightMeanRepresents.fixes {C : Set X} {m : LeftInvariantMean (MulOpposite S)}
    {T : NonexpansiveAction S C} {U : X → X} (hU : RightMeanRepresents m T U) :
    ∀ x ∈ CommonFixed T, U x = x := by
  intro x hx
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro φ
  rw [hU x hx.1 φ]
  have heq : (fun t : MulOpposite S => φ (T.map t.unop x)) = (fun _ => φ x) := by
    funext t
    rw [hx.2 t.unop]
  rw [heq]
  simpa only [mul_one, m.unit] using
    m.smul (φ x) (fun _ => 1) ⟨1, fun _ => by norm_num⟩

theorem RightMeanRepresents.rightInvariant {C : Set X}
    {m : LeftInvariantMean (MulOpposite S)} {T : NonexpansiveAction S C} {U : X → X}
    (hU : RightMeanRepresents m T U)
    (hb : ∀ x ∈ C, ∀ φ : StrongDual ℝ X,
      BoundedFunction (fun t : MulOpposite S => φ (T.map t.unop x))) :
    ∀ s, ∀ x ∈ C, U (T.map s x) = U x := by
  intro s x hx
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro φ
  rw [hU (T.map s x) (T.mapsTo s hx) φ, hU x hx φ]
  have heq : (fun t : MulOpposite S => φ (T.map t.unop (T.map s x))) =
      (fun t => φ (T.map ((MulOpposite.op s * t).unop) x)) := by
    funext t
    change φ (T.map t.unop (T.map s x)) = φ (T.map (t.unop * s) x)
    rw [T.mul_apply _ _ x hx]
  rw [heq]
  exact m.invariant (MulOpposite.op s) _ (hb x hx φ)

end Publication9
