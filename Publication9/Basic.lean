module

public import Mathlib

/-!
Basic vocabulary for Publication 9.

Maps are total ambient maps, with all action laws imposed only on the stated
domain. Their values outside that domain are immaterial. This allows retracts
and convex subsets to share the same ambient Banach space.
-/

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Topology
open scoped BigOperators ENNReal

namespace Publication9

variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def WeaklyCompact (C : Set X) : Prop :=
  IsCompact (toWeakSpace ℝ X '' C)

def WeakClosure (A : Set X) : Set X :=
  (toWeakSpace ℝ X) ⁻¹' closure (toWeakSpace ℝ X '' A)

def WeakTendsto {ι : Type} (f : ι → X) (l : Filter ι) (x : X) : Prop :=
  Tendsto (fun i => toWeakSpace ℝ X (f i)) l (𝓝 (toWeakSpace ℝ X x))

def IsNonexpansiveOn (C : Set X) (f : X → X) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ ‖x - y‖

structure NonexpansiveAction (S : Type) [Semigroup S] (C : Set X) where
  map : S → X → X
  mapsTo : ∀ s, MapsTo (map s) C C
  mul_apply : ∀ s t, ∀ x ∈ C, map (s * t) x = map s (map t x)
  nonexpansive : ∀ s, IsNonexpansiveOn C (map s)

def CommonFixed [Semigroup S] {C : Set X} (T : NonexpansiveAction S C) : Set X :=
  {x | x ∈ C ∧ ∀ s, T.map s x = x}

def IsRetraction (C D : Set X) (R : X → X) : Prop :=
  D ⊆ C ∧ MapsTo R C D ∧ (∀ x ∈ D, R x = x) ∧ IsNonexpansiveOn C R

def Invariant [Semigroup S] {C : Set X}
    (T : NonexpansiveAction S C) (V : Set X) : Prop :=
  ∀ s, MapsTo (T.map s) V V

def MinimalInvariant [Semigroup S] {C : Set X}
    (T : NonexpansiveAction S C) : Prop :=
  ∀ V ⊆ C, V.Nonempty → IsClosed V → Convex ℝ V → Invariant T V → V = C

def MinimalForMap (C : Set X) (T : X → X) : Prop :=
  ∀ V ⊆ C, V.Nonempty → IsClosed V → Convex ℝ V → MapsTo T V V → V = C

def LeftReversible (S : Type) [Semigroup S] : Prop :=
  ∀ a b : S, ∃ p q : S, a * p = b * q

def RightReversible (S : Type) [Semigroup S] : Prop :=
  ∀ a b : S, ∃ p q : S, p * a = q * b

def BoundedFunction (f : S → ℝ) : Prop :=
  ∃ M : ℝ, ∀ s, |f s| ≤ M

/-- A mean is specified on all functions, but its laws concern bounded functions
only; its values on unbounded functions are irrelevant. -/
structure LeftInvariantMean (S : Type) [Semigroup S] where
  eval : (S → ℝ) → ℝ
  add : ∀ f g, BoundedFunction f → BoundedFunction g →
    eval (fun s => f s + g s) = eval f + eval g
  smul : ∀ c f, BoundedFunction f → eval (fun s => c * f s) = c * eval f
  positive : ∀ f, BoundedFunction f → (∀ s, 0 ≤ f s) → 0 ≤ eval f
  unit : eval (fun _ => 1) = 1
  invariant : ∀ a f, BoundedFunction f → eval (fun s => f (a * s)) = eval f

def LeftAmenable (S : Type) [Semigroup S] : Prop := Nonempty (LeftInvariantMean S)
def RightAmenable (S : Type) [Semigroup S] : Prop := LeftAmenable (MulOpposite S)

/-- Common left multiples modulo `a ~ b ↔ ∃ u, a*u = b*u`.
For LR semigroups this is right reversibility of the canonical rc quotient. -/
def RightReversibleModuloRc (S : Type) [Semigroup S] : Prop :=
  ∀ a b : S, ∃ p q u : S, (p * a) * u = (q * b) * u

def InAR (S : Type) [Semigroup S] : Prop :=
  LeftAmenable S ∨ (LeftReversible S ∧ RightReversibleModuloRc S)

def Regular (S : Type) [Semigroup S] : Prop :=
  ∀ a : S, ∃ b : S, a * b * a = a

/-- Positive powers in a semigroup, without adjoining an identity. -/
def PositivePower [Semigroup S] (a : S) : ℕ → S
  | 0 => a
  | n + 1 => PositivePower a n * a

def Periodic (S : Type) [Semigroup S] : Prop :=
  ∀ a : S, (Set.range (PositivePower a)).Finite

/-- Surjectivity of the canonical map into the continuous bidual.
Do not confuse this with algebraic `Module.IsReflexive`. -/
def BanachReflexive (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ F : StrongDual ℝ (StrongDual ℝ X),
    ∃ x : X, ∀ f : StrongDual ℝ X, F f = f x

/-- Vector-measure definition, matching `def:rnp` in Main.tex. -/
def HasRNP (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsFiniteMeasure μ →
  ∀ ν : VectorMeasure Ω X,
    ν.variation Set.univ < ∞ →
    (∀ A, MeasurableSet A → μ A = 0 → ν A = 0) →
    ∃ g : Ω → X, Integrable g μ ∧
      ∀ A, MeasurableSet A → ν A = ∫ ω in A, g ω ∂μ

def HasFPP (C : Set X) : Prop :=
  ∀ T : X → X, MapsTo T C C → IsNonexpansiveOn C T → ∃ x ∈ C, T x = x

def HasCFPP (C : Set X) : Prop :=
  ∀ T : X → X, MapsTo T C C → IsNonexpansiveOn C T →
    (∃ x ∈ C, T x = x) →
    ∀ V ⊆ C, V.Nonempty → IsClosed V → Convex ℝ V → MapsTo T V V →
      ∃ x ∈ V, T x = x

def HasRF0For (C : Set X) (S : Type) [Semigroup S] : Prop :=
  ∀ D : Set X, D.Nonempty →
    ∀ R₀ : X → X, IsRetraction C D R₀ →
      ∀ T : NonexpansiveAction S D,
        ∃ R : X → X, IsRetraction C (CommonFixed T) R

end Publication9
