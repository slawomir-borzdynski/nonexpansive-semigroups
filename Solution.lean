module

public import Publication9
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Common fixed points for nonexpansive semigroups

Proofs of the statements in Challenge.lean from Sections 3–5 of the manuscript (Hexagon 2612.09652).
The main theorem allows the action map, the finite product and both maps in
the factorization to vary across a countable cover. The abstract's criterion
only tests the spans of weakly convergent diametral sequences. In particular
the retraction exists in every equivalent norm on c₀ and on ℓ₁(c₀).

All spaces are real. Maps on subsets are written as ambient functions.
Only their values on the indicated sets enter the hypotheses and conclusions.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise ZeroAtInfty unitInterval

namespace SemigroupFixedPoints

variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X}

/-- Compactness in the weak topology. -/
def WeakCompact (C : Set X) : Prop := IsCompact (toWeakSpace ℝ X '' C)

/-- Any two principal right ideals meet. -/
def LeftReversible (S : Type) [Semigroup S] : Prop := ∀ a b : S, ∃ p q : S, a * p = b * q

/-- A representation of the semigroup by nonexpansive self-maps of C. -/
def Acts [Semigroup S] (T : S → X → X) (C : Set X) : Prop :=
  (∀ s, MapsTo (T s) C C) ∧ (∀ s t, ∀ x ∈ C, T (s * t) x = T s (T t x)) ∧
  ∀ s, ∀ x ∈ C, ∀ y ∈ C, ‖T s x - T s y‖ ≤ ‖x - y‖

/-- There is no proper nonempty closed convex invariant subset of C. -/
def MinimalOn (T : S → X → X) (C : Set X) : Prop :=
  ∀ V ⊆ C, V.Nonempty → IsClosed V → Convex ℝ V → (∀ s, MapsTo (T s) V V) → V = C

/-- A common fixed point and a nonexpansive retraction preserving every closed
convex invariant subset. The retraction has no commutation requirement. -/
def Retracts (T : S → X → X) (C : Set X) : Prop :=
  let F := {x | x ∈ C ∧ ∀ s, T s x = x}
  F.Nonempty ∧ ∃ R : X → X,
    (F ⊆ C ∧ MapsTo R C F ∧ (∀ x ∈ F, R x = x) ∧
      ∀ x ∈ C, ∀ y ∈ C, ‖R x - R y‖ ≤ ‖x - y‖) ∧
    ∀ V ⊆ C, IsClosed V → Convex ℝ V → (∀ s, MapsTo (T s) V V) → MapsTo R V V

/-- A nonempty slice by a strict linear inequality. -/
def Slice (D A : Set X) : Prop :=
  A.Nonempty ∧ ∃ (f : StrongDual ℝ X) (a : ℝ), A = {x ∈ D | a < f x}

/-- Definition 2.2. In some slice, every sufficiently tall tree with steps at
most 1/n and successors converging weakly to their parent has a leaf near the root. -/
def TreeCondition (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ D : Set X, D.Nonempty → Bornology.IsBounded D → ∀ ε : ℝ, 0 < ε →
    ∃ A, Slice D A ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ v : List ℕ → X,
      (∀ τ, τ.length ≤ n → v τ ∈ A) →
      (∀ τ, τ.length < n → Tendsto (fun k => toWeakSpace ℝ X (v (τ ++ [k])))
        atTop (𝓝 (toWeakSpace ℝ X (v τ)))) →
      (∀ τ, τ.length < n → ∀ k, ‖v (τ ++ [k]) - v τ‖ ≤ 1 / (n : ℝ)) →
      ∃ τ : List ℕ, τ.length = n ∧ ‖v τ - v []‖ < ε

/-- Definition 4.1. On a closed convex subset all of whose points are
diametral, require the tree condition on the closed span of differences. -/
def RelativeNormalStructure (A : Set X) : Prop :=
  ∀ D ⊆ A, D.Nonempty → IsClosed D → Convex ℝ D →
    (∀ x ∈ D, IsLUB (dist x '' D) (Metric.diam D)) →
    TreeCondition (Submodule.span ℝ (D - D)).topologicalClosure

/-- The Radon–Nikodým property for vector measures of bounded variation
absolutely continuous with respect to a finite positive measure. -/
def RNP (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsFiniteMeasure μ →
  ∀ ν : VectorMeasure Ω X, ν.variation univ < ∞ →
    (∀ A, MeasurableSet A → μ A = 0 → ν A = 0) →
    ∃ g : Ω → X, Integrable g μ ∧ ∀ A, MeasurableSet A → ν A = ∫ ω in A, g ω ∂μ

/-- Finite Szlenk derivatives starting with the dual unit ball.
Remove each relatively weak-star open set of norm diameter at most δ. -/
def derivative (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (δ : ℝ) :
    ℕ → Set (WeakDual ℝ X)
  | 0 => WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  | j + 1 =>
    let K := derivative X δ j
    {f ∈ K | ∀ U : Set (WeakDual ℝ X), IsOpen U → f ∈ U →
      ¬ ∀ g ∈ U ∩ K, ∀ h ∈ U ∩ K, ‖WeakDual.toStrongDual g - WeakDual.toStrongDual h‖ ≤ δ}

/-- At each positive scale a finite derivative is empty. -/
def SzlenkAtMostOmega (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ r : ℕ, derivative X δ r = ∅

/-- On A, one action map factors through a finite product with the maximum norm
by two nonexpansive maps, the second affine on the product. -/
def Factors {κ : Type} [Fintype κ] {Y : κ → Type} [∀ j, NormedAddCommGroup (Y j)]
    [∀ j, NormedSpace ℝ (Y j)] (T : S → X → X) (A : Set X) (B : ∀ j, Set (Y j)) : Prop :=
  ∃ (d : S) (W : X → ∀ j, Y j) (L : (∀ j, Y j) → X),
    LipschitzOnWith 1 W A ∧ MapsTo W A (univ.pi B) ∧ LipschitzOnWith 1 L (univ.pi B) ∧
    (∀ x ∈ univ.pi B, ∀ y ∈ univ.pi B, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      L (a • x + b • y) = a • L x + b • L y) ∧ EqOn (T d) (L ∘ W) A

/-- The distance to the convex hull of all previous terms tends to the diameter. -/
def Diametral (x : ℕ → X) : Prop :=
  Bornology.IsBounded (range x) ∧ (∃ i j, x i ≠ x j) ∧
  Tendsto (fun n => Metric.infDist (x n) (convexHull ℝ (x '' Iio n))) atTop
    (𝓝 (Metric.diam (range x)))

open Publication9.Revision20261222

private def actionOf [Semigroup S] (T : S → X → X) (h : Acts T C) :
    Publication9.NonexpansiveAction S C := ⟨T, h.1, h.2.1, h.2.2⟩

private theorem fromSpace [Semigroup S] [Nonempty S] (hn : C.Nonempty)
    (T : S → X → X) (hT : Acts T C) (hLR : LeftReversible S)
    (h : HasRF0InvLR C) : Retracts T C := by
  obtain ⟨R, hr, hp⟩ := h S hLR (actionOf T hT)
  obtain ⟨x, hx⟩ := hn
  exact ⟨⟨R x, hr.2.1 hx⟩, R, hr, hp⟩

private theorem trees_iff : TreeCondition X ↔ HasStar X := by
  constructor
  · intro h D hn hb ε he
    obtain ⟨A, hs, N, hN, h⟩ := h D hn hb ε he
    exact ⟨A, hs, N, hN, fun n hn v hv => h n hn v hv.mem hv.weak hv.step⟩
  · intro h D hn hb ε he
    obtain ⟨A, hs, N, hN, h⟩ := h D hn hb ε he
    exact ⟨A, hs, N, hN, fun n hn v hm hw hstep => h n hn v ⟨hm, hw, hstep⟩⟩

private theorem normalOf {D : Set X} (h : RelativeNormalStructure D) :
    HasNormalStructureStar D := by
  intro B hB hn hcl hc hd
  exact trees_iff.mp (h B hB hn hcl hc (fun x hx => (hd x hx).2))

private theorem szlenkOf (h : SzlenkAtMostOmega X) : SzlenkLEOmega X := by
  intro δ hδ
  obtain ⟨r, hr⟩ := h δ hδ
  have he : ∀ n, szlenkIter X δ n = derivative X δ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [szlenkIter, derivative, ih]; rfl
  exact ⟨r, (he r).trans hr⟩

section Products
variable [CompleteSpace X] [Semigroup S] {ι : Type} [Countable ι]
    {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    {Y : ∀ i, κ i → Type} [∀ i j, NormedAddCommGroup (Y i j)] [∀ i j, NormedSpace ℝ (Y i j)]
    [∀ i j, CompleteSpace (Y i j)] {B : ∀ i j, Set (Y i j)}

/-- Theorem 4.3. Relative normal structure in each factor suffices. -/
theorem local_products (T : S → X → X) (hT : Acts T C) (hLR : LeftReversible S)
    (hn : C.Nonempty) (hw : WeakCompact C) (hc : Convex ℝ C)
    (hb : ∀ i j, WeakCompact (B i j)) (hv : ∀ i j, Convex ℝ (B i j))
    (hs : ∀ i j, RelativeNormalStructure (B i j)) (A : ι → Set X)
    (hcov : C = ⋃ i, A i) (ha : ∀ i, Factors T (A i) (B i)) :
    Retracts T C := by
  exact product_factor_retraction (B := B) (actionOf T hT) hLR hn hw hc hb hv
    (fun i j => normalOf (hs i j)) A hcov ha

/-- Abstract, after Proposition 4.7. The alternative may depend on the sequence. -/
theorem local_products_rnp_or_szlenk (T : S → X → X) (hT : Acts T C) (hLR : LeftReversible S)
    (hn : C.Nonempty) (hw : WeakCompact C) (hc : Convex ℝ C)
    (hb : ∀ i j, WeakCompact (B i j)) (hv : ∀ i j, Convex ℝ (B i j))
    (hs : ∀ i j, ∀ x : ℕ → Y i j, range x ⊆ B i j → Diametral x →
      ∀ u, Tendsto (fun n => toWeakSpace ℝ (Y i j) (x n)) atTop (𝓝 (toWeakSpace ℝ (Y i j) u)) →
        RNP (Submodule.span ℝ (range x)).topologicalClosure ∨
        SzlenkAtMostOmega (Submodule.span ℝ (range x)).topologicalClosure)
    (A : ι → Set X) (hcov : C = ⋃ i, A i) (ha : ∀ i, Factors T (A i) (B i)) :
    Retracts T C := by
  refine product_factor_retraction_of_rnp_or_szlenk (B := B) (actionOf T hT) hLR hn hw hc
    hb hv ?_ A hcov ha
  intro i j x hx hd u hu
  exact (hs i j x hx ⟨hd.bounded, hd.nonconstant, hd.limit⟩ u hu).imp id szlenkOf

end Products

section Spaces
variable [CompleteSpace X] [Semigroup S] [Nonempty S]

/-- Corollary 4.4 and Proposition 4.7 for the ambient space. -/
theorem rnp_or_szlenk (h : RNP X ∨ SzlenkAtMostOmega X)
    (hn : C.Nonempty) (hw : WeakCompact C) (hc : Convex ℝ C)
    (T : S → X → X) (hT : Acts T C) (hLR : LeftReversible S) :
    Retracts T C := by
  apply fromSpace hn T hT hLR
  rcases h with hr | hs
  · exact rf0InvLR_of_rnp hr hn hw hc
  · exact (szlenkOf hs).rf0InvLR hn hw hc

/-- The first part of Goel's Question 10.2, also for every space isomorphic to
a subspace of c₀. Here c₀ is the space of real sequences vanishing at infinity. -/
theorem subspaces_cZero (J : X →L[ℝ] C₀(ℕ, ℝ)) {c : ℝ} (hc0 : 0 < c)
    (hJ : ∀ x, ‖x‖ ≤ c * ‖J x‖) (hn : C.Nonempty) (hw : WeakCompact C) (hc : Convex ℝ C)
    (T : S → X → X) (hT : Acts T C) (hLR : LeftReversible S) :
    Retracts T C := by
  exact fromSpace hn T hT hLR (rf0InvLR_of_bounded_below_cZero J hc0 hJ hn hw hc)

/-- Application of Lemma 4.8 to ℓ₁(c₀) with any equivalent norm. -/
theorem ellOne_cZero (e : X ≃L[ℝ] lp (fun _ : ℕ => C₀(ℕ, ℝ)) 1)
    (hn : C.Nonempty) (hw : WeakCompact C) (hc : Convex ℝ C)
    (T : S → X → X) (hT : Acts T C) (hLR : LeftReversible S) :
    Retracts T C := by
  exact fromSpace hn T hT hLR (lone_cZero_rf0InvLR e hn hw hc)

end Spaces

/-- Lemma 4.8. The tree condition passes to ℓₚ-sums over arbitrary index sets. -/
theorem ellP {ι : Type} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (h : ∀ i, TreeCondition (E i)) : TreeCondition (lp E p) := by
  exact trees_iff.mpr (hasStar_lpSum hp (fun i => trees_iff.mp (h i)))

/-- Constant extension at both ends of the unit interval. -/
def extend (γ : C(I, X)) (t : ℝ) : X := γ (projIcc 0 1 zero_le_one t)

/-- Piecewise affine curves starting at zero, with slopes in D. -/
def curves (D : Set X) : Set C(I, X) :=
  {γ | γ 0 = 0 ∧ ∃ P : Finset ℝ, ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
    (∀ u ∈ P, u ∉ Ioo s t) → ∃ v ∈ D, ∀ r ∈ Icc s t, extend γ r = extend γ s + (r - s) • v}

/-- Lemma 5.1. Dentability is equivalent to stability in variation.
The topology on the space of continuous curves is uniform convergence. -/
theorem dentability_and_variation (D : Set X) (hn : D.Nonempty) (hb : Bornology.IsBounded D) :
    (∀ ε : ℝ, 0 < ε → ∃ A, Slice D A ∧ Metric.diam A < ε) ↔
    ∀ ε : ℝ, 0 < ε → ∃ U : Set C(I, X), IsOpen U ∧ (curves D ∩ U).Nonempty ∧
      ∀ γ ∈ curves D ∩ U, ∀ η ∈ curves D ∩ U, eVariationOn (η - γ) univ < ENNReal.ofReal ε := by
  exact dentable_iff_stable_slopeFamily hn hb

/-- Corollary 5.3. Every point of a nontrivial minimal set is the base of a
nowhere differentiable 1-Lipschitz loop. At the endpoints derivatives are one-sided. -/
theorem minimal_loops [CompleteSpace X] [Semigroup S] (T : S → X → X)
    (hT : Acts T C) (hLR : LeftReversible S) (hw : WeakCompact C) (hc : Convex ℝ C)
    (hm : MinimalOn T C) (hnt : C.Nontrivial) :
    ∀ p ∈ C, ∃ γ : C(I, X), LipschitzWith 1 γ ∧ (∀ t, γ t ∈ C) ∧ γ 0 = p ∧ γ 1 = p ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ¬ DifferentiableWithinAt ℝ (extend γ) (Icc 0 1) t := by
  intro p hp
  obtain ⟨γ, hl, hd⟩ := (minimal_loops_self (T := actionOf T hT) hLR hw hc hm hnt).2.2 p hp
  exact ⟨γ, hl.lipschitz, hl.mem, hl.left, hl.right, hd⟩

section Profiles
variable [Monoid S] {Y : Type} [Nonempty Y]

/-- Compact families of ultrafilters with the two inclusion laws of Section 3. -/
def CompactFamily (b : S → Y → Y) (L : S → Set (Ultrafilter Y)) : Prop :=
  (∀ s t, L (s * t) ⊆ L t) ∧ (∀ s t, MapsTo (Ultrafilter.map (b t)) (L (s * t)) (L s)) ∧
  (∀ s, (L s).Nonempty) ∧ ∀ s, IsCompact (L s)

/-- Lemma 3.1. A single minimal family works simultaneously for every net of
asymptotically equivariant maps. We allow any nontrivial filter on the index set.
The limit is the relative Chebyshev radius of C. -/
theorem goebel_karlovitz (T : S → X → X) (hT : Acts T C) (hLR : LeftReversible S)
    (b : S → Y → Y) (hb1 : ∀ i, b 1 i = i) (hbm : ∀ s t i, b (s * t) i = b s (b t i))
    (hne : C.Nonempty) (hw : WeakCompact C) (hc : Convex ℝ C) (hm : MinimalOn T C)
    (A : S → Set Y) (hn : ∀ s, (A s).Nonempty) (ha : ∀ s t, A (s * t) ⊆ A t)
    (hb : ∀ s t, MapsTo (b t) (A (s * t)) (A s)) :
    (∃ L ≤ (fun s => {w : Ultrafilter Y | A s ∈ w}), Minimal (CompactFamily b) L) ∧
    ∀ L, Minimal (CompactFamily b) L →
      (∀ s t, Ultrafilter.map (b t) '' L (s * t) = L s) ∧
      ∀ (J : Type) (l : Filter J) [l.NeBot] (φ : J → Y → X), (∀ j i, φ j i ∈ C) →
        (∀ s i, Tendsto (fun j => ‖φ j (b s i) - T s (φ j i)‖) l (𝓝 0)) →
        ∀ w ∈ L 1, ∀ p ∈ C,
          Tendsto (fun i => limsup (fun j => ‖φ j i - p‖) l) (w : Filter Y)
            (𝓝 (sInf {r : ℝ | ∃ c ∈ C, ∀ x ∈ C, dist c x ≤ r})) := by
  have he : CompactFamily b = Publication9.Revision20261222.CompactFamily (liftAction b) := by
    funext L
    apply propext
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩,
      fun h => ⟨h.subset, h.maps, h.nonempty, h.compact⟩⟩
  rw [he]
  exact generalized_goebel_karlovitz (T := actionOf T hT) (b := b) (A := A) hLR hb1 hbm hne
    hw hc hm hn ⟨ha, hb⟩

end Profiles

end SemigroupFixedPoints
