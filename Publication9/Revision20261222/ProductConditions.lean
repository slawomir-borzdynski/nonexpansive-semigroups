module

public import Publication9.Revision20261222.ProductFactors
public import Publication9.Revision20261222.Statements

/-! The assertion of the abstract with distinct factors. Each piece of the
cover has its own factors B₁, …, B_m. In each factor the condition
concerns only the closed spans of weakly convergent diametral sequences. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Semigroup S]
  {C : Set X} {ι : Type} [Countable ι] {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
  {Y : ∀ i, κ i → Type} [∀ i j, NormedAddCommGroup (Y i j)] [∀ i j, NormedSpace ℝ (Y i j)]
  [∀ i j, CompleteSpace (Y i j)] {B : ∀ i j, Set (Y i j)}

/-- Theorem 4.3 assuming (*) for the closed span of each
weakly convergent diametral sequence in each factor. -/
theorem product_factor_retraction_of_sequences (T : NonexpansiveAction S C)
    (hLR : LeftReversible S) (hn : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hb : ∀ i j, WeaklyCompact (B i j)) (hcv : ∀ i j, Convex ℝ (B i j))
    (hs : ∀ i j, ∀ x : ℕ → Y i j, range x ⊆ B i j → DiametralSequence x →
      ∀ u, WeakTendsto x atTop u → HasStar (Submodule.span ℝ (range x)).topologicalClosure)
    (A : ι → Set X) (hcov : C = ⋃ i, A i) (ha : ∀ i, FactorsThroughProduct T (A i) (B i)) :
    (CommonFixed T).Nonempty ∧ ∃ R : X → X, IsRetraction C (CommonFixed T) R ∧
      ∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant T V → MapsTo R V V :=
  product_factor_retraction T hLR hn hw hc hb hcv
    (fun i j => (normalStructureStar_iff_weakDiametralSequence (hb i j) (hcv i j)).mpr (hs i j))
    A hcov ha

/-- In each factor the closed span of every weakly convergent diametral sequence has
the RNP or Szlenk index at most ω. The alternative may depend on the sequence. -/
theorem product_factor_retraction_of_rnp_or_szlenk (T : NonexpansiveAction S C)
    (hLR : LeftReversible S) (hn : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hb : ∀ i j, WeaklyCompact (B i j)) (hcv : ∀ i j, Convex ℝ (B i j))
    (h : ∀ i j, ∀ x : ℕ → Y i j, range x ⊆ B i j → DiametralSequence x →
      ∀ u, WeakTendsto x atTop u →
        HasRNP (Submodule.span ℝ (range x)).topologicalClosure ∨
        SzlenkLEOmega (Submodule.span ℝ (range x)).topologicalClosure)
    (A : ι → Set X) (hcov : C = ⋃ i, A i) (ha : ∀ i, FactorsThroughProduct T (A i) (B i)) :
    (CommonFixed T).Nonempty ∧ ∃ R : X → X, IsRetraction C (CommonFixed T) R ∧
      ∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant T V → MapsTo R V V :=
  product_factor_retraction T hLR hn hw hc hb hcv
    (fun i j => normalStructureStar_of_rnp_or_szlenk (hb i j) (hcv i j) (h i j)) A hcov ha

end Publication9.Revision20261222
