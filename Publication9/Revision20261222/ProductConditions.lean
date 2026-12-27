module

public import Publication9.Revision20261222.ProductFactors
public import Publication9.Revision20261222.Statements

/-! Teza abstraktu z różnymi czynnikami (Main-2026-12-27.tex, wiersze 35–41).
Dla każdej części pokrycia czynniki B₁, …, B_m wybieramy osobno, a w każdym z nich
warunek dotyczy tylko domkniętych otoczek słabo zbieżnych ciągów diametralnych. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Semigroup S]
  {C : Set X} {ι : Type} [Countable ι] {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
  {Y : ∀ i, κ i → Type} [∀ i j, NormedAddCommGroup (Y i j)] [∀ i j, NormedSpace ℝ (Y i j)]
  [∀ i j, CompleteSpace (Y i j)] {B : ∀ i j, Set (Y i j)}

/-- Twierdzenie 4.3 z warunkiem (*) dla domkniętej otoczki liniowej każdego słabo
zbieżnego ciągu diametralnego w każdym czynniku. -/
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

/-- Teza abstraktu, wiersze 38–41. W każdym czynniku każdy słabo zbieżny ciąg diametralny
ma domkniętą otoczkę liniową z RNP albo z Sz ≤ ω, przy czym wybór może zależeć od ciągu. -/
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
