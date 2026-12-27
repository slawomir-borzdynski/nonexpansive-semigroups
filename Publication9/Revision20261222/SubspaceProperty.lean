module

public import Publication9.Revision20261222.StarLocalization

/-! Własności domkniętych podprzestrzeni używane w dowodzie lematu 4.2.
Wspólny zapis dla (*) i RNP, Main-2026-12-22.tex, wiersze 147–151 i 537. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Dowód lematu 4.2 korzysta z (*) tylko przez te cztery warunki. -/
structure IsSubspaceProperty (P : Submodule ℝ X → Prop) : Prop where
  finiteDimensional : ∀ (Y : Submodule ℝ X) [FiniteDimensional ℝ Y], P Y
  mono : ∀ {E F : Submodule ℝ X}, IsClosed (E : Set X) → IsClosed (F : Set X) →
    E ≤ F → P F → P E
  closedSpan_iff : ∀ {B : Set X}, B.Nonempty →
    (P (Submodule.span ℝ B).topologicalClosure ↔ P (differenceSpan B))
  localize : ∀ {B : Set X}, B.Nonempty → Convex ℝ B → ¬ P (differenceSpan B) →
    ∀ {δ : ℝ}, 0 < δ → ∃ y : ℕ → X, range y ⊆ B ∧ Tendsto y atTop (𝓝 (y 0)) ∧
      Metric.diam (range y) < δ ∧ ¬ P (differenceSpan (range y))

theorem isClosed_differenceSpan (B : Set X) : IsClosed (differenceSpan B : Set X) :=
  Submodule.isClosed_topologicalClosure _

theorem IsSubspaceProperty.differenceSpan_mono {P : Submodule ℝ X → Prop}
    (hP : IsSubspaceProperty P) {B C : Set X} (h : B ⊆ C) (hC : P (differenceSpan C)) :
    P (differenceSpan B) :=
  hP.mono (isClosed_differenceSpan B) (isClosed_differenceSpan C)
    (Revision20261222.differenceSpan_mono h) hC

/-- Własność (*) rozważana na podprzestrzeniach X. -/
abbrev starProperty (E : Submodule ℝ X) : Prop := HasStar E

theorem hasStar_finiteDimensional (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : HasStar E := by
  exact (hasStar_pi (fun _ : Fin (Module.finrank ℝ E) => ℝ) (fun _ => hasStar_real)).of_equiv
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv

theorem isSubspaceProperty_star : IsSubspaceProperty (starProperty (X := X)) where
  finiteDimensional Y _ := hasStar_finiteDimensional Y
  mono _ _ hle h := h.of_submodule_le hle
  closedSpan_iff := hasStar_closedSpan_iff_differenceSpan
  localize hn hc h _ hδ := exists_small_sequence_not_hasStar hn hc h hδ

end Publication9.Revision20261222
