module

public import Publication9.Revision20261222.ProductFactors
public import Publication9.Revision20261222.RetractFactor

/-! Uwagi 4.5 i 4.6 dla twierdzenia 4.3 z różnymi czynnikami B₁, …, Bₘ.
Odpowiada redakcji Main.tex z 25 XII 2026, późniejszej niż migawka Main-2026-12-22.tex.
Wersje dla potęgi jednego zbioru są w RetractFactor. -/

@[expose] public section
noncomputable section
open Set
namespace Publication9.Revision20261222

variable {S X : Type} [Semigroup S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C D : Set X} {R : X → X}

theorem FactorsThroughProduct.retractLift {κ : Type} [Fintype κ] {Y : κ → Type}
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)] {A : Set X}
    {T : NonexpansiveAction S D} {B : ∀ j, Set (Y j)} (h : FactorsThroughProduct T A B)
    (hR : IsRetraction C D R) :
    FactorsThroughProduct (T.retractLift hR) (C ∩ R ⁻¹' A) B := by
  obtain ⟨d, W, L, hW, hmap, hL, haf, he⟩ := h
  refine ⟨d, W ∘ R, L, ?_, fun _ hx => hmap hx.2, hL, haf, fun _ hx => he hx.2⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hr : dist (R x) (R y) ≤ dist x y := by
    simpa only [dist_eq_norm] using hR.2.2.2 x hx.1 y hy.1
  exact (hW.dist_le_mul (R x) hx.2 (R y) hy.2).trans (mul_le_mul_of_nonneg_left hr (by simp))

variable [Nonempty S] [CompleteSpace X] {ι : Type} [Countable ι]
    {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    {Y : ∀ i, κ i → Type} [∀ i j, NormedAddCommGroup (Y i j)] [∀ i j, NormedSpace ℝ (Y i j)]
    [∀ i j, CompleteSpace (Y i j)] {B : ∀ i j, Set (Y i j)}

/-- Uwaga 4.5 dla różnych czynników. Zbiór D nie musi być wypukły ani słabo zwarty. -/
theorem product_factor_retraction_on_retract (T : NonexpansiveAction S D)
    (hR : IsRetraction C D R) (hLR : LeftReversible S)
    (hn : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hb : ∀ i j, WeaklyCompact (B i j)) (hcv : ∀ i j, Convex ℝ (B i j))
    (hs : ∀ i j, HasNormalStructureStar (B i j))
    (A : ι → Set X) (hcov : D = ⋃ i, A i) (ha : ∀ i, FactorsThroughProduct T (A i) (B i)) :
    (CommonFixed T).Nonempty ∧ ∃ P, RetractConclusion T hR P := by
  let E (i : ι) := C ∩ R ⁻¹' A i
  have hE : C = ⋃ i, E i := by
    refine Subset.antisymm ?_ (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov.subset (hR.2.1 hx))
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  obtain ⟨hf, P, hp, hv⟩ := product_factor_retraction (T.retractLift hR) hLR hn hw hc hb hcv hs
    E hE (fun i => (ha i).retractLift hR)
  rw [T.commonFixed_retractLift hR] at hf
  exact ⟨hf, P, retractConclusion_of_lift hR hp hv⟩

/-- Uwaga 4.6 dla różnych czynników. Obie tożsamości obowiązują na całym C. -/
theorem rightAmenable_product_factor_retraction (T : NonexpansiveAction S D)
    (hR : IsRetraction C D R) (hLR : LeftReversible S) (hr : RightAmenable S)
    (hn : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hb : ∀ i j, WeaklyCompact (B i j)) (hcv : ∀ i j, Convex ℝ (B i j))
    (hs : ∀ i j, HasNormalStructureStar (B i j))
    (A : ι → Set X) (hcov : D = ⋃ i, A i) (ha : ∀ i, FactorsThroughProduct T (A i) (B i)) :
    (CommonFixed T).Nonempty ∧ ∃ P, RetractConclusion T hR P ∧
      ∀ s, ∀ x ∈ C, T.map s (P x) = P x ∧ P (T.map s (R x)) = P x := by
  obtain ⟨hf, P, hp⟩ :=
    product_factor_retraction_on_retract T hR hLR hn hw hc hb hcv hs A hcov ha
  obtain ⟨U, hu⟩ := exists_rightMeanAveraging hr C hn hw hc (T.retractLift hR)
  have hp' : IsRetraction C (CommonFixed (T.retractLift hR)) P := by
    rw [T.commonFixed_retractLift hR]
    exact hp.ambient
  obtain ⟨Q, hq, _, hright, hv⟩ :=
    ergodic_retraction_of_averaging (T.retractLift hR) hu hp' hp.preserves_lift
  have hQ := retractConclusion_of_lift (T := T) hR hq hv
  exact ⟨hf, Q, hQ, fun s x hx => ⟨(hQ.ambient.2.1 hx).2 s, hright s x hx⟩⟩

end Publication9.Revision20261222
