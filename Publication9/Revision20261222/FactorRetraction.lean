module

public import Publication9.Revision20261222.AdjoinIdentity
public import Publication9.Revision20261222.BaireHomothety
public import Publication9.Revision20261222.BruckOrbit
public import Publication9.Revision20261222.FactorClosure
public import Publication9.Revision20261222.FactorProfile
public import Publication9.Revision20261222.ProjectedProfile

/-! Theorem 4.3 for factorizations through finite powers. -/

@[expose] public section
noncomputable section
open Set
namespace Publication9.Revision20261222

variable {S X Y : Type} [Semigroup S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {C E A : Set X} {B : Set Y}
    {T : NonexpansiveAction S C}

/-- Factorization data for one piece of the cover. The conditions apply
only on the indicated domains. In particular L is affine on Bᵐ. -/
def FactorsThroughPower (T : NonexpansiveAction S C) (A : Set X) (B : Set Y) : Prop :=
  ∃ (d : S) (m : ℕ), 0 < m ∧ ∃ (W : X → Fin m → Y) (L : (Fin m → Y) → X),
    LipschitzOnWith 1 W A ∧ MapsTo W A (univ.pi fun _ => B) ∧
    LipschitzOnWith 1 L (univ.pi fun _ => B) ∧ IsAffineOn (univ.pi fun _ => B) L ∧
    EqOn (T.map d) (L ∘ W) A

variable [CompleteSpace Y]

theorem FactorsThroughPower.closure (h : FactorsThroughPower T A B)
    (hC : IsClosed C) (ha : A ⊆ C) (hb : WeaklyCompact B) :
    FactorsThroughPower T (closure A) B := by
  obtain ⟨d, m, hm, W, L, hW, hmap, hL, haf, he⟩ := h
  have hd := weaklyCompact_pi (fun _ : Fin m => hb)
  obtain ⟨F, _, hf, hfB, hEq⟩ := action_factor_closure T d hC ha hW hmap hd.isClosed hL he
  exact ⟨d, m, hm, F, L, hf, hfB, hL, haf, hEq⟩

/-- Restrict the action to E. The factorization still concerns
the action on C, so A need neither be invariant nor lie in E. -/
theorem FactorsThroughPower.subsingleton (h : FactorsThroughPower T A B)
    (hLR : LeftReversible S) (hb : WeaklyCompact B) (hcv : Convex ℝ B)
    (hs : HasNormalStructureStar B)
    (he : E ⊆ C) (hn : E.Nonempty) (hw : WeaklyCompact E) (hc : Convex ℝ E)
    (hi : Invariant T E) (hmin : MinimalInvariant (T.restrict E he hi))
    (c : E) {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (hh : MapsTo (AffineMap.homothety (c : X) k) E A) :
    E.Subsingleton := by
  obtain ⟨d, m, hm, W, L, hW, hmap, hL, haf, heq⟩ := h
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let T₀ := adjoinIdentity (T.restrict E he hi)
  have h₀ : MinimalInvariant T₀ := minimal_adjoinIdentity hmin
  have h₁ : ∀ x ∈ E, T₀.map 1 x = x := fun _ _ => rfl
  have hr := withOne_leftReversible hLR
  obtain ⟨F, hF⟩ := exists_minimal_convex_family T₀ hn hw hc
  have hp := minimalProfileUnion_profiles hr hn hw hc h₀ h₁ hF.1
  obtain ⟨hd, hd'⟩ := weaklyCompact_convex_pi (fun _ : Fin m => hb) (fun _ => hcv)
  have heq' : EqOn (T₀.map (d : WithOne S)) (L ∘ W) A := heq
  obtain ⟨U, _, hu, hU⟩ := factor_homothety_profile hp hw hc hd hd' hW hmap haf hL heq'
    c hk hk1 hh
  exact subsingleton_of_product_profile hr hn hw hc h₀ h₁ hF hU (fun _ => hb) (fun _ => hs) hu

/-- Theorem 4.3. The choices of d, m, W and L depend on the piece of the cover. -/
theorem factor_retraction [CompleteSpace X] {ι : Type} [Countable ι]
    (T : NonexpansiveAction S C) (hLR : LeftReversible S)
    (hn : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hb : WeaklyCompact B) (hcv : Convex ℝ B) (hs : HasNormalStructureStar B)
    (A : ι → Set X) (hcov : C = ⋃ i, A i) (ha : ∀ i, FactorsThroughPower T (A i) B) :
    (CommonFixed T).Nonempty ∧ ∃ R : X → X, IsRetraction C (CommonFixed T) R ∧
      ∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant T V → MapsTo R V V := by
  apply BruckIdeal.retraction_of_minimal_subsingleton T hn hw hc
  intro E he hnE hwE hcE hi hmin
  obtain ⟨i, c, k, hk, hk1, hh⟩ := baire_homothety hnE hwE hcE A (he.trans hcov.subset)
  have hA := (ha i).closure hw.isClosed ((subset_iUnion A i).trans hcov.symm.subset) hb
  exact hA.subsingleton hLR hb hcv hs he hnE hwE hcE hi hmin c hk hk1 (fun _ hx => (hh hx).2)

end Publication9.Revision20261222
