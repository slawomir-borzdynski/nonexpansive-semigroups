module

public import Publication9.Revision20261222.NormalStructureEquivalences
public import Publication9.Revision20261222.RNPPermanence
public import Publication9.Revision20261222.RNPStar

/-! Normal structure relative to the RNP and the variant of Lemma 4.2 with the RNP in place of (*). -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : Set X}

/-- The RNP as a property of subspaces of X. -/
abbrev rnpProperty (E : Submodule ℝ X) : Prop := HasRNP E

theorem isSubspaceProperty_rnp [CompleteSpace X] :
    IsSubspaceProperty (rnpProperty (X := X)) where
  finiteDimensional Y _ := hasRNP_finiteDimensional Y
  mono hE hF hle h := by
    have := hE.completeSpace_coe
    have := hF.completeSpace_coe
    exact hasRNP_of_submodule_le h hle
  closedSpan_iff := hasRNP_closedSpan_iff_differenceSpan
  localize hn hc h _ hδ := exists_small_sequence_not_hasRNP hn hc h hδ

/-- NS_RNP is Definition 4.1 with the RNP in place of (*). -/
def HasNormalStructureRNP (A : Set X) : Prop :=
  ∀ B ⊆ A, B.Nonempty → IsClosed B → Convex ℝ B →
    (∀ x ∈ B, IsDiametral B x) → HasRNP (differenceSpan B)

theorem hasNormalStructureRNP_iff_rel :
    HasNormalStructureRNP A ↔ HasNormalStructureRel rnpProperty A := Iff.rfl

/-- Lemma 4.2 for NS_RNP with all conditions spelled out. -/
theorem flat_profile_equivalences_rnp [CompleteSpace X] (hb : Bornology.IsBounded A)
    (hc : Convex ℝ A) :
    (HasNormalStructureRNP A ↔
      ∀ B ⊆ A, B.Nonempty → IsClosed B → Convex ℝ B →
        ∀ (ω : Ultrafilter B) (r : ℝ), FlatDistanceProfile B ω r →
          HasRNP (differenceSpan B)) ∧
    (WeaklyCompact A →
      (HasNormalStructureRNP A ↔ ∀ x : ℕ → X, range x ⊆ A → DiametralSequence x →
        HasRNP (Submodule.span ℝ (range x)).topologicalClosure) ∧
      (HasNormalStructureRNP A ↔ ∀ x : ℕ → X, range x ⊆ A → DiametralSequence x →
        ∀ u, WeakTendsto x atTop u →
          HasRNP (Submodule.span ℝ (range x)).topologicalClosure)) :=
  flat_profile_equivalences isSubspaceProperty_rnp hb hc

/-- Since the RNP implies (*), NS_RNP implies NS_*. -/
theorem HasNormalStructureRNP.star [CompleteSpace X] (h : HasNormalStructureRNP A) :
    HasNormalStructureStar A := by
  intro B hB hn hcl hc hd
  have := (isClosed_differenceSpan B).completeSpace_coe
  exact hasStar_of_rnp (h B hB hn hcl hc hd)

/-- In a space with the RNP every set has NS_RNP. -/
theorem HasNormalStructureRNP.of_hasRNP [CompleteSpace X] (h : HasRNP X) (A : Set X) :
    HasNormalStructureRNP A := by
  intro B _ _ _ _ _
  have := (isClosed_differenceSpan B).completeSpace_coe
  exact hasRNP_submodule h _

end Publication9.Revision20261222
