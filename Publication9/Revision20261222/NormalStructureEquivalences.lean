module

public import Publication9.Revision20261222.AdaptiveProfileLimit
public import Publication9.ActionReduction
public import Publication9.WeakCurveLimits

/-! The equivalent criteria in Lemma 4.2. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {A B : Set X} {ω : Ultrafilter B} {r : ℝ}
    {P : Submodule ℝ X → Prop}

/-- A witness to failure of the sequential criterion for a general subspace property. -/
theorem FlatDistanceProfile.exists_weak_diametral_sequence_rel (hP : IsSubspaceProperty P)
    (hp : FlatDistanceProfile B ω r) (hn : B.Nonempty) (hw : WeaklyCompact B)
    (hc : Convex ℝ B) (hf : ¬ P (differenceSpan B)) :
    ∃ (x : ℕ → X) (u : X), range x ⊆ B ∧ DiametralSequence x ∧ WeakTendsto x atTop u ∧
      ¬ P (Submodule.span ℝ (range x)).topologicalClosure := by
  obtain ⟨_, K, hK⟩ := hp.exists_seed hP hn hw.isBounded hw.isClosed hc hf
  obtain ⟨u, _, hu⟩ := hw.exists_weak_ultrafilter_limit
    (fun a : B => (a : X)) (fun a => a.property) ω
  obtain ⟨p⟩ := hK.adaptive hP hp hw hc hu
  exact ⟨p.x, u, range_subset_iff.mpr fun n => (p.chain.good _).subset (p.chain.mem n),
    p.chain.sequence hw.isBounded p.tendsto_zero, p.weak_x, p.fails hP⟩

theorem WeakDiametralSequenceCriterionRel.flatProfileCriterion (hP : IsSubspaceProperty P)
    (h : WeakDiametralSequenceCriterionRel P A) (hw : WeaklyCompact A) :
    FlatProfileCriterionRel P A := by
  intro B hB hn hcl hc ω r hp
  by_contra hf
  obtain ⟨x, u, hx, hd, hu, hfail⟩ := hp.exists_weak_diametral_sequence_rel hP hn
    (hw.of_closed_convex_subset hcl hc hB) hc hf
  exact hfail (h x (hx.trans hB) hd u hu)

theorem normalStructureRel_iff_weakDiametralSequence (hP : IsSubspaceProperty P)
    (hw : WeaklyCompact A) (hc : Convex ℝ A) :
    HasNormalStructureRel P A ↔ WeakDiametralSequenceCriterionRel P A :=
  ⟨fun h => (h.sequenceCriterion hP hw.isClosed hc).weak,
    fun h => (h.flatProfileCriterion hP hw).normalStructure hw.isBounded⟩

theorem normalStructureRel_iff_diametralSequence (hP : IsSubspaceProperty P)
    (hw : WeaklyCompact A) (hc : Convex ℝ A) :
    HasNormalStructureRel P A ↔ DiametralSequenceCriterionRel P A :=
  ⟨fun h => h.sequenceCriterion hP hw.isClosed hc,
    fun h => (normalStructureRel_iff_weakDiametralSequence hP hw hc).mpr h.weak⟩

/-- Lemma 4.2 for any property satisfying the conditions in IsSubspaceProperty. -/
theorem flat_profile_equivalences (hP : IsSubspaceProperty P) (hb : Bornology.IsBounded A)
    (hc : Convex ℝ A) :
    (HasNormalStructureRel P A ↔ FlatProfileCriterionRel P A) ∧
    (WeaklyCompact A →
      (HasNormalStructureRel P A ↔ DiametralSequenceCriterionRel P A) ∧
      (HasNormalStructureRel P A ↔ WeakDiametralSequenceCriterionRel P A)) :=
  ⟨normalStructureRel_iff_flatProfile hP hb, fun hw =>
    ⟨normalStructureRel_iff_diametralSequence hP hw hc,
      normalStructureRel_iff_weakDiametralSequence hP hw hc⟩⟩

/-! ### Property (*) -/

/-- A witness to failure of the sequential criterion in the last sentence of the lemma. -/
theorem FlatDistanceProfile.exists_weak_diametral_sequence (hp : FlatDistanceProfile B ω r)
    (hn : B.Nonempty) (hw : WeaklyCompact B) (hc : Convex ℝ B)
    (hf : ¬ HasStar (differenceSpan B)) :
    ∃ (x : ℕ → X) (u : X), range x ⊆ B ∧ DiametralSequence x ∧ WeakTendsto x atTop u ∧
      ¬ HasStar (Submodule.span ℝ (range x)).topologicalClosure :=
  hp.exists_weak_diametral_sequence_rel isSubspaceProperty_star hn hw hc hf

theorem WeakDiametralSequenceCriterion.flatProfileCriterion
    (h : WeakDiametralSequenceCriterion A) (hw : WeaklyCompact A) : FlatProfileCriterion A :=
  WeakDiametralSequenceCriterionRel.flatProfileCriterion isSubspaceProperty_star h hw

theorem normalStructureStar_iff_weakDiametralSequence (hw : WeaklyCompact A) (hc : Convex ℝ A) :
    HasNormalStructureStar A ↔ WeakDiametralSequenceCriterion A :=
  normalStructureRel_iff_weakDiametralSequence isSubspaceProperty_star hw hc

theorem normalStructureStar_iff_diametralSequence (hw : WeaklyCompact A) (hc : Convex ℝ A) :
    HasNormalStructureStar A ↔ DiametralSequenceCriterion A :=
  normalStructureRel_iff_diametralSequence isSubspaceProperty_star hw hc

/-- Lemma 4.2. Boundedness suffices for the flat profile criterion. -/
theorem flat_rnp (hb : Bornology.IsBounded A) (hc : Convex ℝ A) :
    (HasNormalStructureStar A ↔ FlatProfileCriterion A) ∧
    (WeaklyCompact A →
      (HasNormalStructureStar A ↔ DiametralSequenceCriterion A) ∧
      (HasNormalStructureStar A ↔ WeakDiametralSequenceCriterion A)) := by
  exact ⟨normalStructureStar_iff_flatProfile hb, fun hw =>
    ⟨normalStructureStar_iff_diametralSequence hw hc,
      normalStructureStar_iff_weakDiametralSequence hw hc⟩⟩

end Publication9.Revision20261222
