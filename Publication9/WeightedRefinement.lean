module
public import Publication9.WeightedIndex
public import Publication9.OrbitResponseUpdate

/-! Weighted subdivision of one active cell, retaining all other cells.
The finite encoding does not impose a spatial order on the original labels. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace Publication9
namespace ColourPartition

abbrev SplitLabel (P : ColourPartition) (a : Fin P.size) (n : ℕ) :=
  {b : Fin P.size // b ≠ a} ⊕ Fin n

def splitLabel (P : ColourPartition) (a : Fin P.size) {n : ℕ}
    (b : Fin P.size) (j : Fin n) : SplitLabel P a n :=
  if h : b = a then Sum.inr j else Sum.inl ⟨b, h⟩

def splitParent (P : ColourPartition) (a : Fin P.size) {n : ℕ} : SplitLabel P a n → Fin P.size
  | .inl b => b.val
  | .inr _ => a

theorem splitParent_label (P : ColourPartition) (a : Fin P.size) {n : ℕ}
    (b : Fin P.size) (j : Fin n) : splitParent P a (splitLabel P a b j) = b := by
  by_cases h : b = a <;> simp [splitLabel, splitParent, h]

variable (P : ColourPartition) (a : Fin P.size) {n : ℕ}
    (α β : ℝ) (w : Fin n → ℝ) (hsum : ∑ i, w i = 1)

def splitIndex : SimpleFunc ℝ (SplitLabel P a n) :=
  combineSimple (splitLabel P a) P.index (weightedIndex α β w hsum)

theorem splitIndex_step : IntervalStep (splitIndex P a α β w hsum) :=
  P.step.combine (weightedIndex_step α β w hsum) (splitLabel P a)

theorem splitIndex_old (b : {b : Fin P.size // b ≠ a}) (t : ℝ) :
    splitIndex P a α β w hsum t = Sum.inl b ↔ P.index t = b.val := by
  change splitLabel P a (P.index t) _ = Sum.inl b ↔ _
  by_cases h : P.index t = a
  · simp [splitLabel, h, Ne.symm b.property]
  · simp [splitLabel, h, Subtype.ext_iff]

theorem splitIndex_child (j : Fin n) (t : ℝ) :
    splitIndex P a α β w hsum t = Sum.inr j ↔
      P.index t = a ∧ weightedIndex α β w hsum t = j := by
  change splitLabel P a (P.index t) _ = Sum.inr j ↔ _
  by_cases h : P.index t = a <;> simp [splitLabel, h]

variable {α β} (hab : α < β) (hw : ∀ i, 0 < w i)
    (hcell : P.cell a ∩ Ioc (0 : ℝ) 1 = Ioc α β)

include hab hw hcell in
theorem splitIndex_child_fiber (j : Fin n) :
    (splitIndex P a α β w hsum ⁻¹' {Sum.inr j}) ∩ Ioc (0 : ℝ) 1 =
      Ioc (weightedCut α β w j.val) (weightedCut α β w (j.val + 1)) := by
  rw [← weightedIndex_fiber hab.le w (fun i => (hw i).le) hsum j, ← hcell]
  ext t
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, splitIndex_child, cell]
  tauto

/-- The new finite label type is encoded by Fin only after the geometric split. -/
def splitEquiv : SplitLabel P a n ≃ Fin (Fintype.card (SplitLabel P a n)) :=
  Fintype.equivFin _

def weightedRefinement : ColourPartition where
  size := Fintype.card (SplitLabel P a n)
  index := (splitIndex P a α β w hsum).map (splitEquiv P a)
  step := (splitIndex_step P a α β w hsum).map _
  interval := by
    intro k
    cases hk : (splitEquiv P a).symm k with
    | inl b =>
      obtain ⟨γ, δ, hγδ, hb⟩ := P.interval b.val
      refine ⟨γ, δ, hγδ, ?_⟩
      rw [← hb]
      ext t
      simp only [SimpleFunc.coe_map, Function.comp_apply, mem_inter_iff,
        mem_preimage, mem_singleton_iff]
      rw [← (splitEquiv P a).apply_symm_apply k]
      rw [Equiv.apply_eq_iff_eq, hk]
      exact and_congr_left (fun _ => splitIndex_old P a α β w hsum b t)
    | inr j =>
      refine ⟨_, _, weightedCut_lt_succ hab w hw j, ?_⟩
      rw [← splitIndex_child_fiber P a w hsum hab hw hcell j]
      ext t
      simp only [SimpleFunc.coe_map, Function.comp_apply, mem_inter_iff,
        mem_preimage, mem_singleton_iff]
      rw [← (splitEquiv P a).apply_symm_apply k]
      rw [Equiv.apply_eq_iff_eq, hk]

/-- The selected old cell is replaced by its weighted children. -/
def weightedSplitRefines : Refinement (weightedRefinement P a w hsum hab hw hcell) P where
  parent k := splitParent P a ((splitEquiv P a).symm k)
  index_eq := by
    intro t _
    change splitParent P a ((splitEquiv P a).symm
      (splitEquiv P a (splitLabel P a (P.index t) (weightedIndex α β w hsum t)))) = _
    rw [Equiv.symm_apply_apply]
    exact splitParent_label P a _ _


/-- The label of a new child in the encoded partition. -/
def weightedChild (j : Fin n) : Fin (weightedRefinement P a w hsum hab hw hcell).size :=
  splitEquiv P a (Sum.inr j)

/-- The label of an unchanged old cell in the encoded partition. -/
def weightedOld (b : {b : Fin P.size // b ≠ a}) :
    Fin (weightedRefinement P a w hsum hab hw hcell).size :=
  splitEquiv P a (Sum.inl b)

theorem weightedRefinement_child_fiber (j : Fin n) :
    (weightedRefinement P a w hsum hab hw hcell).cell (weightedChild P a w hsum hab hw hcell j) ∩
      Ioc (0 : ℝ) 1 = Ioc (weightedCut α β w j.val) (weightedCut α β w (j.val + 1)) := by
  rw [← splitIndex_child_fiber P a w hsum hab hw hcell j]
  ext t
  change (splitEquiv P a ((splitIndex P a α β w hsum) t) = splitEquiv P a (Sum.inr j) ∧ _) ↔ _
  rw [(splitEquiv P a).injective.eq_iff]
  rfl

theorem weightedRefinement_old_fiber (b : {b : Fin P.size // b ≠ a}) :
    (weightedRefinement P a w hsum hab hw hcell).cell (weightedOld P a w hsum hab hw hcell b) ∩
      Ioc (0 : ℝ) 1 = P.cell b.val ∩ Ioc (0 : ℝ) 1 := by
  ext t
  change (splitEquiv P a ((splitIndex P a α β w hsum) t) = splitEquiv P a (Sum.inl b) ∧ _) ↔ _
  rw [(splitEquiv P a).injective.eq_iff, splitIndex_old]
  rfl

theorem weightedSplitRefines_child (j : Fin n) :
    (weightedSplitRefines P a w hsum hab hw hcell).parent (weightedChild P a w hsum hab hw hcell j) = a := by
  change splitParent P a ((splitEquiv P a).symm (splitEquiv P a (Sum.inr j))) = a
  rw [Equiv.symm_apply_apply]
  rfl

theorem weightedSplitRefines_old (b : {b : Fin P.size // b ≠ a}) :
    (weightedSplitRefines P a w hsum hab hw hcell).parent (weightedOld P a w hsum hab hw hcell b) = b.val := by
  change splitParent P a ((splitEquiv P a).symm (splitEquiv P a (Sum.inl b))) = b.val
  rw [Equiv.symm_apply_apply]
  rfl

theorem weightedRefinement_child_measure (j : Fin n) :
    colouringMeasure ((weightedRefinement P a w hsum hab hw hcell).cell
      (weightedChild P a w hsum hab hw hcell j)) =
      ENNReal.ofReal (w j) * colouringMeasure (P.cell a) := by
  rw [colouringMeasure, Measure.restrict_apply
    ((weightedRefinement P a w hsum hab hw hcell).cell_measurable _),
    weightedRefinement_child_fiber, weightedCut_volume,
    Measure.restrict_apply (P.cell_measurable a), hcell, Real.volume_Ioc]
  rw [ENNReal.ofReal_mul (sub_nonneg.mpr hab.le), mul_comm]

theorem weightedRefinement_old_measure (b : {b : Fin P.size // b ≠ a}) :
    colouringMeasure ((weightedRefinement P a w hsum hab hw hcell).cell
      (weightedOld P a w hsum hab hw hcell b)) = colouringMeasure (P.cell b.val) := by
  rw [colouringMeasure, Measure.restrict_apply
    ((weightedRefinement P a w hsum hab hw hcell).cell_measurable _),
    weightedRefinement_old_fiber, Measure.restrict_apply (P.cell_measurable b.val)]

end ColourPartition
end Publication9
