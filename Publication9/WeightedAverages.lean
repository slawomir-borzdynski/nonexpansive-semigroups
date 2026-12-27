module
public import Publication9.WeightedRefinement

/-! Averaging a colouring after a single weighted cell subdivision. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators ENNReal
namespace Publication9
namespace ColourPartition

/-- Restricting to a coarse cell selects exactly its children, modulo the colouring interval. -/
theorem Refinement.restrict_cell_measure {Q P : ColourPartition} (R : Refinement Q P)
    (i : Fin P.size) (k : Fin Q.size) :
    (colouringMeasure.restrict (P.cell i)) (Q.cell k) =
      if R.parent k = i then colouringMeasure (Q.cell k) else 0 := by
  rw [Measure.restrict_apply (Q.cell_measurable k)]
  have hun : ∀ᵐ t ∂colouringMeasure, t ∈ Ioc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  by_cases h : R.parent k = i
  · simp only [h, ite_true]
    apply measure_congr
    filter_upwards [hun] with t ht
    change (Q.index t = k ∧ P.index t = i) ↔ Q.index t = k
    constructor
    · exact And.left
    · intro hk
      exact ⟨hk, (R.index_eq t ht).symm.trans ((congrArg R.parent hk).trans h)⟩
  · simp only [h, ite_false]
    have he : Q.cell k ∩ P.cell i =ᵐ[colouringMeasure] (∅ : Set ℝ) := by
      filter_upwards [hun] with t ht
      change (Q.index t = k ∧ P.index t = i) ↔ False
      constructor
      · rintro ⟨hk, hi⟩
        exact h ((congrArg R.parent hk).symm.trans ((R.index_eq t ht).trans hi))
      · exact False.elim
    rw [measure_congr he, measure_empty]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Finite vector-valued integration of cell constants, for any finite measure. -/
theorem integral_index_measure (Q : ColourPartition) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (v : Fin Q.size → X) :
    (∫ t, v (Q.index t) ∂μ) = ∑ k, μ.real (Q.cell k) • v k := by
  have hf : Integrable (fun t => v (Q.index t)) μ :=
    (Q.index.map v).integrable_of_isFiniteMeasure
  have hs := integral_iUnion_fintype (μ := μ) Q.cell_measurable Q.cells_disjoint
    (fun _ => hf.integrableOn)
  rw [Q.cells_cover, setIntegral_univ] at hs
  rw [hs]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = ∫ _ in Q.cell k, v k ∂μ := by
      apply setIntegral_congr_fun (Q.cell_measurable k)
      intro t ht
      exact congrArg v ht
    _ = _ := by simp only [setIntegral_const]

/-- The coarse-cell integral sums the masses and values of exactly its children. -/
theorem Refinement.integral_index_on {Q P : ColourPartition} (R : Refinement Q P)
    (i : Fin P.size) (v : Fin Q.size → X) :
    (∫ t in P.cell i, v (Q.index t) ∂colouringMeasure) =
      ∑ k, if R.parent k = i then colouringMeasure.real (Q.cell k) • v k else 0 := by
  rw [Q.integral_index_measure]
  apply Finset.sum_congr rfl
  intro k _
  rw [measureReal_def, R.restrict_cell_measure]
  by_cases h : R.parent k = i <;> simp [h, measureReal_def]

variable (P : ColourPartition) (a : Fin P.size) {n : ℕ} {α β : ℝ}
    (w : Fin n → ℝ) (hsum : ∑ j, w j = 1) (hab : α < β)
    (hw : ∀ j, 0 < w j) (hcell : P.cell a ∩ Ioc (0 : ℝ) 1 = Ioc α β)

/-- Transfer a value on each geometric label to the Fin-encoded partition. -/
def splitValues (v : SplitLabel P a n → X) :
    Fin (weightedRefinement P a w hsum hab hw hcell).size → X :=
  fun k => v ((splitEquiv P a).symm k)

theorem integral_weightedRefinement_active (v : SplitLabel P a n → X) :
    (∫ t in P.cell a, splitValues P a w hsum hab hw hcell v
      ((weightedRefinement P a w hsum hab hw hcell).index t) ∂colouringMeasure) =
      colouringMeasure.real (P.cell a) • ∑ j, w j • v (Sum.inr j) := by
  rw [(weightedSplitRefines P a w hsum hab hw hcell).integral_index_on]
  let f : Fin (weightedRefinement P a w hsum hab hw hcell).size → X := fun k =>
    if (weightedSplitRefines P a w hsum hab hw hcell).parent k = a then
      colouringMeasure.real ((weightedRefinement P a w hsum hab hw hcell).cell k) •
        splitValues P a w hsum hab hw hcell v k else 0
  change (∑ k, f k) = _
  calc
    _ = ∑ l : SplitLabel P a n, f (splitEquiv P a l) :=
      ((splitEquiv P a (n := n)).sum_comp f).symm
    _ = _ := by
      rw [Fintype.sum_sum_type]
      dsimp only [f]
      have hold (b : {b : Fin P.size // b ≠ a}) :
          (weightedSplitRefines P a w hsum hab hw hcell).parent (splitEquiv P a (Sum.inl b)) = b.val :=
        weightedSplitRefines_old P a w hsum hab hw hcell b
      have hchild (j : Fin n) :
          (weightedSplitRefines P a w hsum hab hw hcell).parent (splitEquiv P a (Sum.inr j)) = a :=
        weightedSplitRefines_child P a w hsum hab hw hcell j
      have hne (b : {b : Fin P.size // b ≠ a}) : b.val ≠ a := b.property
      simp only [hold, hne, ite_false, Finset.sum_const_zero, zero_add,
        hchild, ite_true, splitValues, Equiv.symm_apply_apply]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_smul]
      congr 1
      have hm := congrArg ENNReal.toReal
        (weightedRefinement_child_measure P a w hsum hab hw hcell j)
      simpa only [weightedChild, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw j).le,
        measureReal_def, mul_comm] using hm

theorem average_weightedRefinement_active (v : SplitLabel P a n → X) :
    (⨍ t in P.cell a, splitValues P a w hsum hab hw hcell v
      ((weightedRefinement P a w hsum hab hw hcell).index t) ∂colouringMeasure) =
      ∑ j, w j • v (Sum.inr j) := by
  rw [setAverage_eq, integral_weightedRefinement_active P a w hsum hab hw hcell,
    smul_smul, inv_mul_cancel₀, one_smul]
  exact (measureReal_ne_zero_iff).mpr (ne_of_gt (P.cell_measure_pos a))

theorem average_weightedRefinement_old (v : SplitLabel P a n → X)
    (b : {b : Fin P.size // b ≠ a}) :
    (⨍ t in P.cell b.val, splitValues P a w hsum hab hw hcell v
      ((weightedRefinement P a w hsum hab hw hcell).index t) ∂colouringMeasure) = v (Sum.inl b) := by
  calc
    _ = ⨍ _ in P.cell b.val, v (Sum.inl b) ∂colouringMeasure := by
      apply setAverage_congr_fun (P.cell_measurable b.val)
      apply Eventually.of_forall
      intro t ht
      change v ((splitEquiv P a).symm (splitEquiv P a (splitIndex P a α β w hsum t))) = _
      rw [Equiv.symm_apply_apply, (splitIndex_old P a α β w hsum b t).mpr ht]
    _ = _ := setAverage_const (ne_of_gt (P.cell_measure_pos b.val)) (measure_ne_top _ _) _

/-- Coarse values after replacing the active value by the mean of its children. -/
def weightedMeans (v : SplitLabel P a n → X) (i : Fin P.size) : X :=
  if h : i = a then ∑ j, w j • v (Sum.inr j) else v (Sum.inl ⟨i, h⟩)

/-- The complete simple-function identity, with arbitrary vector values on fine cells. -/
theorem averageSimple_weightedRefinement (v : SplitLabel P a n → X) :
    P.averageSimple ((weightedRefinement P a w hsum hab hw hcell).index.map
      (splitValues P a w hsum hab hw hcell v)) =
      P.index.map (weightedMeans P a w v) := by
  ext t
  change (⨍ s in P.cell (P.index t), splitValues P a w hsum hab hw hcell v
    ((weightedRefinement P a w hsum hab hw hcell).index s) ∂colouringMeasure) = _
  by_cases h : P.index t = a
  · change _ = weightedMeans P a w v (P.index t)
    simp only [weightedMeans, h, dite_true]
    exact average_weightedRefinement_active P a w hsum hab hw hcell v
  · change _ = weightedMeans P a w v (P.index t)
    simp only [weightedMeans, h, dite_false]
    exact average_weightedRefinement_old P a w hsum hab hw hcell v ⟨P.index t, h⟩

end ColourPartition
end Publication9
