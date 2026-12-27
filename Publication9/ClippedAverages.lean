module
public import Publication9.SimultaneousAverages
public import Publication9.PredictionWeights

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators ENNReal
namespace Publication9
namespace ColourPartition

/-- Coarse restriction selects a child's parent even after a further measurable cut. -/
theorem Refinement.restrict_inter_cell_measure {Q P : ColourPartition} (R : Refinement Q P)
    (i : Fin P.size) (s : Set ℝ) (k : Fin Q.size) :
    (colouringMeasure.restrict (P.cell i ∩ s)) (Q.cell k) =
      if R.parent k = i then colouringMeasure (Q.cell k ∩ s) else 0 := by
  rw [Measure.restrict_apply (Q.cell_measurable k)]
  have hun : ∀ᵐ t ∂colouringMeasure, t ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  by_cases h : R.parent k = i
  · simp only [h, ite_true]
    apply measure_congr
    filter_upwards [hun] with t ht
    change (Q.index t = k ∧ P.index t = i ∧ t ∈ s) ↔ (Q.index t = k ∧ t ∈ s)
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · rintro ⟨hk, hs⟩
      exact ⟨hk, (R.index_eq t ht).symm.trans ((congrArg R.parent hk).trans h), hs⟩
  · simp only [h, ite_false]
    have he : Q.cell k ∩ (P.cell i ∩ s) =ᵐ[colouringMeasure] (∅ : Set ℝ) := by
      filter_upwards [hun] with t ht
      change (Q.index t = k ∧ P.index t = i ∧ t ∈ s) ↔ False
      constructor
      · rintro ⟨hk, hi, _⟩
        exact h ((congrArg R.parent hk).symm.trans ((R.index_eq t ht).trans hi))
      · exact False.elim
    rw [measure_congr he, measure_empty]

namespace WeightedSubdivision
variable {P : ColourPartition} (D : WeightedSubdivision P)

/-- The portion of a child's mass exposed by the switch, relative to its coarse cell. -/
def cutWeight (i : Fin P.size) (t : ℝ) (j : Fin (D.count i)) : ℝ :=
  colouringMeasure.real (D.partition.cell (D.child i j) ∩ Ioc 0 t) /
    colouringMeasure.real (P.cell i)

theorem cell_real_pos (i : Fin P.size) : 0 < colouringMeasure.real (P.cell i) :=
  lt_of_le_of_ne measureReal_nonneg (Ne.symm ((measureReal_ne_zero_iff).mpr (ne_of_gt (P.cell_measure_pos i))))

theorem cutWeight_nonneg (i : Fin P.size) (t : ℝ) (j : Fin (D.count i)) :
    0 ≤ D.cutWeight i t j := div_nonneg measureReal_nonneg measureReal_nonneg

theorem cutWeight_le (i : Fin P.size) (t : ℝ) (j : Fin (D.count i)) :
    D.cutWeight i t j ≤ D.weights i j := by
  apply (div_le_iff₀ (cell_real_pos (P := P) i)).mpr
  calc
    _ ≤ colouringMeasure.real (D.partition.cell (D.child i j)) := measureReal_mono inter_subset_left
    _ = _ := by
      have hm := congrArg ENNReal.toReal (D.child_measure i j)
      simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (D.pos i j).le] using hm

def cutWeights (i : Fin P.size) (t : ℝ) : PredictionWeights (D.count i) :=
  ⟨D.cutWeight i t, fun j => D.cutWeight_nonneg i t j,
    (Finset.sum_le_sum (fun j _ => D.cutWeight_le i t j)).trans_eq (D.sum i)⟩

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem integral_cell_inter_values (v : D.Label → X) (i : Fin P.size) (s : Set ℝ) :
    (∫ t in P.cell i ∩ s, D.values v (D.partition.index t) ∂colouringMeasure) =
      ∑ j, colouringMeasure.real (D.partition.cell (D.child i j) ∩ s) • v ⟨i, j⟩ := by
  rw [D.partition.integral_index_measure]
  let f : Fin D.partition.size → X := fun k =>
    (colouringMeasure.restrict (P.cell i ∩ s)).real (D.partition.cell k) • D.values v k
  change (∑ k, f k) = _
  calc
    _ = ∑ b : D.Label, f (D.labelEquiv b) := (D.labelEquiv.sum_comp f).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      have hm (a : Fin P.size) (j : Fin (D.count a)) :
          (colouringMeasure.restrict (P.cell i ∩ s)) (D.partition.cell (D.labelEquiv ⟨a, j⟩)) =
            if a = i then colouringMeasure (D.partition.cell (D.labelEquiv ⟨a, j⟩) ∩ s) else 0 := by
        have h := D.refinement.restrict_inter_cell_measure i s (D.child a j)
        rw [D.child_parent] at h
        simpa only [child] using h
      dsimp only [f]
      simp only [measureReal_def, hm,
        values, Equiv.symm_apply_apply, apply_ite ENNReal.toReal, ENNReal.toReal_zero,
        ite_smul, zero_smul]
      rw [Finset.sum_eq_single i]
      · simp only [ite_true, child]
      · intro a _ hne
        simp only [hne, ite_false, Finset.sum_const_zero]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))

/-- Summing the clipped children recovers the clipped coarse-cell mass. -/
theorem clipped_mass_sum (i : Fin P.size) (s : Set ℝ) :
    ∑ j, colouringMeasure.real (D.partition.cell (D.child i j) ∩ s) =
      colouringMeasure.real (P.cell i ∩ s) := by
  have h := D.integral_cell_inter_values (fun _ => (1 : ℝ)) i s
  simpa [values] using h.symm

theorem cutWeight_sum (i : Fin P.size) (t : ℝ) :
    ∑ j, D.cutWeight i t j =
      colouringMeasure.real (P.cell i ∩ Ioc 0 t) / colouringMeasure.real (P.cell i) := by
  unfold cutWeight
  rw [← Finset.sum_div, D.clipped_mass_sum]

/-- Splitting the coarse integral at the switch parameter. -/
theorem integral_cell_switch (v : D.Label → X) (z : Fin P.size → X) (i : Fin P.size) (t : ℝ) :
    (∫ s in P.cell i, switchSimple t (D.partition.index.map (D.values v)) (P.index.map z) s
      ∂colouringMeasure) =
      (∑ j, colouringMeasure.real (D.partition.cell (D.child i j) ∩ Ioc 0 t) • v ⟨i, j⟩) +
        colouringMeasure.real (P.cell i \ Ioc 0 t) • z i := by
  let f := switchSimple t (D.partition.index.map (D.values v)) (P.index.map z)
  have hs := integral_inter_add_sdiff (μ := colouringMeasure) (s := P.cell i) (t := Ioc (0 : ℝ) t) measurableSet_Ioc
    f.integrable_of_isFiniteMeasure.integrableOn
  change (∫ s in P.cell i, f s ∂colouringMeasure) = _
  rw [← hs]
  have hfirst : (∫ s in P.cell i ∩ Ioc 0 t, f s ∂colouringMeasure) =
      ∫ s in P.cell i ∩ Ioc 0 t, D.values v (D.partition.index s) ∂colouringMeasure := by
    apply setIntegral_congr_fun ((P.cell_measurable i).inter measurableSet_Ioc)
    intro s hs
    simp only [f, switchSimple, SimpleFunc.piecewise_apply, hs.2, ite_true, SimpleFunc.map_apply]
  have hsecond : (∫ s in P.cell i \ Ioc 0 t, f s ∂colouringMeasure) =
      colouringMeasure.real (P.cell i \ Ioc 0 t) • z i := by
    calc
      _ = ∫ _ in P.cell i \ Ioc 0 t, z i ∂colouringMeasure := by
        apply setIntegral_congr_fun ((P.cell_measurable i).diff measurableSet_Ioc)
        intro s hs
        simp only [f, switchSimple, SimpleFunc.piecewise_apply, hs.2, ite_false,
          SimpleFunc.map_apply, show P.index s = i from hs.1]
      _ = _ := by simp only [setIntegral_const]
  rw [hfirst, hsecond, D.integral_cell_inter_values]

/-- The average of a switch is precisely the previously defined prediction colour. -/
theorem average_cell_switch (v : D.Label → X) (z : Fin P.size → X) (i : Fin P.size) (t : ℝ) :
    (⨍ s in P.cell i, switchSimple t (D.partition.index.map (D.values v)) (P.index.map z) s
      ∂colouringMeasure) = predictionColour (D.cutWeights i t) (fun j => v ⟨i, j⟩) (z i) := by
  have hden := cell_real_pos (P := P) i
  have hmass := measureReal_inter_add_sdiff (μ := colouringMeasure) (s := P.cell i)
    (t := Ioc 0 t) measurableSet_Ioc
  have hrest : (colouringMeasure.real (P.cell i))⁻¹ * colouringMeasure.real (P.cell i \ Ioc 0 t) =
      1 - ∑ j, D.cutWeight i t j := by
    rw [D.cutWeight_sum]
    field_simp [ne_of_gt hden]
    linarith
  rw [setAverage_eq, D.integral_cell_switch, smul_add, Finset.smul_sum]
  change _ = (1 - ∑ j, D.cutWeight i t j) • z i + ∑ j, D.cutWeight i t j • v ⟨i, j⟩
  rw [add_comm]
  congr 1
  · rw [smul_smul, hrest]
  · apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul]
    congr 1
    exact (div_eq_inv_mul _ _).symm

end WeightedSubdivision
end ColourPartition
end Publication9
