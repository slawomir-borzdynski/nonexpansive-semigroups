module

public import Publication9.ConvexBushRefinement
public import Publication9.PiecewiseAffineStability
public import Publication9.IntervalVariation

/-! Actual primitives of finite interval step functions. The variation lower
bound is proved using their cells, without differentiability or the RNP. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
namespace Publication9
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

def stepPrimitive (f : SimpleFunc ℝ X) (t : ℝ) : X := ∫ s in (0 : ℝ)..t, f s

omit [CompleteSpace X] in
theorem stepPrimitive_increment (f : SimpleFunc ℝ X) (a b : ℝ) :
    stepPrimitive f b - stepPrimitive f a = ∫ s in a..b, f s := by
  apply intervalIntegral.integral_interval_sub_left
  · exact ⟨f.integrable_of_isFiniteMeasure, f.integrable_of_isFiniteMeasure⟩
  · exact ⟨f.integrable_of_isFiniteMeasure, f.integrable_of_isFiniteMeasure⟩

omit [CompleteSpace X] in
theorem stepPrimitive_lipschitz (f : SimpleFunc ℝ X) (M : ℝ≥0)
    (hM : ∀ t, ‖f t‖ ≤ M) : LipschitzWith M (stepPrimitive f) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm, stepPrimitive_increment]
  simpa only [Real.dist_eq, abs_sub_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := a) (fun t _ => hM t)

theorem stepPrimitive_cell_increment (P : ColourPartition) (g : Fin P.size → X)
    (i : Fin P.size) {a b s t : ℝ} (_hab : a < b)
    (hcell : P.cell i ∩ Ioc (0 : ℝ) 1 = Ioc a b)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    stepPrimitive (P.index.map g) t - stepPrimitive (P.index.map g) s = (t - s) • g i := by
  rw [stepPrimitive_increment, intervalIntegral.integral_of_le hst]
  calc
    _ = ∫ _ in Ioc s t, g i := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      have hu' : u ∈ P.cell i ∩ Ioc (0 : ℝ) 1 := by
        rw [hcell]
        exact ⟨hs.1.trans_lt hu.1, hu.2.trans ht.2⟩
      exact congrArg g hu'.1
    _ = _ := by
      rw [setIntegral_const, measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]

/-- Primitives of interval-cell assignments really are piecewise affine on [0,1]. -/
theorem stepPrimitive_isPiecewiseAffine (P : ColourPartition) (g : Fin P.size → X) :
    IsPiecewiseAffineUnitCurve (fun t : Icc (0 : ℝ) 1 => stepPrimitive (P.index.map g) t) := by
  refine ⟨P, fun i => ?_⟩
  obtain ⟨a, b, hab, hcell⟩ := P.interval i
  refine ⟨a, b, g i, stepPrimitive (P.index.map g) a - a • g i, hab, hcell, ?_⟩
  intro t ht
  have h := stepPrimitive_cell_increment P g i hab hcell ⟨le_rfl, hab.le⟩ ht ht.1
  rw [sub_smul] at h
  calc
    _ = (stepPrimitive (P.index.map g) t - stepPrimitive (P.index.map g) a) +
        stepPrimitive (P.index.map g) a := (sub_add_cancel _ _).symm
    _ = _ := by rw [h]; abel

/-- A finite step density gives a variation lower bound equal to its L¹ norm. -/
theorem stepPrimitive_variation_lower (P : ColourPartition) (g : Fin P.size → X) :
    ENNReal.ofReal (∫ t, ‖g (P.index t)‖ ∂colouringMeasure) ≤
      eVariationOn (stepPrimitive (P.index.map g)) (Icc (0 : ℝ) 1) := by
  classical
  choose a b hab hcell using P.interval
  have hinc (i : Fin P.size) := stepPrimitive_cell_increment P g i (hab i) (hcell i)
    (show a i ∈ Icc (a i) (b i) from ⟨le_rfl, (hab i).le⟩)
    (show b i ∈ Icc (a i) (b i) from ⟨(hab i).le, le_rfl⟩) (hab i).le
  have hm (i : Fin P.size) : colouringMeasure.real (P.cell i) = b i - a i := by
    rw [measureReal_def, colouringMeasure, Measure.restrict_apply (P.cell_measurable i),
      ColourPartition.cell, hcell i, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hab i).le)]
  have hsum : (∫ t, ‖g (P.index t)‖ ∂colouringMeasure) =
      ∑ i, ‖stepPrimitive (P.index.map g) (b i) - stepPrimitive (P.index.map g) (a i)‖ := by
    rw [P.integral_index (fun i => ‖g i‖)]
    apply Finset.sum_congr rfl
    intro i _
    rw [hinc i, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hab i).le), hm i]
  rw [hsum]
  apply ofReal_sum_norm_disjoint_Ioc_le_variation
    (stepPrimitive (P.index.map g)) Finset.univ a b 0 1
  · exact fun i _ => hab i
  · exact fun i _ => P.interval_bounds i (hab i) (hcell i)
  · intro i _ j _ hij
    rw [← hcell i, ← hcell j]
    exact (P.cells_disjoint hij).mono inter_subset_left inter_subset_left

/-- Positive separation of all slopes forces large real variation of the
actual primitive, even in a Banach space without RNP. -/
theorem stepPrimitive_realVariation_ge (P : ColourPartition) (g : Fin P.size → X)
    (M : ℝ≥0) (hM : ∀ i, ‖g i‖ ≤ M) {ε : ℝ} (hε : 0 ≤ ε)
    (hsep : ∀ i, ε ≤ ‖g i‖) :
    ε ≤ unitIntervalVariation
      (fun t : Icc (0 : ℝ) 1 => stepPrimitive (P.index.map g) t) := by
  have hlip := stepPrimitive_lipschitz (P.index.map g) M (fun t => hM (P.index t))
  have hfinite := boundedVariationOn_lipschitz_unit hlip.lipschitzOnWith
  have hi : ε ≤ ∫ t, ‖g (P.index t)‖ ∂colouringMeasure := by
    have hint : Integrable (fun t => ‖g (P.index t)‖) colouringMeasure :=
      (P.index.map g).integrable_of_isFiniteMeasure.norm
    simpa using integral_mono (integrable_const ε) hint (fun t => hsep (P.index t))
  have hv := (ENNReal.ofReal_le_ofReal hi).trans (stepPrimitive_variation_lower P g)
  simpa only [unitIntervalVariation, eVariationOn_restrict_unit,
    ENNReal.toReal_ofReal hε] using ENNReal.toReal_mono hfinite hv

end Publication9
