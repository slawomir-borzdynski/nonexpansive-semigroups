module

public import Publication9.Revision20261222.GoelConditions
public import Publication9.Revision20261222.CompactSimplex
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! L₁[0,1] nie ma RNP, bo krzywa t ↦ 1_{(0,t]} nie ma pochodnej w żadnym punkcie [0,1).
Zbiór K z przykładu 4.10 jest więc zwarty w normie, a V(K) = L₁[0,1] nie ma RNP
(Main-2026-12-27.tex, wiersz 675). Nie korzysta to z przykładu Alspacha. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped NNReal ENNReal
namespace Publication9.Revision20261222

/-- Przestrzeń L₁[0,1]. -/
abbrev LOne : Type := Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))

/-- Funkcja charakterystyczna przedziału (a, b] w L₁[0,1]. -/
def intervalIndicator (a b : ℝ) : LOne :=
  indicatorConstLp 1 (measurableSet_Ioc (a := a) (b := b)) (measure_ne_top _ _) (1 : ℝ)

theorem intervalIndicator_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    intervalIndicator a b + intervalIndicator b c = intervalIndicator a c := by
  have hd : Disjoint (Ioc a b) (Ioc b c) := Ioc_disjoint_Ioc_of_le le_rfl
  have h := indicatorConstLp_disjoint_union (p := 1) (measurableSet_Ioc (a := a) (b := b))
    (measurableSet_Ioc (a := b) (b := c)) (measure_ne_top (volume.restrict (Icc (0 : ℝ) 1)) _)
    (measure_ne_top _ _) hd (1 : ℝ)
  unfold intervalIndicator
  rw [← h]
  congr 1
  exact Ioc_union_Ioc_eq_Ioc hab hbc

theorem norm_intervalIndicator {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) :
    ‖intervalIndicator a b‖ = b - a := by
  unfold intervalIndicator
  rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
  have h : (volume.restrict (Icc (0 : ℝ) 1)).real (Ioc a b) = b - a := by
    rw [measureReal_restrict_apply measurableSet_Ioc, inter_eq_left.mpr
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc h0 h1)), Real.volume_real_Ioc_of_le hab]
  rw [h]
  simp

/-- Różnica i suma funkcji charakterystycznych rozłącznych przedziałów mają równe normy. -/
theorem norm_add_le_norm_sub_intervalIndicator (a b c : ℝ) :
    ‖intervalIndicator a b + intervalIndicator b c‖ ≤
      ‖intervalIndicator a b - intervalIndicator b c‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_add (intervalIndicator a b) (intervalIndicator b c),
    Lp.coeFn_sub (intervalIndicator a b) (intervalIndicator b c),
    indicatorConstLp_coeFn (p := 1) (hs := measurableSet_Ioc (a := a) (b := b))
      (hμs := measure_ne_top (volume.restrict (Icc (0 : ℝ) 1)) _) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (p := 1) (hs := measurableSet_Ioc (a := b) (b := c))
      (hμs := measure_ne_top (volume.restrict (Icc (0 : ℝ) 1)) _) (c := (1 : ℝ))]
    with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, Pi.sub_apply]
  change ‖(intervalIndicator a b : ℝ → ℝ) x + (intervalIndicator b c : ℝ → ℝ) x‖ ≤ _
  have h3' : (intervalIndicator a b : ℝ → ℝ) x = (Ioc a b).indicator (fun _ => (1 : ℝ)) x := h3
  have h4' : (intervalIndicator b c : ℝ → ℝ) x = (Ioc b c).indicator (fun _ => (1 : ℝ)) x := h4
  rw [h3', h4']
  by_cases hx : x ∈ Ioc a b
  · have hy : x ∉ Ioc b c := fun h => h.1.not_ge hx.2
    simp [hx, hy]
  · simp [hx]

/-- Krzywa t ↦ 1_{(0,t]}. -/
def indicatorCurve (t : ℝ) : LOne := intervalIndicator 0 t

theorem indicatorCurve_sub {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    indicatorCurve t - indicatorCurve s = intervalIndicator s t := by
  rw [indicatorCurve, indicatorCurve, ← intervalIndicator_add hs hst, add_sub_cancel_left]

theorem lipschitzOnWith_indicatorCurve : LipschitzOnWith 1 indicatorCurve (Icc 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  rw [NNReal.coe_one, one_mul]
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s]
    exact this t ht s hs (le_of_not_ge hst)
  rw [dist_comm, dist_eq_norm, indicatorCurve_sub hs.1 hst, norm_intervalIndicator hs.1 hst ht.2,
    dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]

theorem not_differentiableWithinAt_indicatorCurve {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ¬ DifferentiableWithinAt ℝ indicatorCurve (Icc 0 1) t := by
  refine not_differentiableWithinAt_of_secants (ε := 1 / 2) (by norm_num) fun δ hδ => ?_
  let h := min δ (1 - t)
  have hh : 0 < h := lt_min hδ (sub_pos.mpr ht.2)
  have h1 : t + h ≤ 1 := by linarith [min_le_right δ (1 - t)]
  have h0 := ht.1
  refine ⟨t, ⟨h0, ht.2.le⟩, t + h, ⟨by linarith, h1⟩, t, ⟨h0, ht.2.le⟩, t + h / 2,
    ⟨by linarith, by linarith⟩, le_rfl, le_rfl, by linarith, by linarith, by linarith,
    by linarith [min_le_left δ (1 - t)], ?_⟩
  have e1 : slope indicatorCurve t (t + h) = h⁻¹ • intervalIndicator t (t + h) := by
    rw [slope_def_module, indicatorCurve_sub h0 (by linarith), add_sub_cancel_left]
  have e2 : slope indicatorCurve t (t + h / 2) = (h / 2)⁻¹ • intervalIndicator t (t + h / 2) := by
    rw [slope_def_module, indicatorCurve_sub h0 (by linarith), add_sub_cancel_left]
  have e3 : slope indicatorCurve t (t + h) - slope indicatorCurve t (t + h / 2) =
      -(h⁻¹ • (intervalIndicator t (t + h / 2) - intervalIndicator (t + h / 2) (t + h))) := by
    rw [e1, e2, ← intervalIndicator_add (b := t + h / 2) (by linarith) (by linarith),
      show (h / 2)⁻¹ = h⁻¹ + h⁻¹ by field_simp; norm_num]
    module
  have e4 := norm_add_le_norm_sub_intervalIndicator t (t + h / 2) (t + h)
  rw [intervalIndicator_add (by linarith) (by linarith),
    norm_intervalIndicator h0 (by linarith) h1, add_sub_cancel_left] at e4
  rw [e3, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg hh.le]
  have e5 : 1 ≤ h⁻¹ * ‖intervalIndicator t (t + h / 2) - intervalIndicator (t + h / 2) (t + h)‖ := by
    rw [inv_mul_eq_div, one_le_div hh]
    exact e4
  linarith

/-- L₁[0,1] nie ma RNP. -/
theorem not_hasRNP_lOne : ¬ HasRNP LOne := by
  intro h
  have : CompleteSpace (differenceSpan (univ : Set LOne)) :=
    (isClosed_differenceSpan _).completeSpace_coe
  have h1 := ((goel_conditions_tfae univ_nonempty isClosed_univ convex_univ).out 1 4).mp
    (hasRNP_submodule h (differenceSpan (univ : Set LOne)))
  refine (h1 1 indicatorCurve lipschitzOnWith_indicatorCurve (mapsTo_univ _ _)).ne'
    (measure_mono_null (t := {1}) ?_ (by simp))
  rintro t ⟨ht, hd⟩
  by_contra hne
  exact not_differentiableWithinAt_indicatorCurve ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩ hd

theorem hasRNP_of_eq_top {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {E : Submodule ℝ Z} (hE : E = ⊤) (h : HasRNP E) : HasRNP Z := by
  have : CompleteSpace E := by
    have hc : IsClosed (E : Set Z) := by
      rw [hE]
      exact isClosed_univ
    exact hc.completeSpace_coe
  refine hasRNP_of_bounded_below h ((ContinuousLinearMap.id ℝ Z).codRestrict _ fun z => by
    rw [hE]
    exact Submodule.mem_top) (c := 1) one_pos fun y => ?_
  rw [one_mul]
  exact le_rfl

/-- Wiersz 675: V(K) może nie mieć RNP nawet dla K zwartego w normie, jak w przykładzie 4.10. -/
theorem exists_isCompact_not_rnp_differenceSpan :
    ∃ u : ℕ → LOne, Tendsto u atTop (𝓝 0) ∧
      (Submodule.span ℝ (range u)).topologicalClosure = ⊤ ∧ Metric.diam (nullSimplex u) ≤ 1 ∧
      IsCompact (nullSimplex u) ∧ Convex ℝ (nullSimplex u) ∧ HasNormalStructure (nullSimplex u) ∧
      differenceSpan (nullSimplex u) = ⊤ ∧ ¬ HasRNP (differenceSpan (nullSimplex u)) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  obtain ⟨u, h0, hu, hd⟩ := exists_null_sequence_dense_span LOne
  have ht := differenceSpan_nullSimplex_eq_top hd
  exact ⟨u, h0, hd, diam_nullSimplex_le hu, isCompact_nullSimplex h0, convex_nullSimplex u,
    hasNormalStructure_of_isCompact (isCompact_nullSimplex h0), ht,
    fun h => not_hasRNP_lOne (hasRNP_of_eq_top ht h)⟩

end Publication9.Revision20261222
