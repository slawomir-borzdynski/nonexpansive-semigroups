module

public import Publication9.Basic

/-! Dyadic slopes and their convergence from the integral representation.
Lebesgue differentiation supplies pointwise convergence, followed by dominated
convergence using the common Lipschitz bound. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace Publication9

def dyadicLeft (n : ℕ) (t : ℝ) : ℝ := (⌊t * (2 : ℝ) ^ n⌋ : ℝ) / 2 ^ n

def dyadicRight (n : ℕ) (t : ℝ) : ℝ := dyadicLeft n t + (2 : ℝ)⁻¹ ^ n

theorem dyadic_cell_bounds (n : ℕ) (t : ℝ) :
    dyadicLeft n t ≤ t ∧ t < dyadicRight n t := by
  have hd : 0 < (2 : ℝ) ^ n := by positivity
  have hi : (2 : ℝ)⁻¹ ^ n = 1 / (2 : ℝ) ^ n := by rw [inv_pow, one_div]
  constructor
  · exact (div_le_iff₀ hd).mpr (Int.floor_le _)
  · rw [dyadicRight, dyadicLeft, hi, ← add_div, lt_div_iff₀ hd]
    exact Int.lt_floor_add_one _

theorem dyadic_cell_in_unit (n : ℕ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    dyadicLeft n t ∈ Icc (0 : ℝ) 1 ∧ dyadicRight n t ∈ Icc (0 : ℝ) 1 := by
  have hd : 0 < (2 : ℝ) ^ n := by positivity
  have hf : 0 ≤ (⌊t * (2 : ℝ) ^ n⌋ : ℝ) := by
    exact_mod_cast (Int.floor_nonneg.mpr (mul_nonneg ht.1 hd.le))
  have hk : ⌊t * (2 : ℝ) ^ n⌋ < (2 : ℤ) ^ n := by
    rw [Int.floor_lt]
    push_cast
    exact mul_lt_of_lt_one_left hd ht.2
  have hk' : (⌊t * (2 : ℝ) ^ n⌋ : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Int.add_one_le_iff.mpr hk)
  have hlo : 0 ≤ dyadicLeft n t := div_nonneg hf hd.le
  have hhi : dyadicRight n t ≤ 1 := by
    rw [dyadicRight, dyadicLeft, inv_pow, ← one_div, ← add_div, div_le_iff₀ hd]
    simpa using hk'
  have hab : dyadicLeft n t ≤ dyadicRight n t := by
    dsimp [dyadicRight]
    exact le_add_of_nonneg_right (by positivity)
  exact ⟨⟨hlo, hab.trans hhi⟩, ⟨hlo.trans hab, hhi⟩⟩

variable {X : Type} [NormedAddCommGroup X]

/-- Globally continuous constant extension of the curve. -/
def clampCurve (γ : ℝ → X) (t : ℝ) : X := γ (projIcc 0 1 zero_le_one t)

theorem clampCurve_lipschitz {γ : ℝ → X} {M : ℝ≥0}
    (hγ : LipschitzOnWith M γ (Icc 0 1)) : LipschitzWith M (clampCurve γ) := by
  unfold clampCurve
  simpa only [mul_one, Function.comp_def, Set.domRestrict_apply] using
    hγ.to_restrict.comp (LipschitzWith.projIcc zero_le_one)

variable [NormedSpace ℝ X]

/-- The slope on each half-open dyadic cell, with constant extension at the boundary. -/
def dyadicSlope (γ : ℝ → X) (n : ℕ) (t : ℝ) : X :=
  (2 : ℝ) ^ n • (clampCurve γ (dyadicRight n t) - clampCurve γ (dyadicLeft n t))

theorem dyadicSlope_stronglyMeasurable {γ : ℝ → X} {M : ℝ≥0}
    (hγ : LipschitzOnWith M γ (Icc 0 1)) (n : ℕ) :
    StronglyMeasurable (dyadicSlope γ n) := by
  have hl : Measurable (dyadicLeft n) := by
    unfold dyadicLeft
    fun_prop
  have hr : Measurable (dyadicRight n) := hl.add_const _
  have hc := (clampCurve_lipschitz hγ).continuous.stronglyMeasurable
  exact ((hc.comp_measurable hr).sub (hc.comp_measurable hl)).const_smul _

theorem dyadicSlope_norm_le {γ : ℝ → X} {M : ℝ≥0}
    (hγ : LipschitzOnWith M γ (Icc 0 1)) (n : ℕ) (t : ℝ) :
    ‖dyadicSlope γ n t‖ ≤ M := by
  have h := (clampCurve_lipschitz hγ).dist_le_mul (dyadicRight n t) (dyadicLeft n t)
  rw [dist_eq_norm, Real.dist_eq, dyadicRight, add_sub_cancel_left,
    abs_of_nonneg (by positivity)] at h
  rw [dyadicSlope, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (2 : ℝ) ^ n * (M * (2 : ℝ)⁻¹ ^ n) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = M := by rw [inv_pow]; field_simp

theorem dyadicSlope_integrable {γ : ℝ → X} {M : ℝ≥0}
    (hγ : LipschitzOnWith M γ (Icc 0 1)) (n : ℕ) :
    Integrable (dyadicSlope γ n) (volume.restrict (Ico (0 : ℝ) 1)) :=
  (integrable_const (M : ℝ)).mono'
    (dyadicSlope_stronglyMeasurable hγ n).aestronglyMeasurable
    (Eventually.of_forall (dyadicSlope_norm_le hγ n))

theorem dyadicSlope_eq_increment (γ : ℝ → X) (n : ℕ) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    dyadicSlope γ n t = (2 : ℝ) ^ n •
      (γ (dyadicRight n t) - γ (dyadicLeft n t)) := by
  obtain ⟨ha, hb⟩ := dyadic_cell_in_unit n ht
  simp only [dyadicSlope, clampCurve, projIcc_of_mem zero_le_one ha,
    projIcc_of_mem zero_le_one hb]

theorem dyadicSlope_eq_average {γ g : ℝ → X}
    (hrep : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      γ b - γ a = ∫ s in Ioc a b, g s)
    (n : ℕ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    dyadicSlope γ n t = ⨍ s in Icc (dyadicLeft n t) (dyadicRight n t), g s := by
  obtain ⟨ha, hb⟩ := dyadic_cell_in_unit n ht
  have hab := (dyadic_cell_bounds n t).1.trans (dyadic_cell_bounds n t).2.le
  rw [dyadicSlope_eq_increment γ n ht, hrep _ _ ha hb hab, average_eq, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc,
    dyadicRight, add_sub_cancel_left, ENNReal.toReal_ofReal (by positivity),
    inv_pow, inv_inv, integral_Icc_eq_integral_Ioc]

end Publication9
