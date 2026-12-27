module

public import Publication9.Revision20261222.ExampleShift
public import Publication9.Revision20261222.ExampleXUnits
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Krzywa w sympleksie H₀, która obala warunek (d) z twierdzenia 1.1 w pracy Goela.
Odpowiada akapitowi po przykładzie 4.11 w redakcji Main.tex z 24 XII 2026.
Migawka Main-2026-12-22.tex nie zawiera tego fragmentu.
Współrzędne c₀ numerujemy od zera, więc współrzędna j krzywej to dist(t, 2^{-j-1}ℤ). -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ZeroAtInfty NNReal
namespace Publication9.Revision20261222

/-- Siatka 2⁻ᵏℤ. -/
def dyadicGrid (k : ℕ) : Set ℝ := range fun m : ℤ => (m : ℝ) / 2 ^ k

/-- Funkcja γₖ(t) = dist(t, 2⁻ᵏℤ). -/
def dyadicDist (k : ℕ) (t : ℝ) : ℝ := Metric.infDist t (dyadicGrid k)

theorem dyadicDist_nonneg (k : ℕ) (t : ℝ) : 0 ≤ dyadicDist k t := Metric.infDist_nonneg

theorem dyadicDist_lipschitz (k : ℕ) : LipschitzWith 1 (dyadicDist k) :=
  Metric.lipschitz_infDist_pt _

/-- Punkt siatki odległy od t o co najwyżej pół kroku jest najbliższy. -/
theorem dyadicDist_eq {k : ℕ} {t : ℝ} {m : ℤ} (h : |t - m / 2 ^ k| ≤ 1 / 2 ^ (k + 1)) :
    dyadicDist k t = |t - m / 2 ^ k| := by
  refine le_antisymm (Metric.infDist_le_dist_of_mem ⟨m, rfl⟩)
    ((Metric.le_infDist (range_nonempty _)).mpr ?_)
  rintro _ ⟨n, rfl⟩
  rcases eq_or_ne n m with rfl | hn
  · exact le_rfl
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have h1 : (1 : ℝ) ≤ |(m : ℝ) - n| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn.symm)
  have h2 : 1 / 2 ^ k ≤ |(m : ℝ) / 2 ^ k - n / 2 ^ k| := by
    rw [← sub_div, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right h1 hp.le
  have h3 := abs_sub_le ((m : ℝ) / 2 ^ k) t (n / 2 ^ k)
  rw [abs_sub_comm ((m : ℝ) / 2 ^ k) t] at h3
  have h4 : (1 : ℝ) / 2 ^ k = 2 * (1 / 2 ^ (k + 1)) := by
    rw [pow_succ]
    field_simp
  change _ ≤ |t - n / 2 ^ k|
  linarith

theorem exists_dyadic_near (k : ℕ) (t : ℝ) :
    ∃ m : ℤ, |t - m / 2 ^ k| ≤ 1 / 2 ^ (k + 1) := by
  refine ⟨round (2 ^ k * t), ?_⟩
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have he : t - (round (2 ^ k * t) : ℝ) / 2 ^ k =
      (2 ^ k * t - round (2 ^ k * t)) / 2 ^ k := by
    field_simp
  rw [he, abs_div, abs_of_pos hp]
  refine (div_le_div_of_nonneg_right (abs_sub_round _) hp.le).trans_eq ?_
  rw [pow_succ]
  field_simp

/-- Oszacowanie γₖ ≤ 2^{-k-1}. -/
theorem dyadicDist_le (k : ℕ) (t : ℝ) : dyadicDist k t ≤ 1 / 2 ^ (k + 1) := by
  obtain ⟨m, hm⟩ := exists_dyadic_near k t
  exact (dyadicDist_eq hm).trans_le hm

/-- Poza siatką 2^{-k-1}ℤ mamy γₖ′ = ±1. -/
theorem exists_hasDerivAt_dyadicDist {k : ℕ} {t : ℝ} (ht : t ∉ dyadicGrid (k + 1)) :
    ∃ v : ℝ, HasDerivAt (dyadicDist k) v t ∧ |v| = 1 := by
  obtain ⟨m, hm⟩ := exists_dyadic_near k t
  set c : ℝ := m / 2 ^ k with hc
  have hgrid (n : ℤ) : t - c ≠ n / 2 ^ (k + 1) := by
    intro h
    refine ht ⟨2 * m + n, ?_⟩
    rw [eq_add_of_sub_eq h, hc]
    push_cast
    rw [pow_succ]
    field_simp
    ring
  have h0 : t - c ≠ 0 := by simpa using hgrid 0
  have h1 : |t - c| < 1 / 2 ^ (k + 1) := by
    refine lt_of_le_of_ne hm fun h => ?_
    rcases eq_or_eq_neg_of_abs_eq h with h | h
    · exact hgrid 1 (by simpa using h)
    · exact hgrid (-1) (by simpa [neg_div] using h)
  refine ⟨SignType.sign (t - c),
    ((hasDerivAt_abs h0).comp_sub_const t c).congr_of_eventuallyEq ?_, ?_⟩
  · have ho : IsOpen {x : ℝ | |x - c| < 1 / 2 ^ (k + 1)} := isOpen_lt (by fun_prop) (by fun_prop)
    filter_upwards [ho.mem_nhds h1] with x hx
    exact dyadicDist_eq (le_of_lt hx)
  · rcases lt_or_gt_of_ne h0 with h | h
    · simp [sign_neg h]
    · simp [sign_pos h]

theorem sum_dyadicDist_le (s : Finset ℕ) (t : ℝ) :
    ∑ j ∈ s, dyadicDist (j + 1) t ≤ 1 / 2 := by
  calc ∑ j ∈ s, dyadicDist (j + 1) t ≤ ∑ j ∈ s, 1 / 4 * (1 / 2 : ℝ) ^ j :=
        Finset.sum_le_sum fun j _ => (dyadicDist_le _ t).trans_eq (by
          rw [one_div_pow, pow_add, pow_add]
          field_simp
          norm_num)
    _ = 1 / 4 * ∑ j ∈ s, (1 / 2 : ℝ) ^ j := by rw [Finset.mul_sum]
    _ ≤ 1 / 4 * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact (summable_geometric_two.sum_le_tsum s fun _ _ => by positivity).trans_eq
          tsum_geometric_two
    _ = 1 / 2 := by norm_num

/-- Krzywa γ(t) = (dist(t, 2⁻ᵏℤ))ₖ, k ≥ 1. -/
def dyadicCurve (t : ℝ) : C₀(ℕ, ℝ) where
  toFun j := dyadicDist (j + 1) t
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    refine squeeze_zero (fun j => dyadicDist_nonneg _ t) (fun j => dyadicDist_le _ t) ?_
    refine ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 2)).congr fun j => ?_
    exact one_div_pow 2 (j + 2)

/-- Krzywa γ ma stałą Lipschitza jeden. -/
theorem dyadicCurve_lipschitz : LipschitzWith 1 dyadicCurve := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [dist_eq_norm]
  exact cZero_norm_le (by positivity) fun j => (dyadicDist_lipschitz (j + 1)).dist_le_mul s t

/-- Współrzędna w c₀ jako ciągły funkcjonał. -/
def cZeroCoord (k : ℕ) : C₀(ℕ, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => x k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    fun x => (cZero_norm_apply_le x k).trans_eq (one_mul _).symm

/-- H₀ składa się z nieujemnych ciągów o sumie co najwyżej jeden. -/
theorem mem_exampleHZero_iff {v : C₀(ℕ, ℝ)} : v ∈ exampleHZero ↔ (v : ℕ → ℝ) ∈ subWeights :=
  mem_nullSimplex_iff
    (weakTendsto_of_dual fun f => by rw [map_zero]; exact tendsto_dual_cZeroUnit f)
    cZeroCoord (fun n k => cZeroUnit_apply n k) fun _ _ h => DFunLike.ext _ _ h

/-- Krzywa γ przyjmuje wartości w sympleksie H₀. -/
theorem dyadicCurve_mem (t : ℝ) : dyadicCurve t ∈ exampleHZero :=
  mem_exampleHZero_iff.mpr ⟨fun _ => dyadicDist_nonneg _ t, fun s =>
    (sum_dyadicDist_le s t).trans (by norm_num)⟩

/-- Poza liczbami dwójkowymi krzywa γ nie ma pochodnej w normie c₀,
bo wszystkie współrzędne pochodnej miałyby wartość bezwzględną jeden. -/
theorem not_differentiableAt_dyadicCurve {t : ℝ} (ht : ∀ k, t ∉ dyadicGrid k) :
    ¬ DifferentiableAt ℝ dyadicCurve t := by
  intro hd
  have h (j : ℕ) : |deriv dyadicCurve t j| = 1 := by
    obtain ⟨v, hv, hv1⟩ := exists_hasDerivAt_dyadicDist (ht (j + 1 + 1))
    have h1 : HasDerivAt (dyadicDist (j + 1)) (deriv dyadicCurve t j) t :=
      (cZeroCoord j).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
    rwa [h1.unique hv]
  have h2 := (cZero_tendsto (deriv dyadicCurve t)).abs
  simp only [h, abs_zero] at h2
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)

/-- Zbiór punktów różniczkowalności krzywej γ na [0,1] ma miarę zero. -/
theorem volume_differentiable_dyadicCurve :
    volume {t ∈ Icc (0 : ℝ) 1 | DifferentiableWithinAt ℝ dyadicCurve (Icc 0 1) t} = 0 := by
  have hc : (⋃ k, dyadicGrid k).Countable := countable_iUnion fun _ => countable_range _
  refine measure_mono_null ?_ (hc.measure_zero volume)
  rintro t ⟨ht, hd⟩
  by_contra hn
  have hk (k : ℕ) : t ∉ dyadicGrid k := fun h => hn (mem_iUnion.mpr ⟨k, h⟩)
  have h0 : t ≠ 0 := by
    rintro rfl
    exact hk 0 ⟨0, by simp⟩
  have h1 : t ≠ 1 := by
    rintro rfl
    exact hk 0 ⟨1, by simp⟩
  exact not_differentiableAt_dyadicCurve hk
    (hd.differentiableAt (Icc_mem_nhds (ht.1.lt_of_ne' h0) (ht.2.lt_of_ne h1)))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Warunek (d) z twierdzenia 1.1 w pracy Goela. Każda krzywa lipschitzowska
[0,1] → C jest różniczkowalna w normie na zbiorze miary dodatniej. -/
def LipschitzCurveCondition (C : Set X) : Prop :=
  ∀ (K : ℝ≥0) (γ : ℝ → X), LipschitzOnWith K γ (Icc 0 1) → MapsTo γ (Icc 0 1) C →
    0 < volume {t ∈ Icc (0 : ℝ) 1 | DifferentiableWithinAt ℝ γ (Icc 0 1) t}

/-- Sympleks H₀ nie spełnia warunku (d). -/
theorem not_lipschitzCurveCondition_exampleHZero : ¬ LipschitzCurveCondition exampleHZero :=
  fun h => (h 1 dyadicCurve dyadicCurve_lipschitz.lipschitzOnWith
    fun t _ => dyadicCurve_mem t).ne' volume_differentiable_dyadicCurve

end Publication9.Revision20261222
