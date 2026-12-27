module

public import Publication9.Revision20261222.NullSimplex

/-! Przekształcenie G z przykładu 4.11 (Main-2026-12-22.tex, wiersze 596–604).
Współrzędne c₀ numerujemy od zera. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty
namespace Publication9.Revision20261222

theorem cZero_abs_le (v : C₀(ℕ, ℝ)) (i : ℕ) : |v i| ≤ ‖v‖ := v.toBCF.norm_coe_le_norm i

theorem cZero_tendsto (v : C₀(ℕ, ℝ)) : Tendsto v atTop (𝓝 0) := by
  have h := v.zero_at_infty'
  rwa [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h

/-- Supremum współrzędnych v o numerach różnych od i. -/
def otherSup (v : C₀(ℕ, ℝ)) (i : ℕ) : ℝ := ⨆ k : {k // k ≠ i}, v k

instance (i : ℕ) : Nonempty {k // k ≠ i} := ⟨⟨i + 1, Nat.succ_ne_self i⟩⟩

theorem le_otherSup (v : C₀(ℕ, ℝ)) {i k : ℕ} (h : k ≠ i) : v k ≤ otherSup v i :=
  le_ciSup (f := fun k : {k // k ≠ i} => v k)
    ⟨‖v‖, by rintro _ ⟨k, rfl⟩; exact (le_abs_self _).trans (cZero_abs_le v k)⟩ ⟨k, h⟩

theorem otherSup_le {v : C₀(ℕ, ℝ)} {i : ℕ} {c : ℝ} (h : ∀ k ≠ i, v k ≤ c) : otherSup v i ≤ c :=
  ciSup_le fun k => h k k.2

theorem otherSup_nonneg (v : C₀(ℕ, ℝ)) (i : ℕ) : 0 ≤ otherSup v i :=
  le_of_tendsto (cZero_tendsto v) (by
    filter_upwards [eventually_gt_atTop i] with k hk using le_otherSup v hk.ne')

theorem otherSup_sub_le (v w : C₀(ℕ, ℝ)) (i : ℕ) :
    |otherSup v i - otherSup w i| ≤ ‖v - w‖ := by
  have h (v w : C₀(ℕ, ℝ)) : otherSup v i ≤ otherSup w i + ‖v - w‖ := otherSup_le fun k hk => by
    have h1 := (le_abs_self _).trans (cZero_abs_le (v - w) k)
    rw [sub_apply] at h1
    linarith [le_otherSup w hk]
  rw [abs_sub_le_iff]
  constructor
  · linarith [h v w]
  · linarith [h w v, norm_sub_rev v w]

/-- Wartość ¼(vᵢ₊₁ − sup_{k≠i+1} vₖ)₊ (wiersz 600). -/
def shiftValue (v : C₀(ℕ, ℝ)) (i : ℕ) : ℝ := 1 / 4 * max (v (i + 1) - otherSup v (i + 1)) 0

theorem shiftValue_nonneg (v : C₀(ℕ, ℝ)) (i : ℕ) : 0 ≤ shiftValue v i :=
  mul_nonneg (by norm_num) (le_max_right _ _)

theorem shiftValue_le (v : C₀(ℕ, ℝ)) (i : ℕ) : shiftValue v i ≤ 1 / 4 * |v (i + 1)| := by
  refine mul_le_mul_of_nonneg_left (max_le ?_ (abs_nonneg _)) (by norm_num)
  linarith [le_abs_self (v (i + 1)), otherSup_nonneg v (i + 1)]

/-- Przekształcenie G. -/
def shiftMap (v : C₀(ℕ, ℝ)) : C₀(ℕ, ℝ) where
  toFun := shiftValue v
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    refine squeeze_zero (shiftValue_nonneg v) (shiftValue_le v) ?_
    have h := (((cZero_tendsto v).comp (tendsto_add_atTop_nat 1)).abs).const_mul (1 / 4)
    simpa using h

theorem shiftMap_apply (v : C₀(ℕ, ℝ)) (i : ℕ) :
    shiftMap v i = 1 / 4 * max (v (i + 1) - otherSup v (i + 1)) 0 := rfl

/-- G ma stałą Lipschitza ½ (wiersz 603). -/
theorem norm_shiftMap_sub_le (v w : C₀(ℕ, ℝ)) :
    ‖shiftMap v - shiftMap w‖ ≤ 1 / 2 * ‖v - w‖ := by
  refine cZero_norm_le (by positivity) fun i => ?_
  rw [sub_apply, shiftMap_apply, shiftMap_apply, ← mul_sub, norm_mul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), Real.norm_eq_abs]
  have h1 := abs_max_sub_max_le_abs (v (i + 1) - otherSup v (i + 1))
    (w (i + 1) - otherSup w (i + 1)) 0
  have h2 := cZero_abs_le (v - w) (i + 1)
  rw [sub_apply] at h2
  have h3 := otherSup_sub_le v w (i + 1)
  have h4 : |v (i + 1) - otherSup v (i + 1) - (w (i + 1) - otherSup w (i + 1))| ≤
      |v (i + 1) - w (i + 1)| + |otherSup v (i + 1) - otherSup w (i + 1)| := by
    rw [sub_sub_sub_comm]
    exact abs_sub _ _
  linarith

/-- Co najwyżej jedna współrzędna G(v) jest niezerowa (wiersz 604). -/
theorem shiftMap_support {v : C₀(ℕ, ℝ)} {i j : ℕ} (hi : shiftMap v i ≠ 0) (hj : shiftMap v j ≠ 0) :
    i = j := by
  have h {i : ℕ} (hi : shiftMap v i ≠ 0) : otherSup v (i + 1) < v (i + 1) := by
    by_contra h
    exact hi (by rw [shiftMap_apply, max_eq_right (by linarith), mul_zero])
  by_contra hij
  have h1 := le_otherSup v (i := i + 1) (k := j + 1) (by omega)
  have h2 := le_otherSup v (i := j + 1) (k := i + 1) (by omega)
  linarith [h hi, h hj]

/-- G(v) jest nieujemną wielokrotnością jednego wektora jednostkowego. -/
theorem exists_shiftMap_eq (v : C₀(ℕ, ℝ)) :
    ∃ (c : ℝ) (i : ℕ), 0 ≤ c ∧ c ≤ 1 / 4 * ‖v‖ ∧ shiftMap v = c • cZeroUnit i := by
  by_cases h : ∃ i, shiftMap v i ≠ 0
  · obtain ⟨i, hi⟩ := h
    refine ⟨shiftMap v i, i, shiftValue_nonneg v i, (shiftValue_le v i).trans
      (mul_le_mul_of_nonneg_left (cZero_abs_le v _) (by norm_num)), ?_⟩
    ext j
    rw [smul_apply, cZeroUnit_apply, smul_eq_mul]
    split_ifs with hj
    · rw [hj, mul_one]
    · rw [mul_zero]
      by_contra h
      exact hj (shiftMap_support h hi)
  · refine ⟨0, 0, le_rfl, by positivity, ?_⟩
    ext j
    simp only [not_exists, not_not] at h
    rw [h, zero_smul, zero_apply]

theorem otherSup_smul_unit_same (c : ℝ) (i : ℕ) : otherSup (c • cZeroUnit i) i = 0 :=
  le_antisymm (otherSup_le fun k hk => by
    rw [smul_apply, cZeroUnit_apply, ite_eq_right hk, smul_zero])
    (otherSup_nonneg _ _)

/-- Niezerowa współrzędna przesuwa się w lewo (wiersz 604). -/
theorem shiftMap_smul_unit_succ {c : ℝ} (hc : 0 ≤ c) (i : ℕ) :
    shiftMap (c • cZeroUnit (i + 1)) = (c / 4) • cZeroUnit i := by
  ext j
  rw [shiftMap_apply, smul_apply, smul_apply,
    cZeroUnit_apply, cZeroUnit_apply]
  by_cases hj : j = i
  · subst hj
    rw [otherSup_smul_unit_same]
    simp [hc]
    ring
  · have h := otherSup_nonneg (c • cZeroUnit (i + 1)) (j + 1)
    simp [hj, h]

theorem shiftMap_smul_unit_zero (c : ℝ) : shiftMap (c • cZeroUnit 0) = 0 := by
  ext j
  rw [shiftMap_apply, smul_apply, cZeroUnit_apply]
  simp [otherSup_nonneg (c • cZeroUnit 0) (j + 1)]

theorem shiftMap_zero : shiftMap 0 = 0 := by
  simpa using shiftMap_smul_unit_zero 0

/-- Gᵏ(c eₙ₊ₖ) = 4⁻ᵏ c eₙ. -/
theorem shiftMap_iterate_unit {c : ℝ} (hc : 0 ≤ c) (n k : ℕ) :
    shiftMap^[k] (c • cZeroUnit (n + k)) = (c / 4 ^ k) • cZeroUnit n := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ← add_assoc, shiftMap_smul_unit_succ hc, ih (by positivity),
      div_div, ← pow_succ']

/-- Każda orbita G trafia w zero (wiersz 604). -/
theorem exists_shiftMap_iterate_eq_zero (v : C₀(ℕ, ℝ)) : ∃ n, shiftMap^[n] v = 0 := by
  obtain ⟨c, i, hc, -, he⟩ := exists_shiftMap_eq v
  refine ⟨i + 1 + 1, ?_⟩
  rw [Function.iterate_succ_apply, he, Function.iterate_succ_apply']
  have h := shiftMap_iterate_unit hc 0 i
  rw [zero_add] at h
  rw [h, shiftMap_smul_unit_zero]

/-- Sympleks H₀ w c₀ (wiersz 596). -/
def exampleHZero : Set C₀(ℕ, ℝ) := nullSimplex cZeroUnit

theorem weaklyCompact_exampleHZero : WeaklyCompact exampleHZero :=
  weaklyCompact_nullSimplex (weakTendsto_of_dual fun f => by
    rw [map_zero]; exact tendsto_dual_cZeroUnit f)

theorem norm_le_one_of_mem_nullSimplex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} (hu : ∀ n, ‖u n‖ ≤ 1) {x : E} (hx : x ∈ nullSimplex u) : ‖x‖ ≤ 1 := by
  have h : nullSimplex u ⊆ Metric.closedBall 0 1 := by
    refine closedConvexHull_min ?_ (convex_closedBall _ _) Metric.isClosed_closedBall
    rintro _ (rfl | ⟨n, rfl⟩)
    · simp
    · simpa using hu n
  simpa using h hx

theorem shiftMap_mem_exampleHZero {v : C₀(ℕ, ℝ)} (hv : ‖v‖ ≤ 1) : shiftMap v ∈ exampleHZero := by
  obtain ⟨c, i, hc, hc1, he⟩ := exists_shiftMap_eq v
  rw [he]
  exact (convex_nullSimplex _).smul_mem_of_zero_mem (zero_mem_nullSimplex _)
    (mem_nullSimplex_self _ i) ⟨hc, by linarith⟩

end Publication9.Revision20261222
