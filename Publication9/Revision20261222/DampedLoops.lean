module

public import Publication9.Revision20261222.NowhereDifferentiable
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Step 5 of Proposition 5.2, second part. The multiplier s(2 +
sin log s), where s = t(1−t), moves the base point of the loop
to p while keeping it nondifferentiable at the endpoints. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace Publication9.Revision20261222

/-- The multiplier s(2 + sin log s), defined to be zero at zero. -/
def oscFactor (s : ℝ) : ℝ := s * (2 + Real.sin (Real.log s))

theorem oscFactor_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ oscFactor s :=
  mul_nonneg hs (by linarith [Real.neg_one_le_sin (Real.log s)])

theorem oscFactor_pos {s : ℝ} (hs : 0 < s) : 0 < oscFactor s :=
  mul_pos hs (by linarith [Real.neg_one_le_sin (Real.log s)])

theorem oscFactor_le {s : ℝ} (hs : 0 ≤ s) : oscFactor s ≤ 3 * s := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.sin_le_one (Real.log s)]) hs

theorem hasDerivAt_oscFactor {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt oscFactor (2 + Real.sin (Real.log s) + Real.cos (Real.log s)) s := by
  have h := (hasDerivAt_id s).mul ((Real.hasDerivAt_log hs).sin.const_add 2)
  refine h.congr_deriv ?_
  simp only [id]
  field_simp

theorem abs_oscFactor_sub_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |oscFactor t - oscFactor s| ≤ 4 * |t - s| := by
  have h0 (t : ℝ) (ht : 0 ≤ t) : |oscFactor t - oscFactor 0| ≤ 4 * |t - 0| := by
    have h1 : oscFactor 0 = 0 := zero_mul _
    rw [h1, sub_zero, sub_zero, abs_of_nonneg (oscFactor_nonneg ht), abs_of_nonneg ht]
    linarith [oscFactor_le ht]
  rcases hs.eq_or_lt with rfl | hs
  · exact h0 t ht
  rcases ht.eq_or_lt with rfl | ht
  · rw [abs_sub_comm, abs_sub_comm 0]
    exact h0 s hs.le
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Ioi (0 : ℝ))
    (fun x hx => (hasDerivAt_oscFactor (ne_of_gt hx)).hasDerivWithinAt) (fun x _ => ?_)
    (convex_Ioi 0) hs ht
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [Real.neg_one_le_sin (Real.log x), Real.sin_le_one (Real.log x),
    Real.neg_one_le_cos (Real.log x), Real.cos_le_one (Real.log x)]

/-- Points t → 0⁺ with a prescribed value of sin(log(t(1−t))). -/
theorem exists_sequence_sin_log (c : ℝ) : ∃ t : ℕ → ℝ,
    Tendsto t atTop (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) ∧
      ∀ᶠ n in atTop, Real.sin (Real.log (t n * (1 - t n))) = Real.sin c := by
  let s : ℕ → ℝ := fun n => Real.exp (c - n * (2 * Real.pi))
  have hs : Tendsto s atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    refine tendsto_atBot_add_const_left _ c (tendsto_neg_atTop_atBot.comp ?_)
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  let t : ℕ → ℝ := fun n => (1 - √(1 - 4 * s n)) / 2
  have ht : Tendsto t atTop (𝓝 0) := by
    have h1 : Continuous fun x : ℝ => (1 - √(1 - 4 * x)) / 2 := by fun_prop
    have h2 := (h1.tendsto 0).comp hs
    rwa [mul_zero, sub_zero, Real.sqrt_one, sub_self, zero_div] at h2
  have hsmall : ∀ᶠ n in atTop, s n < 1 / 4 := hs.eventually_lt_const (by norm_num)
  refine ⟨t, tendsto_nhdsWithin_iff.mpr ⟨ht, hsmall.mono fun n hn => ?_⟩, hsmall.mono fun n hn => ?_⟩
  · have h1 : 0 < s n := Real.exp_pos _
    have h2 : √(1 - 4 * s n) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      linarith
    have h3 := Real.sqrt_nonneg (1 - 4 * s n)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change 0 ≤ (1 - √(1 - 4 * s n)) / 2
      linarith
    · change (1 - √(1 - 4 * s n)) / 2 ≤ 1
      linarith
    · refine ne_of_gt ?_
      change 0 < (1 - √(1 - 4 * s n)) / 2
      linarith
  · have h1 : √(1 - 4 * s n) * √(1 - 4 * s n) = 1 - 4 * s n := Real.mul_self_sqrt (by linarith)
    have h2 : t n * (1 - t n) = s n := by
      change (1 - √(1 - 4 * s n)) / 2 * (1 - (1 - √(1 - 4 * s n)) / 2) = _
      linear_combination -(1 / 4) * h1
    rw [h2, Real.log_exp, Real.sin_sub_nat_mul_two_pi]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The loop p + αs(2 + sin log s)(γ(t) − p), where s = t(1−t). -/
def dampedLoop (p : X) (α : ℝ) (γ : ℝ → X) (t : ℝ) : X :=
  p + (α * oscFactor (t * (1 - t))) • (γ t - p)

variable {p : X} {α : ℝ} {γ : ℝ → X}

/-- There is no right derivative at zero. -/
theorem not_differentiable_dampedLoop_zero (hα : 0 < α) (hγ : ContinuousWithinAt γ (Icc 0 1) 0)
    (hp : γ 0 ≠ p) : ¬ DifferentiableWithinAt ℝ (dampedLoop p α γ) (Icc 0 1) 0 := by
  intro hd
  have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt
  let L := derivWithin (dampedLoop p α γ) (Icc 0 1) 0
  have key (c : ℝ) : L = (α * (2 + Real.sin c)) • (γ 0 - p) := by
    obtain ⟨t, ht, hsin⟩ := exists_sequence_sin_log c
    have ht0 : Tendsto t atTop (𝓝 0) := ht.mono_right nhdsWithin_le_nhds
    have h2 : Tendsto (fun n => (α * ((1 - t n) * (2 + Real.sin c))) • (γ (t n) - p)) atTop
        (𝓝 ((α * ((1 - 0) * (2 + Real.sin c))) • (γ 0 - p))) := by
      refine Tendsto.smul ?_ (((hγ.mono sdiff_subset).tendsto.comp ht).sub_const p)
      exact ((ht0.const_sub 1).mul_const _).const_mul α
    rw [sub_zero, one_mul] at h2
    refine tendsto_nhds_unique (h1.comp ht) (h2.congr' ?_)
    have hmem := (tendsto_nhdsWithin_iff.mp ht).2
    filter_upwards [hsin, hmem] with n hn hm
    have hne : t n ≠ 0 := hm.2
    have h3 : dampedLoop p α γ 0 = p := by
      simp [dampedLoop, oscFactor]
    rw [Function.comp_apply, slope_def_module, h3, dampedLoop, add_sub_cancel_left, smul_smul,
      sub_zero, oscFactor, hn]
    congr 1
    field_simp
  have h2 := (key (Real.pi / 2)).symm.trans (key (-(Real.pi / 2)))
  rw [Real.sin_neg, Real.sin_pi_div_two] at h2
  have h3 : (2 * α) • (γ 0 - p) = 0 := by
    have h4 : (2 * α) • (γ 0 - p) =
        (α * (2 + 1)) • (γ 0 - p) - (α * (2 + -1)) • (γ 0 - p) := by module
    rw [h4, h2, sub_self]
  rcases smul_eq_zero.mp h3 with h4 | h4
  · exact absurd h4 (by positivity)
  · exact hp (sub_eq_zero.mp h4)

/-- There is no derivative anywhere on [0,1], even one-sidedly at the endpoints. -/
theorem not_differentiable_dampedLoop (hα : 0 < α) (hc : ContinuousOn γ (Icc 0 1))
    (hp0 : γ 0 ≠ p) (hp1 : γ 1 ≠ p)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, ¬ DifferentiableWithinAt ℝ γ (Icc 0 1) t) :
    ∀ t ∈ Icc (0 : ℝ) 1, ¬ DifferentiableWithinAt ℝ (dampedLoop p α γ) (Icc 0 1) t := by
  intro t ht hd
  rcases ht.1.eq_or_lt with rfl | h0
  · exact not_differentiable_dampedLoop_zero hα (hc 0 ht) hp0 hd
  rcases ht.2.eq_or_lt with rfl | h1
  · have hmaps : MapsTo (fun u : ℝ => 1 - u) (Icc 0 1) (Icc 0 1) :=
      fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hd' : DifferentiableWithinAt ℝ (dampedLoop p α γ) (Icc 0 1) (1 - 0) := by
      rwa [sub_zero]
    have h2 := hd'.comp 0 ((differentiableAt_id.const_sub 1).differentiableWithinAt) hmaps
    refine not_differentiable_dampedLoop_zero (p := p) (γ := fun u => γ (1 - u)) hα ?_ ?_
      (h2.congr (f₁ := dampedLoop p α fun u => γ (1 - u)) (fun u _ => ?_) ?_)
    · have h3 : ContinuousWithinAt γ (Icc 0 1) (1 - 0) := by
        rw [sub_zero]
        exact hc 1 ht
      exact h3.comp (continuous_const.sub continuous_id).continuousWithinAt hmaps
    · rwa [sub_zero]
    · change dampedLoop p α (fun u => γ (1 - u)) u = dampedLoop p α γ (1 - u)
      simp only [dampedLoop, sub_sub_cancel, mul_comm (1 - u) u]
    · change dampedLoop p α (fun u => γ (1 - u)) 0 = dampedLoop p α γ (1 - 0)
      simp only [dampedLoop, sub_sub_cancel, mul_comm (1 - (0 : ℝ)) 0]
  · refine hγ t ht ?_
    have hn : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds h0 h1
    have hd1 : DifferentiableAt ℝ (dampedLoop p α γ) t := hd.differentiableAt hn
    have hs (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < α * oscFactor (u * (1 - u)) :=
      mul_pos hα (oscFactor_pos (mul_pos hu.1 (sub_pos.mpr hu.2)))
    have hm : DifferentiableAt ℝ (fun u : ℝ => α * oscFactor (u * (1 - u))) t := by
      have h3 : t * (1 - t) ≠ 0 := (mul_pos h0 (sub_pos.mpr h1)).ne'
      have h4 : DifferentiableAt ℝ (fun u : ℝ => u * (1 - u)) t := by fun_prop
      exact ((hasDerivAt_oscFactor h3).differentiableAt.comp t h4).const_mul α
    have h5 : DifferentiableAt ℝ
        (fun u => p + (α * oscFactor (u * (1 - u)))⁻¹ • (dampedLoop p α γ u - p)) t :=
      ((hm.inv (hs t ⟨h0, h1⟩).ne').smul (hd1.sub_const p)).const_add p
    refine (h5.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [Ioo_mem_nhds h0 h1] with u hu
    rw [dampedLoop, add_sub_cancel_left, inv_smul_smul₀ (hs u hu).ne', add_sub_cancel]

/-- A bound on the Lipschitz constant. -/
theorem lipschitzOnWith_dampedLoop {B : ℝ} (hα : 0 ≤ α) (hB : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - p‖ ≤ B)
    (hsmall : α * (4 * B + 1) ≤ 1) (hγ : LipschitzOnWith 1 γ (Icc 0 1)) :
    LipschitzOnWith 1 (dampedLoop p α γ) (Icc 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
  have hst0 (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ u * (1 - u) :=
    mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
  have h1 : |oscFactor (t * (1 - t)) - oscFactor (s * (1 - s))| ≤ 4 * |t - s| := by
    refine (abs_oscFactor_sub_le (hst0 s hs) (hst0 t ht)).trans ?_
    have h2 : t * (1 - t) - s * (1 - s) = (t - s) * (1 - t - s) := by ring
    rw [h2, abs_mul]
    have h3 : |1 - t - s| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2, hs.2], by linarith [ht.1, hs.1]⟩
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) h3) (by norm_num)
  have h2 : |oscFactor (s * (1 - s))| ≤ 1 := by
    rw [abs_of_nonneg (oscFactor_nonneg (hst0 s hs))]
    refine (oscFactor_le (hst0 s hs)).trans ?_
    nlinarith [sq_nonneg (2 * s - 1)]
  have h3 : ‖γ t - γ s‖ ≤ |t - s| := by
    have h := hγ.dist_le_mul t ht s hs
    rwa [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq] at h
  have h4 : dampedLoop p α γ t - dampedLoop p α γ s =
      α • ((oscFactor (t * (1 - t)) - oscFactor (s * (1 - s))) • (γ t - p) +
        oscFactor (s * (1 - s)) • (γ t - γ s)) := by
    simp only [dampedLoop]
    module
  rw [dist_eq_norm, h4, norm_smul, Real.norm_of_nonneg hα, NNReal.coe_one, one_mul, Real.dist_eq]
  have h5 : ‖(oscFactor (t * (1 - t)) - oscFactor (s * (1 - s))) • (γ t - p) +
      oscFactor (s * (1 - s)) • (γ t - γ s)‖ ≤ (4 * B + 1) * |t - s| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ 4 * |t - s| * B + 1 * |t - s| := add_le_add
          (mul_le_mul h1 (hB t ht) (norm_nonneg _) (by positivity))
          (mul_le_mul h2 h3 (norm_nonneg _) zero_le_one)
      _ = _ := by ring
  calc _ ≤ α * ((4 * B + 1) * |t - s|) := mul_le_mul_of_nonneg_left h5 hα
    _ = α * (4 * B + 1) * |t - s| := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) hsmall

end Publication9.Revision20261222
