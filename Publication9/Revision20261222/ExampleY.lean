module

public import Publication9.Revision20261222.NullSimplex
public import Publication9.Revision20261222.NormalStructure
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The ℓ₂ construction in the earlier version of Example 4.10. The
space Y is ℓ₂ with the equivalent norm max{‖y‖_∞, ‖y‖₂/√2}. Every
point of H is diametral in this norm. Coordinates start at zero. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Publication9.Revision20261222

/-- The space ℓ₂ of real sequences. -/
abbrev RealL2 := lp (fun _ : ℕ => ℝ) 2

/-- The underlying vectors of ℓ₂ on which we define the norm of Y. -/
def ExampleY : Type := RealL2

instance : AddCommGroup ExampleY := inferInstanceAs (AddCommGroup RealL2)
instance : Module ℝ ExampleY := inferInstanceAs (Module ℝ RealL2)

/-- The identity from Y to ℓ₂ as a linear map. -/
def exampleYVal : ExampleY ≃ₗ[ℝ] RealL2 := LinearEquiv.refl ℝ RealL2

/-- An isometric embedding of Y into ℓ_∞ ⊕_∞ ℓ₂. -/
def exampleYEmbed : ExampleY →ₗ[ℝ] lp (fun _ : ℕ => ℝ) ∞ × RealL2 where
  toFun y := (⟨exampleYVal y, (lp.memℓp (exampleYVal y)).of_exponent_ge le_top⟩,
    (√2)⁻¹ • exampleYVal y)
  map_add' x y := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change ((exampleYVal (x + y) : RealL2) : ℕ → ℝ) = _
      rw [map_add]
      rfl
    · simp
  map_smul' r y := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change ((exampleYVal (r • y) : RealL2) : ℕ → ℝ) = _
      rw [map_smul]
      rfl
    · change (√2)⁻¹ • exampleYVal (r • y) = r • ((√2)⁻¹ • exampleYVal y)
      rw [map_smul, smul_comm]

theorem exampleYEmbed_injective : Function.Injective exampleYEmbed := by
  intro x y h
  have h2 := congrArg Prod.snd h
  exact exampleYVal.injective
    (smul_right_injective RealL2 (inv_ne_zero (Real.sqrt_ne_zero'.mpr two_pos)) h2)

instance : NormedAddCommGroup ExampleY :=
  NormedAddCommGroup.induced ExampleY _ exampleYEmbed exampleYEmbed_injective

instance : NormedSpace ℝ ExampleY := NormedSpace.induced ℝ ExampleY _ exampleYEmbed

/-- The norm of Y. -/
theorem exampleY_norm (y : ExampleY) :
    ‖y‖ = max (⨆ n, |exampleYVal y n|) (‖exampleYVal y‖ / √2) := by
  change max ‖(exampleYEmbed y).1‖ ‖(√2)⁻¹ • exampleYVal y‖ = _
  rw [lp.norm_eq_ciSup, norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  rfl

theorem exampleY_coord_le (y : ExampleY) (n : ℕ) : |exampleYVal y n| ≤ ‖y‖ :=
  (lp.norm_apply_le_norm ENNReal.top_ne_zero (exampleYEmbed y).1 n).trans (le_max_left _ _)

theorem exampleY_norm_le_iff {y : ExampleY} {r : ℝ} :
    ‖y‖ ≤ r ↔ (∀ n, |exampleYVal y n| ≤ r) ∧ ‖exampleYVal y‖ ≤ √2 * r := by
  rw [exampleY_norm, max_le_iff, div_le_iff₀' (Real.sqrt_pos.mpr two_pos)]
  refine and_congr_left fun _ => ⟨fun h n => ?_, fun h => ciSup_le h⟩
  exact (le_ciSup (f := fun n => |exampleYVal y n|)
    ⟨‖y‖, by rintro _ ⟨k, rfl⟩; exact exampleY_coord_le y k⟩ n).trans h

theorem exampleY_norm_le (y : ExampleY) : ‖y‖ ≤ ‖exampleYVal y‖ := by
  refine exampleY_norm_le_iff.mpr ⟨fun n => ?_, ?_⟩
  · exact lp.norm_apply_le_norm two_ne_zero (exampleYVal y) n
  · exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_sqrt.mpr one_le_two)

theorem exampleY_val_norm_le (y : ExampleY) : ‖exampleYVal y‖ ≤ √2 * ‖y‖ :=
  (exampleY_norm_le_iff.mp le_rfl).2

/-- The norm of Y is equivalent to the ℓ₂ norm. -/
def exampleYEquiv : ExampleY ≃L[ℝ] RealL2 :=
  exampleYVal.toContinuousLinearEquivOfBounds (√2) 1 exampleY_val_norm_le fun x => by
    rw [one_mul]
    simpa using exampleY_norm_le (exampleYVal.symm x)

instance : CompleteSpace ExampleY :=
  (completeSpace_congr (e := exampleYEquiv.toEquiv) exampleYEquiv.isUniformEmbedding).mpr
    inferInstance

/-- Unit vectors in ℓ₂. -/
def l2Unit (n : ℕ) : RealL2 := lp.single 2 n 1

theorem l2Unit_apply (n k : ℕ) : l2Unit n k = if k = n then 1 else 0 := by
  rw [l2Unit, lp.single_apply, Pi.single_apply]

theorem tendsto_l2_coord (x : RealL2) : Tendsto (fun n => x n) atTop (𝓝 0) := by
  have h := ((lp.memℓp x).summable (by norm_num)).tendsto_atTop_zero
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  have h2 := h.sqrt
  simp only [Real.sqrt_zero, Real.sqrt_sq_eq_abs] at h2
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr h2

theorem weakTendsto_l2Unit : WeakTendsto l2Unit atTop 0 := by
  refine weakTendsto_of_dual fun f => ?_
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ RealL2).surjective f
  rw [map_zero]
  refine (tendsto_l2_coord v).congr fun n => ?_
  rw [InnerProductSpace.toDual_apply_apply, l2Unit, lp.inner_single_right]
  simp

/-- Unit vectors in Y. -/
def exampleYUnit (n : ℕ) : ExampleY := exampleYEquiv.symm (l2Unit n)

theorem exampleYUnit_apply (n k : ℕ) :
    exampleYVal (exampleYUnit n) k = if k = n then 1 else 0 := l2Unit_apply n k

theorem weakTendsto_exampleYUnit : WeakTendsto exampleYUnit atTop 0 :=
  weakTendsto_of_dual fun f => by
    have h := weakTendsto_dual weakTendsto_l2Unit (f.comp exampleYEquiv.symm.toContinuousLinearMap)
    rw [map_zero] at h ⊢
    exact h

/-- The set H as a subset of Y. -/
def exampleHY : Set ExampleY := nullSimplex exampleYUnit

/-- H is weakly compact in Y. -/
theorem weaklyCompact_exampleHY : WeaklyCompact exampleHY :=
  weaklyCompact_nullSimplex weakTendsto_exampleYUnit

/-- The k-th coordinate as a continuous linear functional on Y. -/
def exampleYCoord (k : ℕ) : ExampleY →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun y => exampleYVal y k
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun r y => by rw [map_smul]; rfl } 1
    fun y => (exampleY_coord_le y k).trans_eq (one_mul _).symm

theorem exampleYVal_tsum {a : ℕ → ℝ} (ha : a ∈ subWeights) (k : ℕ) :
    exampleYVal (∑' n, a n • exampleYUnit n) k = a k := by
  have h := (exampleYCoord k).map_tsum (summable_subWeights_smul weakTendsto_exampleYUnit ha)
  refine h.trans ((tsum_eq_single k fun n hn => ?_).trans ?_)
  · rw [map_smul]
    change a n * exampleYVal (exampleYUnit n) k = 0
    rw [exampleYUnit_apply, ite_eq_right (Ne.symm hn), mul_zero]
  · rw [map_smul]
    change a k * exampleYVal (exampleYUnit k) k = a k
    rw [exampleYUnit_apply, ite_eq_left rfl, mul_one]

/-- H consists of nonnegative sequences with sum at most one. -/
theorem mem_exampleHY_iff {y : ExampleY} :
    y ∈ exampleHY ↔ (exampleYVal y : ℕ → ℝ) ∈ subWeights := by
  rw [exampleHY, nullSimplex_eq_image weakTendsto_exampleYUnit]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have h : (exampleYVal (∑' n, a n • exampleYUnit n) : ℕ → ℝ) = a :=
      funext (exampleYVal_tsum ha)
    change (exampleYVal (∑' n, a n • exampleYUnit n) : ℕ → ℝ) ∈ subWeights
    rwa [h]
  · intro h
    exact ⟨_, h, exampleYVal.injective (lp.ext (funext (exampleYVal_tsum h)))⟩

theorem exampleHY_dist_le {x y : ExampleY} (hx : x ∈ exampleHY) (hy : y ∈ exampleHY) :
    dist x y ≤ 1 := by
  rw [mem_exampleHY_iff] at hx hy
  rw [dist_eq_norm, exampleY_norm_le_iff]
  have hc (n : ℕ) : exampleYVal (x - y) n = exampleYVal x n - exampleYVal y n := by
    rw [map_sub]
    rfl
  constructor
  · intro n
    rw [hc, abs_le]
    constructor <;> linarith [hx.1 n, hy.1 n, subWeights_le_one hx n, subWeights_le_one hy n]
  · rw [mul_one]
    refine lp.norm_le_of_forall_sum_le (by norm_num) (Real.sqrt_nonneg _) fun s => ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sq_sqrt zero_le_two, hc,
      Real.norm_eq_abs, sq_abs]
    calc ∑ n ∈ s, (exampleYVal x n - exampleYVal y n) ^ 2
        ≤ ∑ n ∈ s, (exampleYVal x n + exampleYVal y n) := Finset.sum_le_sum fun n _ => by
          nlinarith [hx.1 n, hy.1 n, subWeights_le_one hx n, subWeights_le_one hy n,
            mul_nonneg (hx.1 n) (hy.1 n)]
      _ ≤ 2 := by
          rw [Finset.sum_add_distrib]
          linarith [hx.2 s, hy.2 s]

/-- The coordinate estimate for the distance to a unit vector. -/
theorem one_sub_le_dist_unit (y : ExampleY) (n : ℕ) :
    1 - exampleYVal y n ≤ dist y (exampleYUnit n) := by
  have h := exampleY_coord_le (y - exampleYUnit n) n
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply, exampleYUnit_apply, ite_eq_left rfl] at h
  rw [dist_eq_norm]
  linarith [neg_abs_le (exampleYVal y n - 1)]

theorem isLUB_dist_exampleHY {y : ExampleY} (hy : y ∈ exampleHY) :
    IsLUB (dist y '' exampleHY) 1 := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact exampleHY_dist_le hy hx
  · have ht : Tendsto (fun n => 1 - exampleYVal y n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_l2_coord _)
    rw [sub_zero] at ht
    refine le_of_tendsto' ht fun n => (one_sub_le_dist_unit y n).trans ?_
    exact hb (mem_image_of_mem _ (mem_nullSimplex_self _ n))

/-- The diameter of H in Y is one. -/
theorem diam_exampleHY : Metric.diam exampleHY = 1 := by
  have hb : Bornology.IsBounded exampleHY := weaklyCompact_exampleHY.isBounded
  refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one
    fun x hx y hy => exampleHY_dist_le hx hy) ?_
  refine (isLUB_dist_exampleHY (zero_mem_nullSimplex _)).2 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact Metric.dist_le_diam_of_mem hb (zero_mem_nullSimplex _) hx

/-- Every point of H is diametral in Y. -/
theorem isDiametral_exampleHY {y : ExampleY} (hy : y ∈ exampleHY) : IsDiametral exampleHY y :=
  ⟨hy, diam_exampleHY ▸ isLUB_dist_exampleHY hy⟩

end Publication9.Revision20261222
