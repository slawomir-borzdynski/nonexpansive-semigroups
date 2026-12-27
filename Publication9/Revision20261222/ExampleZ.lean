module

public import Publication9.Revision20261222.ExampleXUnits
public import Publication9.Revision20261222.ExampleY
public import Publication9.Revision20261222.SumNormalStructure
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-! The space Z in the earlier version of Example 4.10 is
X with the equivalent norm ‖z‖_Z² = ‖z‖_X² + ∑ 2^{-j}
z_j². It has weak normal structure but fails (*). We
start at zero, so coordinate k has weight 2^{-(k+1)}. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Publication9.Revision20261222

/-- The weight 2^{-j} of the coordinate indexed by j = k + 1 in the paper. -/
def exampleZWeight (k : ℕ) : ℝ := (1 / 2) ^ (k + 1)

theorem exampleZWeight_pos (k : ℕ) : 0 < exampleZWeight k := by
  unfold exampleZWeight
  positivity

theorem hasSum_exampleZWeight : HasSum exampleZWeight 1 := by
  have h := hasSum_geometric_two.mul_left (1 / 2 : ℝ)
  rw [one_div, inv_mul_cancel₀ (two_ne_zero' ℝ)] at h
  refine h.congr_fun fun k => ?_
  rw [exampleZWeight, pow_succ', one_div]

theorem exampleZ_term_le (x : ExampleX) (k : ℕ) :
    exampleZWeight k * exampleXCoord k x ^ 2 ≤ exampleZWeight k * ‖x‖ ^ 2 := by
  refine mul_le_mul_of_nonneg_left ?_ (exampleZWeight_pos k).le
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (exampleXCoord_le x k) 2

theorem summable_exampleZ (x : ExampleX) :
    Summable fun k => exampleZWeight k * exampleXCoord k x ^ 2 :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (exampleZWeight_pos k).le (sq_nonneg _))
    (exampleZ_term_le x) (hasSum_exampleZWeight.summable.mul_right _)

theorem tsum_exampleZ_le (x : ExampleX) :
    ∑' k, exampleZWeight k * exampleXCoord k x ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := (summable_exampleZ x).tsum_le_tsum (exampleZ_term_le x)
    (hasSum_exampleZWeight.summable.mul_right _)
  rwa [tsum_mul_right, hasSum_exampleZWeight.tsum_eq, one_mul] at h

theorem exampleZ_sq (x : ExampleX) (k : ℕ) :
    ‖√(exampleZWeight k) * exampleXCoord k x‖ ^ 2 = exampleZWeight k * exampleXCoord k x ^ 2 := by
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (exampleZWeight_pos k).le]

/-- The map from X to ℓ₂ multiplying coordinates by the square roots of their weights. -/
def exampleZWeighted : ExampleX →ₗ[ℝ] RealL2 where
  toFun x := ⟨fun k => √(exampleZWeight k) * exampleXCoord k x, memℓp_gen (by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, exampleZ_sq]
    exact summable_exampleZ x)⟩
  map_add' x y := lp.ext (funext fun k => by
    change √(exampleZWeight k) * exampleXCoord k (x + y) =
      √(exampleZWeight k) * exampleXCoord k x + √(exampleZWeight k) * exampleXCoord k y
    rw [map_add, mul_add])
  map_smul' r x := lp.ext (funext fun k => by
    change √(exampleZWeight k) * exampleXCoord k (r • x) =
      r * (√(exampleZWeight k) * exampleXCoord k x)
    rw [map_smul, smul_eq_mul, mul_left_comm])

theorem exampleZWeighted_norm_sq (x : ExampleX) :
    ‖exampleZWeighted x‖ ^ 2 = ∑' k, exampleZWeight k * exampleXCoord k x ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (exampleZWeighted x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h.trans (tsum_congr fun k => exampleZ_sq x k)

/-- The underlying vectors of X on which we define the norm of Z. -/
def ExampleZ : Type := ExampleX

instance : AddCommGroup ExampleZ := inferInstanceAs (AddCommGroup ExampleX)
instance : Module ℝ ExampleZ := inferInstanceAs (Module ℝ ExampleX)

/-- The identity from Z to X as a linear map. -/
def exampleZVal : ExampleZ ≃ₗ[ℝ] ExampleX := LinearEquiv.refl ℝ ExampleX

/-- An isometric embedding of Z into X ⊕₂ ℓ₂. -/
def exampleZEmbed : ExampleZ →ₗ[ℝ] WithLp 2 (ExampleX × RealL2) :=
  (WithLp.linearEquiv 2 ℝ (ExampleX × RealL2)).symm.toLinearMap.comp
    ((LinearMap.id.prod exampleZWeighted).comp exampleZVal.toLinearMap)

theorem exampleZEmbed_injective : Function.Injective exampleZEmbed := fun _ _ h =>
  exampleZVal.injective (congrArg (fun w : WithLp 2 (ExampleX × RealL2) => w.fst) h)

instance : NormedAddCommGroup ExampleZ :=
  NormedAddCommGroup.induced ExampleZ _ exampleZEmbed exampleZEmbed_injective

instance : NormedSpace ℝ ExampleZ := NormedSpace.induced ℝ ExampleZ _ exampleZEmbed

theorem exampleZ_norm_sq_eq (z : ExampleZ) :
    ‖z‖ ^ 2 = ‖exampleZVal z‖ ^ 2 + ‖exampleZWeighted (exampleZVal z)‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 (exampleZEmbed z)

/-- The norm of Z. -/
theorem exampleZ_norm_sq (z : ExampleZ) :
    ‖z‖ ^ 2 = ‖exampleZVal z‖ ^ 2 +
      ∑' k, exampleZWeight k * exampleXCoord k (exampleZVal z) ^ 2 := by
  rw [exampleZ_norm_sq_eq, exampleZWeighted_norm_sq]

theorem exampleZ_val_norm_le (z : ExampleZ) : ‖exampleZVal z‖ ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg z)
  rw [exampleZ_norm_sq_eq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem exampleZ_norm_le (z : ExampleZ) : ‖z‖ ≤ √2 * ‖exampleZVal z‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [exampleZ_norm_sq, mul_pow, Real.sq_sqrt zero_le_two]
  linarith [tsum_exampleZ_le (exampleZVal z)]

/-- The norms of Z and X are equivalent. -/
def exampleZEquiv : ExampleZ ≃L[ℝ] ExampleX :=
  exampleZVal.toContinuousLinearEquivOfBounds 1 (√2)
    (fun z => (exampleZ_val_norm_le z).trans_eq (one_mul _).symm)
    fun x => exampleZ_norm_le (exampleZVal.symm x)

instance : CompleteSpace ExampleZ :=
  (completeSpace_congr (e := exampleZEquiv.toEquiv) exampleZEquiv.isUniformEmbedding).mpr
    inferInstance

/-- Unit vectors in Z. -/
def exampleZUnit (n : ℕ) : ExampleZ := exampleZEquiv.symm (exampleXUnit n)

theorem weakTendsto_exampleZUnit : WeakTendsto exampleZUnit atTop 0 :=
  weakTendsto_of_dual fun f => by
    have h := weakTendsto_dual weakTendsto_exampleXUnit
      (f.comp exampleZEquiv.symm.toContinuousLinearMap)
    rw [map_zero] at h ⊢
    exact h

/-- The set H as a subset of Z. -/
def exampleHZ : Set ExampleZ := nullSimplex exampleZUnit

/-- H is weakly compact in Z. -/
theorem weaklyCompact_exampleHZ : WeaklyCompact exampleHZ :=
  weaklyCompact_nullSimplex weakTendsto_exampleZUnit

/-- In Z the set H consists of nonnegative sequences with sum at most one. -/
theorem mem_exampleHZ_iff {z : ExampleZ} :
    z ∈ exampleHZ ↔ (fun k => exampleXCoord k (exampleZVal z)) ∈ subWeights :=
  mem_nullSimplex_iff weakTendsto_exampleZUnit
    (fun k => (exampleXCoord k).comp exampleZEquiv.toContinuousLinearMap)
    (fun n k => exampleXCoord_unit n k)
    fun _ _ h => exampleZVal.injective (exampleX_ext h)

/-- H contains the same vectors in Z and in X. -/
theorem mem_exampleHZ_iff_val {z : ExampleZ} : z ∈ exampleHZ ↔ exampleZVal z ∈ exampleHX :=
  mem_exampleHZ_iff.trans mem_exampleHX_iff.symm

/-- Use convexity of the squared norm in the first
component and the parallelogram identity in the second. -/
theorem half_sum_norm_sq_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (a b : E) (p q : F) :
    ‖(1 / 2 : ℝ) • (a + b)‖ ^ 2 + ‖(1 / 2 : ℝ) • (p + q)‖ ^ 2 ≤
      ((‖a‖ ^ 2 + ‖p‖ ^ 2) + (‖b‖ ^ 2 + ‖q‖ ^ 2)) / 2 - 1 / 4 * ‖p - q‖ ^ 2 := by
  have hp := parallelogram_law_with_norm ℝ p q
  have ha := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_of_nonneg (by norm_num)]
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- The midpoint inequality for the norm of Z. -/
theorem exampleZ_midpoint_sq (u z z' : ExampleZ) :
    ‖u - (1 / 2 : ℝ) • (z + z')‖ ^ 2 ≤ (‖u - z‖ ^ 2 + ‖u - z'‖ ^ 2) / 2 -
      1 / 4 * ∑' k, exampleZWeight k *
        (exampleXCoord k (exampleZVal z) - exampleXCoord k (exampleZVal z')) ^ 2 := by
  have hs : ∑' k, exampleZWeight k *
      (exampleXCoord k (exampleZVal z) - exampleXCoord k (exampleZVal z')) ^ 2 =
      ‖exampleZWeighted (exampleZVal (u - z')) - exampleZWeighted (exampleZVal (u - z))‖ ^ 2 := by
    rw [← map_sub, ← map_sub, sub_sub_sub_cancel_left, exampleZWeighted_norm_sq]
    simp only [map_sub]
  have hm : u - (1 / 2 : ℝ) • (z + z') = (1 / 2 : ℝ) • ((u - z') + (u - z)) := by module
  rw [hs, hm, exampleZ_norm_sq_eq, exampleZ_norm_sq_eq (u - z), exampleZ_norm_sq_eq (u - z'),
    map_smul, map_smul, map_add, map_add, add_comm (‖exampleZVal (u - z)‖ ^ 2 + _)]
  exact half_sum_norm_sq_le _ _ _ _

/-- The midpoint estimate for each u ∈ A. -/
theorem exampleZ_midpoint_diam {A : Set ExampleZ} (hb : Bornology.IsBounded A)
    {u z z' : ExampleZ} (hu : u ∈ A) (hz : z ∈ A) (hz' : z' ∈ A) :
    ‖u - (1 / 2 : ℝ) • (z + z')‖ ^ 2 ≤ Metric.diam A ^ 2 -
      1 / 4 * ∑' k, exampleZWeight k *
        (exampleXCoord k (exampleZVal z) - exampleXCoord k (exampleZVal z')) ^ 2 := by
  have h (w : ExampleZ) (hw : w ∈ A) : ‖u - w‖ ^ 2 ≤ Metric.diam A ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (Metric.dist_le_diam_of_mem hb hu hw) 2
  linarith [exampleZ_midpoint_sq u z z', h z hz, h z' hz']

/-- Take the supremum of the estimate over u ∈ A. -/
theorem exampleZ_iSup_midpoint {A : Set ExampleZ} (hb : Bornology.IsBounded A)
    {z z' : ExampleZ} (hz : z ∈ A) (hz' : z' ∈ A) :
    ⨆ u : A, ‖(u : ExampleZ) - (1 / 2 : ℝ) • (z + z')‖ ^ 2 ≤ Metric.diam A ^ 2 -
      1 / 4 * ∑' k, exampleZWeight k *
        (exampleXCoord k (exampleZVal z) - exampleXCoord k (exampleZVal z')) ^ 2 :=
  have : Nonempty A := ⟨⟨z, hz⟩⟩
  ciSup_le fun u => exampleZ_midpoint_diam hb u.2 hz hz'

theorem exampleZ_gap_pos {z z' : ExampleZ} (h : z ≠ z') :
    0 < ∑' k, exampleZWeight k *
      (exampleXCoord k (exampleZVal z) - exampleXCoord k (exampleZVal z')) ^ 2 := by
  have hs := summable_exampleZ (exampleZVal z - exampleZVal z')
  simp only [map_sub] at hs
  obtain ⟨k, hk⟩ : ∃ k, exampleXCoord k (exampleZVal z) ≠ exampleXCoord k (exampleZVal z') := by
    by_contra! hc
    exact h (exampleZVal.injective (exampleX_ext hc))
  exact hs.tsum_pos (fun j => mul_nonneg (exampleZWeight_pos j).le (sq_nonneg _)) k
    (mul_pos (exampleZWeight_pos k) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk)))

/-- Every bounded subset of Z has normal structure because
the midpoint of two distinct points is nondiametral. -/
theorem hasNormalStructure_exampleZ {A : Set ExampleZ} (hb : Bornology.IsBounded A) :
    HasNormalStructure A := by
  intro D hD _ hc hpos
  have hbD := hb.subset hD
  obtain ⟨z, hz, z', hz', hne⟩ : ∃ z ∈ D, ∃ z' ∈ D, z ≠ z' := by
    by_contra! h
    exact hpos.ne' (Metric.diam_subsingleton fun x hx y hy => h x hx y hy)
  refine ⟨(1 / 2 : ℝ) • (z + z'), ?_, fun hdiam => ?_⟩
  · rw [smul_add]
    exact hc hz hz' (by norm_num) (by norm_num) (by norm_num)
  · have hg := exampleZ_gap_pos hne
    set g := ∑' k, exampleZWeight k *
      (exampleXCoord k (exampleZVal z) - exampleXCoord k (exampleZVal z')) ^ 2
    have hle : Metric.diam D ≤ √(Metric.diam D ^ 2 - 1 / 4 * g) := by
      refine hdiam.2.2 ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [dist_comm, dist_eq_norm]
      exact Real.le_sqrt_of_sq_le (exampleZ_midpoint_diam hbD hu hz hz')
    have h2 := (Real.le_sqrt' hpos).mp hle
    linarith

/-- Z has weak normal structure. -/
theorem hasWeakNormalStructure_exampleZ : HasWeakNormalStructure ExampleZ :=
  fun _ hw _ => hasNormalStructure_exampleZ hw.isBounded

/-- Z fails (*). -/
theorem not_hasStar_exampleZ : ¬ HasStar ExampleZ :=
  fun h => not_hasStar_exampleX ((hasStar_iff_of_equiv exampleZEquiv).mp h)

end Publication9.Revision20261222
