module

public import Publication9.Revision20261222.ExampleZ
public import Publication9.Revision20261222.AbsoluteSum
public import Publication9.Revision20261222.CZeroStar
public import Publication9.Revision20261222.StarDifferenceSpan

/-! Przykład 4.10 w Main-2026-12-22.tex, wiersze 552–569: własność (*) dla Y,
gęstość rozpięcia wektorów jednostkowych w Y i Z oraz diam_Z H ≤ 2√2. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ENNReal ZeroAtInfty
namespace Publication9.Revision20261222

/-- Współrzędne w sumie ℓ₂ rodziny przestrzeni. -/
def ltwoCoordinates {ι : Type} [DecidableEq ι] (E : ι → Type) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] : SumCoordinates (lp E 2) E where
  coord := lp.evalCLM (𝕜 := ℝ) (E := E) (p := 2)
  put := lp.singleContinuousLinearMap (𝕜 := ℝ) (p := 2) (E := E)
  norm_put i x := lp.norm_single (p := 2) two_pos i x
  same i x := lp.single_apply_self 2 i x
  other i j h x := lp.single_apply_ne 2 j x h
  expansion x := lp.hasSum_single (by simp) x

/-- Współrzędne w ℓ₂. -/
def l2Coordinates : SumCoordinates RealL2 (fun _ : ℕ => ℝ) := ltwoCoordinates fun _ => ℝ

theorem l2_norm_sq (x : RealL2) : ‖x‖ ^ 2 = ∑' n, ‖x n‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x

theorem l2_absoluteNorm : AbsoluteNorm l2Coordinates := by
  intro x y h
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [l2_norm_sq, l2_norm_sq]
  exact tsum_congr fun n => congrArg (· ^ 2) (h n)

/-- Ciąg wartości bezwzględnych. -/
def l2Abs (x : RealL2) : RealL2 := ⟨fun n => ‖x n‖, (lp.memℓp x).norm⟩

theorem hasStar_l2 : HasStar RealL2 := by
  have h : AbsoluteSum l2Coordinates l2Coordinates l2Abs :=
    ⟨l2_absoluteNorm, fun _ _ => rfl, fun x => l2_absoluteNorm _ _ fun n => norm_norm (x n)⟩
  exact h.hasStar fun _ => hasStar_real

/-- Y spełnia (*). -/
theorem hasStar_exampleY : HasStar ExampleY :=
  (hasStar_iff_of_equiv exampleYEquiv).mpr hasStar_l2

/-- Domknięta podprzestrzeń Y zawierająca wektory jednostkowe jest całą przestrzenią. -/
theorem eq_top_of_exampleYUnit_mem {V : Submodule ℝ ExampleY} (hV : IsClosed (V : Set ExampleY))
    (h : ∀ n, exampleYUnit n ∈ V) : V = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun y => ?_
  have hs := (l2Coordinates.expansion (exampleYEquiv y)).mapL
    exampleYEquiv.symm.toContinuousLinearMap
  have hy : exampleYEquiv.symm (exampleYEquiv y) = y := exampleYEquiv.symm_apply_apply y
  refine hV.mem_of_tendsto (hy ▸ hs) (Eventually.of_forall fun s => V.sum_mem fun n _ => ?_)
  have he : lp.single 2 n (exampleYEquiv y n) = exampleYEquiv y n • l2Unit n := by
    rw [l2Unit, ← lp.single_smul, smul_eq_mul, mul_one]
  change exampleYEquiv.symm (lp.single 2 n (exampleYEquiv y n)) ∈ V
  rw [he, map_smul]
  exact V.smul_mem _ (h n)

/-- Ciągi skończone są gęste w c₀. -/
theorem eq_top_of_cZeroUnit_mem {V : Submodule ℝ C₀(ℕ, ℝ)}
    (hV : IsClosed (V : Set C₀(ℕ, ℝ))) (h : ∀ k, cZeroUnit k ∈ V) : V = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun y => ?_
  refine hV.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
  let s := (cZero_finite_large y (half_pos hε)).toFinset
  refine ⟨∑ k ∈ s, y k • cZeroUnit k, V.sum_mem fun k _ => V.smul_mem _ (h k), ?_⟩
  rw [dist_eq_norm]
  refine (cZero_norm_le (half_pos hε).le fun i => ?_).trans_lt (half_lt_self hε)
  have he : (∑ k ∈ s, y k • cZeroUnit k) i = if i ∈ s then y i else 0 := by
    have h1 : (∑ k ∈ s, y k • cZeroUnit k) i = ∑ k ∈ s, y k * cZeroUnit k i := by
      have := map_sum (cZeroRead {i}) (fun k => y k • cZeroUnit k) s
      exact (congrFun this ⟨i, Finset.mem_singleton_self i⟩).trans (Finset.sum_apply _ _ _)
    rw [h1]
    simp [cZeroUnit_apply]
  change ‖y i - (∑ k ∈ s, y k • cZeroUnit k) i‖ ≤ ε / 2
  rw [he]
  split_ifs with hi
  · rw [sub_self, norm_zero]
    exact (half_pos hε).le
  · rw [sub_zero]
    exact not_lt.mp fun hlt => hi ((cZero_finite_large y (half_pos hε)).mem_toFinset.mpr hlt)

theorem eq_top_of_exampleXUnit_mem {V : Submodule ℝ ExampleX}
    (hV : IsClosed (V : Set ExampleX)) (h : ∀ n, exampleXUnit n ∈ V) : V = ⊤ := by
  have hp (p : ExampleIndex) : exampleXPlace p ∈ V := by
    have := h (exampleEnum.symm p)
    rwa [exampleXUnit, Equiv.apply_symm_apply] at this
  have hc (m : ℕ) (i : Fin (m + 1)) (y : C₀(ℕ, ℝ)) :
      cZeroPut (E := fun m => LoneRow (m + 1)) m (rowPut i y) ∈ V := by
    let J := (cZeroPut (E := fun m => LoneRow (m + 1)) m).comp (rowPut i)
    have ht : V.comap J.toLinearMap = ⊤ :=
      eq_top_of_cZeroUnit_mem (hV.preimage J.continuous) fun k => hp ⟨m, i, k⟩
    exact (Submodule.eq_top_iff'.mp ht) y
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  refine hV.mem_of_tendsto (cZeroSum_expansion x)
    (Eventually.of_forall fun s => V.sum_mem fun m _ => ?_)
  have he : x.1 m = ∑ i, rowPut i (x.1 m i) := by
    refine PiLp.ext fun j => ?_
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · rw [rowPut_same]
    · exact fun i _ hi => rowPut_other hi.symm _
    · exact fun hj => absurd (Finset.mem_univ j) hj
  rw [he, map_sum]
  exact V.sum_mem fun i _ => hc m i _

/-- Domknięta podprzestrzeń Z zawierająca wektory jednostkowe jest całą przestrzenią. -/
theorem eq_top_of_exampleZUnit_mem {V : Submodule ℝ ExampleZ} (hV : IsClosed (V : Set ExampleZ))
    (h : ∀ n, exampleZUnit n ∈ V) : V = ⊤ := by
  have ht : V.comap exampleZEquiv.symm.toLinearMap = ⊤ :=
    eq_top_of_exampleXUnit_mem (hV.preimage exampleZEquiv.symm.continuous) h
  refine Submodule.eq_top_iff'.mpr fun z => ?_
  have hz := Submodule.eq_top_iff'.mp ht (exampleZEquiv z)
  change exampleZEquiv.symm (exampleZEquiv z) ∈ V at hz
  rwa [exampleZEquiv.symm_apply_apply] at hz

theorem norm_exampleZVal_le {z : ExampleZ} (hz : z ∈ exampleHZ) : ‖exampleZVal z‖ ≤ 1 := by
  have h := mem_exampleHZ_iff_val.mp hz
  refine closedConvexHull_min (t := Metric.closedBall (0 : ExampleX) 1) ?_
    (convex_closedBall _ _) Metric.isClosed_closedBall h |> mem_closedBall_zero_iff.mp
  rintro _ (rfl | ⟨n, rfl⟩)
  · exact Metric.mem_closedBall_self zero_le_one
  · exact mem_closedBall_zero_iff.mpr (norm_exampleXUnit n).le

theorem exampleHZ_dist_le {z z' : ExampleZ} (hz : z ∈ exampleHZ) (hz' : z' ∈ exampleHZ) :
    dist z z' ≤ 2 * √2 := by
  rw [dist_eq_norm]
  refine (exampleZ_norm_le _).trans ?_
  rw [map_sub, mul_comm]
  have := (norm_sub_le (exampleZVal z) (exampleZVal z')).trans
    (add_le_add (norm_exampleZVal_le hz) (norm_exampleZVal_le hz'))
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- diam_Z H ≤ 2√2 (wiersz 569). -/
theorem diam_exampleHZ_le : Metric.diam exampleHZ ≤ 2 * √2 :=
  Metric.diam_le_of_forall_dist_le (by positivity) fun _ hz _ hz' => exampleHZ_dist_le hz hz'

end Publication9.Revision20261222
