module

public import Publication9.Revision20261222.ExampleCurve
public import Publication9.Revision20261222.NormalRetraction

/-! Sympleks H w c₀ z początku przykładu 4.10 w redakcji Main.tex z 25 XII 2026.
Przestrzeń c₀ spełnia (*) według `hasStar_cZero`, a H nie ma normalnej struktury.
Współrzędne numerujemy od zera. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty
namespace Publication9.Revision20261222

theorem exampleHZero_dist_le {x y : C₀(ℕ, ℝ)} (hx : x ∈ exampleHZero) (hy : y ∈ exampleHZero) :
    dist x y ≤ 1 := by
  rw [mem_exampleHZero_iff] at hx hy
  rw [dist_eq_norm]
  refine cZero_norm_le zero_le_one fun n => ?_
  change |x n - y n| ≤ 1
  rw [abs_le]
  constructor <;> linarith [hx.1 n, hy.1 n, subWeights_le_one hx n, subWeights_le_one hy n]

/-- Oszacowanie ‖y − eₙ‖ ≥ 1 − yₙ. -/
theorem one_sub_le_dist_cZeroUnit (y : C₀(ℕ, ℝ)) (n : ℕ) : 1 - y n ≤ dist y (cZeroUnit n) := by
  have h : |y n - cZeroUnit n n| ≤ ‖y - cZeroUnit n‖ := cZero_abs_le (y - cZeroUnit n) n
  rw [cZeroUnit_apply, ite_eq_left rfl] at h
  rw [dist_eq_norm]
  linarith [neg_abs_le (y n - 1)]

theorem isLUB_dist_exampleHZero {y : C₀(ℕ, ℝ)} (hy : y ∈ exampleHZero) :
    IsLUB (dist y '' exampleHZero) 1 := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact exampleHZero_dist_le hy hx
  · have ht : Tendsto (fun n => 1 - y n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (cZero_tendsto y)
    rw [sub_zero] at ht
    exact le_of_tendsto' ht fun n => (one_sub_le_dist_cZeroUnit y n).trans
      (hb (mem_image_of_mem _ (mem_nullSimplex_self _ n)))

/-- diam H = 1 w c₀. -/
theorem diam_exampleHZero : Metric.diam exampleHZero = 1 := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one
    fun x hx y hy => exampleHZero_dist_le hx hy) ?_
  refine (isLUB_dist_exampleHZero (zero_mem_nullSimplex _)).2 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact Metric.dist_le_diam_of_mem weaklyCompact_exampleHZero.isBounded
    (zero_mem_nullSimplex _) hx

/-- Każdy punkt H jest diametralny w c₀. -/
theorem isDiametral_exampleHZero {y : C₀(ℕ, ℝ)} (hy : y ∈ exampleHZero) :
    IsDiametral exampleHZero y :=
  ⟨hy, diam_exampleHZero ▸ isLUB_dist_exampleHZero hy⟩

/-- H nie ma normalnej struktury, choć c₀ spełnia (*). -/
theorem not_hasNormalStructure_exampleHZero : ¬ HasNormalStructure exampleHZero := by
  intro h
  obtain ⟨y, hy, hn⟩ := h _ Subset.rfl weaklyCompact_exampleHZero.isClosed
    (convex_nullSimplex _) (by rw [diam_exampleHZero]; exact zero_lt_one)
  exact hn (isDiametral_exampleHZero hy)

end Publication9.Revision20261222
