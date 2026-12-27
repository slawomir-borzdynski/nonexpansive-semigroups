module

public import Publication9.Basic

/-! Finite-codimensional approximation for the alternative proof of Proposition 4.7. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {u : ℕ → X}

theorem tendsto_of_weakTendsto_finite [FiniteDimensional ℝ X] {x : X}
    (hu : WeakTendsto u atTop x) : Tendsto u atTop (𝓝 x) := by
  let e := (toWeakSpace ℝ X).symm
  have : FiniteDimensional ℝ (WeakSpace ℝ X) :=
    FiniteDimensional.of_injective e.toLinearMap e.injective
  exact (e.toLinearMap.continuous_of_finiteDimensional.tendsto (toWeakSpace ℝ X x)).comp hu

def submoduleBall (Y : Submodule ℝ X) : Set X := {y | y ∈ Y ∧ ‖y‖ ≤ 1}

/-- Scaling the approximation back into
the ball at most doubles the error. -/
theorem exists_near_submoduleBall (Y : Submodule ℝ X) {x y : X} (hx : ‖x‖ ≤ 1)
    (hy : y ∈ Y) : ∃ v ∈ submoduleBall Y, dist x v ≤ 2 * dist x y := by
  let a := 1 + dist x y
  have ha : 0 < a := add_pos_of_pos_of_nonneg zero_lt_one dist_nonneg
  let v := a⁻¹ • y
  have hv : ‖v‖ ≤ 1 := by
    rw [show v = a⁻¹ • y from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
      inv_mul_le_iff₀ ha, mul_one]
    have h : ‖y‖ ≤ ‖x‖ + dist x y := by
      simpa only [dist_zero_left] using dist_triangle (0 : X) x y
    exact h.trans (add_le_add hx le_rfl)
  refine ⟨v, ⟨Y.smul_mem _ hy, hv⟩, ?_⟩
  have he : y - v = dist x y • v := by
    have h : (1 + dist x y) • v = y := smul_inv_smul₀ ha.ne' y
    rw [add_smul, one_smul] at h
    exact sub_eq_iff_eq_add'.mpr h.symm
  have hd : dist y v ≤ dist x y := by
    rw [dist_eq_norm y v, he, norm_smul, Real.norm_of_nonneg dist_nonneg]
    exact mul_le_of_le_one_right dist_nonneg hv
  rw [two_mul]
  exact (dist_triangle x y v).trans (add_le_add le_rfl hd)

theorem infDist_submoduleBall_le (Y : Submodule ℝ X) {x : X} (hx : ‖x‖ ≤ 1) :
    Metric.infDist x (submoduleBall Y) ≤ 2 * ‖Y.mkQL x‖ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have he : ‖Y.mkQL x‖ = Metric.infDist x (Y : Set X) :=
    QuotientAddGroup.norm_mk (S := Y.toAddSubgroup) x
  rw [he]
  obtain ⟨y, hy, hd⟩ := (Metric.infDist_lt_iff
    (show (Y : Set X).Nonempty from ⟨0, Y.zero_mem⟩)).mp
      (lt_add_of_pos_right (Metric.infDist x (Y : Set X)) (half_pos hε))
  obtain ⟨v, hv, hl⟩ := exists_near_submoduleBall Y hx hy
  exact (Metric.infDist_le_dist_of_mem hv).trans (hl.trans (by linarith))

theorem tendsto_infDist_submoduleBall (Y : Submodule ℝ X) [IsClosed (Y : Set X)]
    [FiniteDimensional ℝ (X ⧸ Y)] (hu : WeakTendsto u atTop 0) (hb : ∀ n, ‖u n‖ ≤ 1) :
    Tendsto (fun n => Metric.infDist (u n) (submoduleBall Y)) atTop (𝓝 0) := by
  have hq : WeakTendsto (Y.mkQL ∘ u) atTop 0 := by
    have h := ((WeakSpace.map Y.mkQL).continuous.tendsto (toWeakSpace ℝ X 0)).comp hu
    rw [map_zero, map_zero] at h
    unfold WeakTendsto
    rw [map_zero]
    exact h
  have ht := (tendsto_of_weakTendsto_finite hq).norm.const_mul (2 : ℝ)
  rw [norm_zero, mul_zero] at ht
  exact squeeze_zero (fun _ => Metric.infDist_nonneg)
    (fun n => infDist_submoduleBall_le Y (hb n)) ht

end Publication9.Revision20261222
