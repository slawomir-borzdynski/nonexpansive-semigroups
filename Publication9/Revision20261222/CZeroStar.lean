module

public import Publication9.Revision20261222.AUSTrees
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-! Przykład c₀ z wiersza 483 w Main-2026-12-22.tex. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty
namespace Publication9.Revision20261222

/-- Odczyt skończenie wielu współrzędnych. -/
def cZeroRead (s : Finset ℕ) : C₀(ℕ, ℝ) →L[ℝ] (s → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x i => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun x => by
      rw [one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
        x.toBCF.norm_coe_le_norm i

theorem cZero_finite_large (x : C₀(ℕ, ℝ)) {η : ℝ} (hη : 0 < η) :
    {i | η < ‖x i‖}.Finite := by
  have ht := (zero_at_infty x).norm
  rw [cocompact_eq_cofinite, norm_zero] at ht
  have hs : {i | ‖x i‖ < η} ∈ (cofinite : Filter ℕ) := ht.eventually (gt_mem_nhds hη)
  exact (mem_cofinite.mp hs).subset fun i hi => (show η < ‖x i‖ from hi).not_gt

theorem cZero_ausRadius {η : ℝ} (hη : 0 < η) : AUSRadius C₀(ℕ, ℝ) η 1 := by
  intro x hx
  let s := (cZero_finite_large x hη).toFinset
  let P := cZeroRead s
  refine ⟨P.ker, P.isClosed_ker, ?_, ?_⟩
  · let e := P.toLinearMap.quotKerEquivRange
    exact FiniteDimensional.of_injective e.toLinearMap e.injective
  intro y hy
  change ‖(x + y).toBCF‖ ≤ 1 + η
  apply (BoundedContinuousFunction.norm_le (by positivity : 0 ≤ 1 + η)).mpr
  intro i
  change ‖x i + y i‖ ≤ 1 + η
  by_cases hi : η < ‖x i‖
  · have his : i ∈ s := (cZero_finite_large x hη).mem_toFinset.mpr hi
    have hz : y i = 0 := congrFun (show P y = 0 from hy.1) (⟨i, his⟩ : s)
    rw [hz, add_zero]
    have hb : ‖x i‖ ≤ ‖x‖ := x.toBCF.norm_coe_le_norm i
    exact hb.trans (hx.le.trans (le_add_of_nonneg_right hη.le))
  · have hb : ‖y i‖ ≤ 1 := (y.toBCF.norm_coe_le_norm i).trans hy.2
    exact (norm_add_le _ _).trans ((add_le_add (le_of_not_gt hi) hb).trans_eq (add_comm _ _))

theorem hasStar_cZero : HasStar C₀(ℕ, ℝ) := by
  exact hasStar_of_ausRadius fun _ hη => ⟨1, zero_lt_one, cZero_ausRadius hη⟩

theorem cZero_rf0InvLR {D : Set C₀(ℕ, ℝ)} (hn : D.Nonempty) (hw : WeaklyCompact D)
    (hc : Convex ℝ D) : HasRF0InvLR D := by
  exact rf0InvLR_of_hasStar hn hw hc hasStar_cZero

end Publication9.Revision20261222
