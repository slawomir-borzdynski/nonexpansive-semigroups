module

public import Publication9.AdaptiveTools

/-! Weak compactness excludes a uniformly separated triangular sequence. -/

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped BigOperators

namespace Publication9

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem no_triangular_sequence_in_weaklyCompact
    (K : Set X) (hK : WeaklyCompact K) (u : ℕ → X) (hu : ∀ n, u n ∈ K)
    (x : X) (ε : ℝ) (hε : 0 < ε) (f : ℕ → StrongDual ℝ X)
    (hf : ∀ n, 0 < ‖f n‖)
    (hsep : ∀ i j, j ≤ i → ε / 2 * ‖f i‖ ≤ f i (u j - x))
    (hsmall : ∀ i j, i < j → |f i (u j - x)| ≤ ε / 4 * ‖f i‖) : False := by
  have hK' : IsCompact (toWeakSpace ℝ X '' K) := hK
  have hmap : Filter.map (fun n : ℕ => toWeakSpace ℝ X (u n)) atTop ≤
      𝓟 (toWeakSpace ℝ X '' K) := by
    rw [Filter.le_principal_iff]
    change ∀ᶠ n : ℕ in atTop, toWeakSpace ℝ X (u n) ∈ toWeakSpace ℝ X '' K
    exact Filter.Eventually.of_forall (fun n => ⟨u n, hu n, rfl⟩)
  obtain ⟨_, ⟨a, haK, rfl⟩, hcluster⟩ := hK'.exists_mapClusterPt hmap
  have hclosed : IsClosed (toWeakSpace ℝ X '' closure (convexHull ℝ (range u))) := by
    rw [(convex_convexHull ℝ (range u)).toWeakSpace_closure ℝ]
    exact isClosed_closure
  have haHull : a ∈ closure (convexHull ℝ (range u)) := by
    have hh := hclosed.mem_of_mapClusterPt hcluster (Filter.Eventually.of_forall
      (fun n => ⟨u n, subset_closure (subset_convexHull ℝ _ (mem_range_self n)), rfl⟩))
    obtain ⟨y, hy, heq⟩ := hh
    simpa only [(toWeakSpace ℝ X).injective heq] using hy
  obtain ⟨N, hN, β, hβ, hβ1, hnear⟩ :=
    OAI.ReflexiveFixedPoints.closure_convexHull_range_exists_prefix u haHull
      (show 0 < ε / 8 by linarith)
  let avg : X := ∑ i : Fin N, β i • u i
  have havg : avg ∈ convexHull ℝ (range (fun i : Fin N => u i)) :=
    mem_convexHull_of_exists_fintype β (fun i : Fin N => u i) hβ hβ1
      (fun i => mem_range_self i) rfl
  have hhalf : convexHull ℝ (range (fun i : Fin N => u i)) ⊆
      {y | ε / 2 * ‖f N‖ + f N x ≤ f N y} := by
    apply convexHull_min
    · rintro y ⟨i, rfl⟩
      have hh := hsep N i (Nat.le_of_lt i.isLt)
      rw [map_sub] at hh
      change ε / 2 * ‖f N‖ + f N x ≤ f N (u i)
      linarith
    · exact (convex_Ici (ε / 2 * ‖f N‖ + f N x)).linear_preimage (f N).toLinearMap
  have havgBound : ε / 2 * ‖f N‖ ≤ f N (avg - x) := by
    have hh := hhalf havg
    change ε / 2 * ‖f N‖ + f N x ≤ f N avg at hh
    rw [map_sub]
    linarith
  let g : WeakSpace ℝ X → ℝ :=
    fun w => |f N ((toWeakSpace ℝ X).symm w - x)|
  have hg : Continuous g := by
    dsimp [g]
    simp_rw [map_sub]
    exact ((WeakBilin.eval_continuous (topDualPairing ℝ X).flip (f N)).sub
      continuous_const).abs
  have haBound : |f N (a - x)| ≤ ε / 4 * ‖f N‖ := by
    have hh := (isClosed_le hg continuous_const).mem_of_mapClusterPt hcluster
      (eventually_atTop.mpr ⟨N + 1, fun j hj => by
        change g (toWeakSpace ℝ X (u j)) ≤ ε / 4 * ‖f N‖
        simpa only [g, LinearEquiv.symm_apply_apply] using hsmall N j (by omega)⟩)
    change g (toWeakSpace ℝ X a) ≤ ε / 4 * ‖f N‖ at hh
    simpa only [g, LinearEquiv.symm_apply_apply] using hh
  have hdiff : |f N (avg - a)| < ‖f N‖ * (ε / 8) := by
    have hb := (f N).le_opNorm (avg - a)
    rw [Real.norm_eq_abs] at hb
    exact hb.trans_lt (mul_lt_mul_of_pos_left hnear (hf N))
  have h1 := le_abs_self (f N (a - x))
  have h2 := le_abs_self (f N (avg - a))
  rw [map_sub] at havgBound haBound hdiff h1 h2
  nlinarith [hf N]

end Publication9
