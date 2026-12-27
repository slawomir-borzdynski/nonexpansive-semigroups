module

public import Publication9.Basic
public import Publication9.Vendor.OpenAI.AdaptiveConvexPrefix

/-! Analytic tools for adaptive averaging, without weak metrizability. -/

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped BigOperators

namespace Publication9

variable {X B : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Nonnegative coefficients on the entire given finite family. -/
theorem finite_convex_weights {n : ℕ} (u : Fin n → X) {y : X}
    (hy : y ∈ convexHull ℝ (range u)) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i • u i) = y := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hy
  obtain ⟨s, w, hw, hw1, hwy⟩ := hy
  let β : Fin n → ℝ := fun i => if i ∈ s then w i else 0
  have hsum : (∑ i, β i) = ∑ i ∈ s, w i := by
    simp [β]
  have hvec : (∑ i, β i • u i) = ∑ i ∈ s, w i • u i := by
    simp [β, ite_smul]
  refine ⟨β, ?_, hsum.trans hw1, ?_⟩
  · intro i
    by_cases hi : i ∈ s
    · simpa [β, hi] using hw i hi
    · simp [β, hi]
  · rw [hvec, ← s.affineCombination_eq_linear_combination u w hw1]
    exact hwy

/-- Perturb all coefficients, retaining the whole original family. -/
theorem positive_weights_near_convex_average {n : ℕ} (u : Fin n → X)
    (β : Fin n → ℝ) (hβ : ∀ i, 0 ≤ β i) (hβ1 : (∑ i, β i) = 1)
    (x : X) (ε : ℝ) (hnear : ‖(∑ i, β i • u i) - x‖ < ε) :
    ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      ‖(∑ i, w i • u i) - x‖ < ε := by
  have hn : n ≠ 0 := by
    intro hn
    subst n
    simp at hβ1
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let w : ℝ → Fin n → ℝ := fun t i => (1 - t) * β i + t / n
  have hcont : Continuous (fun t : ℝ => ‖(∑ i, w t i • u i) - x‖) := by
    dsimp [w]
    fun_prop
  have hzero : ‖(∑ i, w 0 i • u i) - x‖ < ε := by
    simpa [w] using hnear
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖(∑ i, w t i • u i) - x‖ < ε :=
    have he0 : ∀ᶠ t : ℝ in 𝓝 0, ‖(∑ i, w t i • u i) - x‖ < ε :=
      hcont.tendsto 0 (isOpen_Iio.mem_nhds hzero)
    he0.filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hl : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, htpos, htlt⟩ := (he.and (hp.and hl)).exists
  refine ⟨w t, ?_, ?_, ht⟩
  · intro i
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hβ i))
      (div_pos htpos hnR)
  · dsimp [w]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hβ1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring

theorem positive_weights_of_near_convexHull {n : ℕ} (u : Fin n → X) {x y : X}
    (hy : y ∈ convexHull ℝ (range u)) {ε : ℝ} (hnear : ‖y - x‖ < ε) :
    ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      ‖(∑ i, w i • u i) - x‖ < ε := by
  obtain ⟨β, hβ, hβ1, rfl⟩ := finite_convex_weights u hy
  exact positive_weights_near_convex_average u β hβ hβ1 x ε hnear

/-- A quantitative separator; its scale is retained rather than normalized. -/
theorem separator_of_avoids_ball (C : Set X) (hC : C.Nonempty)
    (hc : Convex ℝ C) (x : X) (ε : ℝ) (hε : 0 < ε)
    (havoid : ∀ y ∈ C, ε ≤ ‖y - x‖) :
    ∃ f : StrongDual ℝ X, 0 < ‖f‖ ∧
      ∀ y ∈ C, (ε / 2) * ‖f‖ ≤ f (y - x) := by
  have hdisj : Disjoint (Metric.ball x ε) C := by
    apply Set.disjoint_left.mpr
    intro y hy hyC
    exact (not_lt_of_ge (havoid y hyC)) (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  obtain ⟨f, a, hball, hsep⟩ :=
    geometric_hahn_banach_open (convex_ball x ε) Metric.isOpen_ball hc hdisj
  have hf : f ≠ 0 := by
    intro hzero
    obtain ⟨y, hy⟩ := hC
    have h1 := hball x (Metric.mem_ball_self hε)
    have h2 := hsep y hy
    simp only [hzero, zero_apply] at h1 h2
    linarith
  have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
  obtain ⟨v, hv, hfv⟩ := f.exists_lt_apply_of_lt_opNorm (half_lt_self hfn)
  obtain ⟨v, hv, hfv⟩ : ∃ v : X, ‖v‖ < 1 ∧ ‖f‖ / 2 < f v := by
    rcases lt_or_ge (f v) 0 with hneg | hpos
    · refine ⟨-v, by simpa using hv, ?_⟩
      simpa only [map_neg, Real.norm_eq_abs, abs_of_neg hneg] using hfv
    · exact ⟨v, hv, by simpa only [Real.norm_eq_abs, abs_of_nonneg hpos] using hfv⟩
  have hvball : x + ε • v ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hε]
    nlinarith
  have hvsep := hball (x + ε • v) hvball
  simp only [map_add, map_smul, smul_eq_mul] at hvsep
  refine ⟨f, hfn, ?_⟩
  intro y hy
  have hysep := hsep y hy
  rw [map_sub]
  nlinarith

/-- Finitely many scalar tests can be imposed on a legal next candidate. -/
theorem exists_next_with_small_tests (z : B → X) (L : Set (List B))
    (x : X) (l : List B)
    (hnext : x ∈ WeakClosure {y | ∃ b, l ++ [b] ∈ L ∧ z b = y})
    {n : ℕ} (f : Fin n → StrongDual ℝ X) (δ : Fin n → ℝ)
    (hδ : ∀ i, 0 < δ i) :
    ∃ b, l ++ [b] ∈ L ∧ ∀ i, |f i (z b - x)| < δ i := by
  let U : Set (WeakSpace ℝ X) :=
    ⋂ i, {w | |f i ((toWeakSpace ℝ X).symm w - x)| < δ i}
  have hcont (i : Fin n) : Continuous
      (fun w : WeakSpace ℝ X => |f i ((toWeakSpace ℝ X).symm w - x)|) := by
    simp_rw [map_sub]
    exact ((WeakBilin.eval_continuous (topDualPairing ℝ X).flip (f i)).sub
      continuous_const).abs
  have hU : IsOpen U := isOpen_iInter_of_finite (fun i =>
    isOpen_lt (hcont i) continuous_const)
  have hxU : toWeakSpace ℝ X x ∈ U := by
    simp only [U, mem_iInter, mem_ofPred_eq, LinearEquiv.symm_apply_apply,
      sub_self, map_zero, abs_zero]
    exact hδ
  have hw : toWeakSpace ℝ X x ∈
      closure (toWeakSpace ℝ X '' {y | ∃ b, l ++ [b] ∈ L ∧ z b = y}) := hnext
  obtain ⟨w, hwU, y, ⟨b, hb, hby⟩, hyw⟩ :=
    mem_closure_iff.mp hw U hU hxU
  refine ⟨b, hb, ?_⟩
  intro i
  have hi := mem_iInter.mp hwU i
  change |f i ((toWeakSpace ℝ X).symm w - x)| < δ i at hi
  simpa only [← hyw, LinearEquiv.symm_apply_apply, ← hby] using hi

end Publication9
