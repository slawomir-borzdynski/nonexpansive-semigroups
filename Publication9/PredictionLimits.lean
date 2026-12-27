module

public import Publication9.PredictionColourings
public import Publication9.WeakCurveLimits

/-! Weak prediction limits are norm-continuous in the finite weight parameter;
the midpoint test set is norm-compact and is fixed before the next candidate. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators NNReal
namespace Publication9
variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X} {n : ℕ}

namespace PredictionData

def lipConstant (D : PredictionData K n ι) : ℝ≥0 :=
  ⟨colouringMeasure.real (D.partition.cell D.active) * n,
    mul_nonneg measureReal_nonneg (Nat.cast_nonneg _)⟩

omit [NormedSpace ℝ X] in
theorem prior_reference_le_one (D : PredictionData K n ι) (hd : Metric.diam K = 1) :
    ∀ ξ j, ‖D.prior j - D.reference ξ D.active‖ ≤ 1 := by
  have hb : Bornology.IsBounded K := by
    by_contra hb
    have hz := Metric.diam_eq_zero_of_unbounded hb
    rw [hd] at hz
    norm_num at hz
  intro ξ j
  simpa only [dist_eq_norm, hd] using
    Metric.dist_le_diam_of_mem hb (D.prior_mem j) (D.reference_mem ξ D.active)

/- The exact l¹-weight bound implies a Lipschitz bound for the finite product metric. -/
omit [NormedSpace ℝ X] in
theorem lipschitz_of_bound (D : PredictionData K n ι) (q : PredictionWeights n → X)
    (hb : ∀ θ θ', ‖q θ - q θ'‖ ≤ colouringMeasure.real (D.partition.cell D.active) *
      ∑ j, |θ.val j - θ'.val j|) : LipschitzWith D.lipConstant q := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro θ θ'
  have hs : ∑ j, |θ.val j - θ'.val j| ≤ (n : ℝ) * dist θ θ' := by
    calc
      _ ≤ ∑ _j : Fin n, dist θ θ' := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [Real.dist_eq, Subtype.dist_eq] using dist_le_pi_dist θ.val θ'.val j
      _ = _ := by simp
  rw [dist_eq_norm]
  change ‖q θ - q θ'‖ ≤
    (colouringMeasure.real (D.partition.cell D.active) * (n : ℝ)) * dist θ θ'
  calc
    _ ≤ colouringMeasure.real (D.partition.cell D.active) * ((n : ℝ) * dist θ θ') :=
      (hb θ θ').trans (mul_le_mul_of_nonneg_left hs
        (show 0 ≤ colouringMeasure.real (D.partition.cell D.active) from measureReal_nonneg))
    _ = _ := (mul_assoc _ _ _).symm


/-- Choose all weak limits after applying the nonlinear response, then pass the
uniform distance bounds to the limits. No weak continuity is used. -/
theorem exists_limit (D : PredictionData K n ι) (hc : Convex ℝ K) (hw : WeaklyCompact K)
    (hdiam : ∀ ξ j, ‖D.prior j - D.reference ξ D.active‖ ≤ 1)
    (A : ColourResponse K) (ω : Ultrafilter ι) :
    ∃ q : PredictionWeights n → X, (∀ θ, q θ ∈ K) ∧
      (∀ θ, WeakTendsto (fun ξ => (A.toFun (D.colouring hc θ ξ)).val) (ω : Filter ι) (q θ)) ∧
      (∀ θ θ', ‖q θ - q θ'‖ ≤ colouringMeasure.real (D.partition.cell D.active) *
        ∑ j, |θ.val j - θ'.val j|) ∧ LipschitzWith D.lipConstant q := by
  choose q hq hlim using fun θ : PredictionWeights n =>
    hw.exists_weak_ultrafilter_limit (fun ξ => (A.toFun (D.colouring hc θ ξ)).val)
      (fun ξ => (A.toFun (D.colouring hc θ ξ)).property) ω
  have hb (θ θ' : PredictionWeights n) : ‖q θ - q θ'‖ ≤
      colouringMeasure.real (D.partition.cell D.active) * ∑ j, |θ.val j - θ'.val j| := by
    apply norm_sub_le_of_weakTendsto (hlim θ) (hlim θ')
    apply Eventually.of_forall
    intro ξ
    calc
      _ = dist (A.toFun (D.colouring hc θ ξ)) (A.toFun (D.colouring hc θ' ξ)) := by
        rw [Subtype.dist_eq, dist_eq_norm]
      _ ≤ dist (D.colouring hc θ ξ) (D.colouring hc θ' ξ) := by
        simpa using A.nonexpansive.dist_le_mul (D.colouring hc θ ξ) (D.colouring hc θ' ξ)
      _ ≤ _ := D.colouring_dist_le hc hdiam θ θ' ξ
  exact ⟨q, hq, hlim, hb, D.lipschitz_of_bound q hb⟩

end PredictionData

/-- The compact test set Q_b, parameterised before the next candidate is chosen. -/
def predictionTestSet (q : PredictionWeights n → X) (γ : Icc (0 : ℝ) 1 → X) : Set X :=
  range (fun z : PredictionWeights n × Icc (0 : ℝ) 1 => (1 / 2 : ℝ) • (q z.1 + γ z.2))

theorem predictionTestSet_isCompact (q : PredictionWeights n → X)
    (γ : Icc (0 : ℝ) 1 → X) (hq : Continuous q) (hγ : Continuous γ) :
    IsCompact (predictionTestSet q γ) := by
  let : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  apply isCompact_range
  fun_prop

theorem predictionTestSet_nonempty (q : PredictionWeights n → X)
    (γ : Icc (0 : ℝ) 1 → X) : (predictionTestSet q γ).Nonempty := by
  exact ⟨_, ⟨(Classical.choice (inferInstance : Nonempty (PredictionWeights n)),
    ⟨0, by constructor <;> norm_num⟩), rfl⟩⟩

theorem predictionTestSet_subset (hc : Convex ℝ K) (q : PredictionWeights n → X)
    (γ : Icc (0 : ℝ) 1 → X) (hq : ∀ θ, q θ ∈ K) (hγ : ∀ t, γ t ∈ K) :
    predictionTestSet q γ ⊆ K := by
  rintro _ ⟨⟨θ, t⟩, rfl⟩
  have hm := hc (hq θ) (hγ t) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simpa only [smul_add] using hm

/-- Concrete prediction data give the norm-compact Q⊆K needed by candidate selection. -/
theorem exists_prediction_compact (D : PredictionData K n ι) (hc : Convex ℝ K)
    (hw : WeaklyCompact K) (hd : Metric.diam K = 1) (A : ColourResponse K)
    (ω : Ultrafilter ι) (γ : Icc (0 : ℝ) 1 → X) (hγ : Continuous γ)
    (hγK : ∀ t, γ t ∈ K) :
    ∃ q : PredictionWeights n → X, (∀ θ, q θ ∈ K) ∧
      (∀ θ, WeakTendsto (fun ξ => (A.toFun (D.colouring hc θ ξ)).val) (ω : Filter ι) (q θ)) ∧
      (∀ θ θ', ‖q θ - q θ'‖ ≤ colouringMeasure.real (D.partition.cell D.active) *
        ∑ j, |θ.val j - θ'.val j|) ∧ LipschitzWith D.lipConstant q ∧
      IsCompact (predictionTestSet q γ) ∧ (predictionTestSet q γ).Nonempty ∧
      predictionTestSet q γ ⊆ K := by
  obtain ⟨q, hq, hlim, hb, hlip⟩ := D.exists_limit hc hw (D.prior_reference_le_one hd) A ω
  exact ⟨q, hq, hlim, hb, hlip, predictionTestSet_isCompact q γ hlip.continuous hγ,
    predictionTestSet_nonempty q γ, predictionTestSet_subset hc q γ hq hγK⟩

end Publication9
