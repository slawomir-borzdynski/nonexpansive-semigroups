module

public import Publication9.Basic

/-! The subprobability simplex and the active prediction colour. -/

@[expose] public section
noncomputable section
open Set Topology
open scoped BigOperators
namespace Publication9

def predictionWeightSet (n : ℕ) : Set (Fin n → ℝ) :=
  {θ | (∀ j, 0 ≤ θ j) ∧ ∑ j, θ j ≤ 1}

abbrev PredictionWeights (n : ℕ) := predictionWeightSet n

theorem predictionWeightSet_isCompact (n : ℕ) : IsCompact (predictionWeightSet n) := by
  have hclosed : IsClosed (predictionWeightSet n) := by
    change IsClosed ({θ : Fin n → ℝ | ∀ j, 0 ≤ θ j} ∩ {θ | ∑ j, θ j ≤ 1})
    refine IsClosed.inter ?_ (isClosed_le (by fun_prop) continuous_const)
    have heq : {θ : Fin n → ℝ | ∀ j, 0 ≤ θ j} = ⋂ j, {θ | 0 ≤ θ j} := by ext; simp
    rw [heq]
    exact isClosed_iInter (fun j => isClosed_le continuous_const (continuous_apply j))
  apply (isCompact_Icc : IsCompact (Icc (0 : Fin n → ℝ) 1)).of_isClosed_subset hclosed
  intro θ hθ
  refine ⟨hθ.1, ?_⟩
  intro j
  exact (Finset.single_le_sum (fun i _ => hθ.1 i) (Finset.mem_univ j)).trans hθ.2

instance (n : ℕ) : CompactSpace (PredictionWeights n) :=
  isCompact_iff_compactSpace.mp (predictionWeightSet_isCompact n)

instance (n : ℕ) : Nonempty (PredictionWeights n) :=
  ⟨⟨0, by simp [predictionWeightSet]⟩⟩

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X} {n : ℕ}

def predictionColour (θ : PredictionWeights n) (y : Fin n → X) (c : X) : X :=
  (1 - ∑ j, θ.val j) • c + ∑ j, θ.val j • y j

theorem predictionColour_mem (hc : Convex ℝ K) (θ : PredictionWeights n)
    (y : Fin n → X) (hy : ∀ j, y j ∈ K) {c : X} (hcK : c ∈ K) :
    predictionColour θ y c ∈ K := by
  let w : Fin (n + 1) → ℝ := Fin.cons (1 - ∑ j, θ.val j) θ.val
  let z : Fin (n + 1) → X := Fin.cons c y
  have hnonneg : ∀ i, 0 ≤ w i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact sub_nonneg.mpr θ.property.2
    · exact θ.property.1 j
  have hsum : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_succ]
  have hz : ∀ i, z i ∈ K := by
    intro i
    exact Fin.cases hcK hy i
  have hm := hc.sum_mem (t := Finset.univ) (w := w) (z := z)
    (fun i _ => hnonneg i) hsum (fun i _ => hz i)
  simpa only [predictionColour, Fin.sum_univ_succ, w, z, Fin.cons_zero, Fin.cons_succ] using hm

theorem predictionColour_centered (θ : PredictionWeights n) (y : Fin n → X) (c : X) :
    predictionColour θ y c = c + ∑ j, θ.val j • (y j - c) := by
  unfold predictionColour
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, one_smul]
  abel

theorem predictionColour_dist_le (θ θ' : PredictionWeights n) (y : Fin n → X) (c : X)
    (hy : ∀ j, ‖y j - c‖ ≤ 1) :
    ‖predictionColour θ y c - predictionColour θ' y c‖ ≤ ∑ j, |θ.val j - θ'.val j| := by
  rw [predictionColour_centered, predictionColour_centered]
  have heq : (c + ∑ j, θ.val j • (y j - c)) - (c + ∑ j, θ'.val j • (y j - c)) =
      ∑ j, (θ.val j - θ'.val j) • (y j - c) := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    abel
  rw [heq]
  calc
    _ ≤ ∑ j, ‖(θ.val j - θ'.val j) • (y j - c)‖ := norm_sum_le _ _
    _ ≤ ∑ j, |θ.val j - θ'.val j| := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hy j)

end Publication9
