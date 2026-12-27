module

public import Publication9.Algebra
public import Publication9.AdaptiveSequence
public import Publication9.AdaptiveCompactness

/-! Full proof of Main.tex `lem:adaptive-selection`.
No weak metrizability, separability, or restriction on admissible histories.
-/

@[expose] public section

noncomputable section
open Set
open scoped BigOperators

namespace Publication9

variable {X B : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Exact adaptive list hypothesis: admissible extensions may depend on the
entire previous list. -/
theorem adaptive_finite_averaging
    (K : Set X) (hK : WeaklyCompact K) (x : X) (_hx : x ∈ K)
    (z : B → X) (hz : ∀ b, z b ∈ K) (L : Set (List B))
    (hempty : [] ∈ L)
    (hnext : ∀ l ∈ L, x ∈ WeakClosure {y | ∃ b, l ++ [b] ∈ L ∧ z b = y})
    (ε : ℝ) (hε : 0 < ε) :
    ∃ l ∈ L, ∃ w : Fin l.length → ℝ,
      (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
        ‖(∑ i, w i • z (l.get i)) - x‖ < ε := by
  classical
  by_contra hnone
  have havoid : ∀ {n : ℕ} (b : Fin n → B), List.ofFn b ∈ L →
      ∀ y ∈ convexHull ℝ (range (z ∘ b)), ε ≤ ‖y - x‖ := by
    intro n b hb y hy
    by_contra hdist
    have hwitness := positive_weights_of_near_convexHull (z ∘ b) hy
      (lt_of_not_ge hdist)
    apply hnone
    refine ⟨List.ofFn b, hb, ?_⟩
    obtain ⟨w, hw, hw1, hnear⟩ := hwitness
    let e : Fin (List.ofFn b).length ≃ Fin n := finCongr List.length_ofFn
    refine ⟨fun i => w (e i), fun i => hw (e i), (e.sum_comp w).trans hw1, ?_⟩
    have heq : (∑ i : Fin (List.ofFn b).length, w (e i) • z ((List.ofFn b).get i)) =
        ∑ i : Fin n, w i • z (b i) := by
      calc
        _ = ∑ i : Fin (List.ofFn b).length, w (e i) • z (b (e i)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [List.get_ofFn]
          rfl
        _ = _ := e.sum_comp (fun i => w i • z (b i))
    rw [heq]
    exact hnear
  obtain ⟨b, f, _, hf, hsep, hsmall⟩ :=
    AdaptiveAveraging.exists_triangular_sequence z L hempty x ε hε hnext havoid
  exact no_triangular_sequence_in_weaklyCompact K hK (fun n => z (b n))
    (fun n => hz (b n)) x ε hε f hf hsep hsmall

end Publication9
