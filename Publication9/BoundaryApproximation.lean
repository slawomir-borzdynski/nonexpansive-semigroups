module
public import Publication9.BoundaryAverages
public import Publication9.WeakCurveLimits

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators
namespace Publication9
variable {X : Type} [NormedAddCommGroup X] {K : Set X}

namespace Colouring
/-- A constant cell assignment represents the constant colouring. -/
theorem ofIndex_const (P : ColourPartition) (x : K) :
    ofIndex P (fun _ => x.val) (fun _ => x.property) = const x := by
  apply Subtype.ext
  change simpleColourL1 _ = simpleColourL1 _
  congr 1
end Colouring

namespace ColourPartition.WeightedSubdivision
variable {P : ColourPartition} (D : WeightedSubdivision P)

/-- Selecting the same reference values outside a prefix preserves a uniform cellwise bound. -/
theorem boundary_colourings_dist_le (t : ℝ) (v w z : Fin P.size → X)
    (hv : ∀ i, v i ∈ K) (hw : ∀ i, w i ∈ K) (hz : ∀ i, z i ∈ K)
    (τ : ℝ) (hτ : 0 ≤ τ) (hvw : ∀ i, ‖v i - w i‖ ≤ τ) :
    dist (Colouring.ofIndex P (D.boundaryValues t v z) (D.boundaryValues_mem t v z hv hz))
      (Colouring.ofIndex P (D.boundaryValues t w z) (D.boundaryValues_mem t w z hw hz)) ≤ τ := by
  rw [Colouring.ofIndex_dist]
  calc
    _ ≤ ∑ i, colouringMeasure.real (P.cell i) * τ := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
      unfold boundaryValues
      split_ifs
      · exact hvw i
      · simpa only [sub_self, norm_zero] using hτ
    _ = τ := by rw [← Finset.sum_mul, P.cell_real_sum, one_mul]

variable [NormedSpace ℝ X] [CompleteSpace X]
theorem average_fine_switch_dist_le (hK : Convex ℝ K) (t : ℝ) (ht : D.IsBoundary t)
    (v : D.Label → X) (z : Fin P.size → X) (hv : ∀ b, v b ∈ K) (hz : ∀ i, z i ∈ K)
    (x : K) (τ : ℝ) (hτ : 0 ≤ τ) (hm : ∀ i, ‖D.means v i - x.val‖ ≤ τ) :
    dist (Colouring.average P hK (Colouring.switch t (Colouring.ofIndex D.partition (D.values v)
      (fun k => hv (D.labelEquiv.symm k))) (Colouring.ofIndex P z hz)))
      (Colouring.switch t (Colouring.const x) (Colouring.ofIndex P z hz)) ≤ τ := by
  erw [D.average_fine_switch_boundary hK t ht v z hv hz]
  rw [← Colouring.ofIndex_const P x, D.switch_coarse_boundary t ht]
  exact D.boundary_colourings_dist_le t (D.means v) (fun _ => x.val) z
    (D.means_mem hK v hv) (fun _ => x.property) hz τ hτ hm

theorem response_boundary_error_le (R : ColourResponse K) (hK : Convex ℝ K)
    (t : ℝ) (ht : D.IsBoundary t) (v : D.Label → X) (z : Fin P.size → X)
    (hv : ∀ b, v b ∈ K) (hz : ∀ i, z i ∈ K) (x : K) (τ : ℝ)
    (hτ : 0 ≤ τ) (hm : ∀ i, ‖D.means v i - x.val‖ ≤ τ) :
    ‖(R.toFun (Colouring.average P hK (Colouring.switch t
      (Colouring.ofIndex D.partition (D.values v) (fun k => hv (D.labelEquiv.symm k)))
      (Colouring.ofIndex P z hz)))).val - R.curve (Colouring.const x) (Colouring.ofIndex P z hz) t‖ ≤ τ := by
  have hn : dist (R.toFun (Colouring.average P hK (Colouring.switch t
      (Colouring.ofIndex D.partition (D.values v) (fun k => hv (D.labelEquiv.symm k)))
      (Colouring.ofIndex P z hz))))
      (R.toFun (Colouring.switch t (Colouring.const x) (Colouring.ofIndex P z hz))) ≤ τ := by
    have h := R.nonexpansive.dist_le_mul
      (Colouring.average P hK (Colouring.switch t
        (Colouring.ofIndex D.partition (D.values v) (fun k => hv (D.labelEquiv.symm k)))
        (Colouring.ofIndex P z hz)))
      (Colouring.switch t (Colouring.const x) (Colouring.ofIndex P z hz))
    simp only [one_mul, NNReal.coe_one] at h
    exact h.trans (D.average_fine_switch_dist_le hK t ht v z hv hz x τ hτ hm)
  simpa only [Subtype.dist_eq, dist_eq_norm, ColourResponse.curve] using hn

/-- The boundary estimate passes to simultaneous weak limits after response evaluation. -/
theorem boundary_weak_limits_le {ι : Type} {l : Filter ι} [l.NeBot]
    (R : ColourResponse K) (hK : Convex ℝ K) (t : ℝ) (ht : D.IsBoundary t)
    (v : D.Label → X) (z : ι → Fin P.size → X) (hv : ∀ b, v b ∈ K) (hz : ∀ a i, z a i ∈ K)
    (x : K) (τ : ℝ) (hτ : 0 ≤ τ) (hm : ∀ i, ‖D.means v i - x.val‖ ≤ τ) (y y' : X)
    (hy : WeakTendsto (fun a => (R.toFun (Colouring.average P hK (Colouring.switch t
      (Colouring.ofIndex D.partition (D.values v) (fun k => hv (D.labelEquiv.symm k)))
      (Colouring.ofIndex P (z a) (hz a))))).val) l y)
    (hy' : WeakTendsto (fun a => R.curve (Colouring.const x) (Colouring.ofIndex P (z a) (hz a)) t) l y') :
    ‖y - y'‖ ≤ τ := by
  exact norm_sub_le_of_weakTendsto hy hy' (Eventually.of_forall (fun a =>
    D.response_boundary_error_le R hK t ht v (z a) hv (hz a) x τ hτ hm))

end ColourPartition.WeightedSubdivision

/-- Two unit-speed curves close on a δ/2-net are uniformly δ+τ-close. -/
theorem norm_sub_le_of_half_mesh (β γ : ℝ → X) (δ τ : ℝ)
    (hβ : LipschitzOnWith 1 β (Icc (0 : ℝ) 1)) (hγ : LipschitzOnWith 1 γ (Icc (0 : ℝ) 1))
    (hnet : ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1,
      dist t s ≤ δ / 2 ∧ ‖β s - γ s‖ ≤ τ) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖β t - γ t‖ ≤ δ + τ := by
  intro t ht
  obtain ⟨s, hs, hdist, herr⟩ := hnet t ht
  have hb : ‖β t - β s‖ ≤ dist t s := by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hβ.dist_le_mul t ht s hs
  have hg : ‖γ s - γ t‖ ≤ dist t s := by
    have h := hγ.dist_le_mul s hs t ht
    rw [dist_comm s t] at h
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using h
  have hn : ‖β t - γ t‖ ≤ ‖β t - β s‖ + (‖β s - γ s‖ + ‖γ s - γ t‖) :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))
  linarith

end Publication9
