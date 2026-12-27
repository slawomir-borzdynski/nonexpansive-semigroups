module

public import Publication9.FiniteResponseMixtures
public import Publication9.OrderedPartitions

/-! Norm density of diagonals of explicitly finite compatible responses. -/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Semigroup S] [Nonempty S] {K : Set X}

namespace FiniteActionResponseData
variable {T : NonexpansiveAction S K} {L : Set (Ultrafilter S)}

/-- Postcomposition preserves finite compatibility and the partition. -/
def postcompose (D : FiniteActionResponseData T L) (s : S) : FiniteActionResponseData T L where
  partition := D.partition
  response := {
    toFun := fun u => ⟨T.map s (D.response.toFun u).val, T.mapsTo _ (D.response.toFun u).property⟩
    dist_le := by
      intro u v
      exact (show dist (⟨T.map s (D.response.toFun u).val, T.mapsTo _ (D.response.toFun u).property⟩ : K)
          ⟨T.map s (D.response.toFun v).val, T.mapsTo _ (D.response.toFun v).property⟩ ≤
          dist (D.response.toFun u) (D.response.toFun v) from by
        simpa only [Subtype.dist_eq, dist_eq_norm] using T.nonexpansive s
          _ (D.response.toFun u).property _ (D.response.toFun v).property).trans (D.response.dist_le u v) }
  labels := D.labels
  element := s * D.element
  orbit := by
    intro z
    change T.map s (D.response.toFun _).val = _
    rw [D.orbit z, T.mul_apply _ _ _ z.property]
  ultrafilter := D.ultrafilter
  ultrafilter_mem := D.ultrafilter_mem
end FiniteActionResponseData

/-- All diagonal values, restricted to aggregators with actual finite representations. -/
def finiteDiagonalSet (T : NonexpansiveAction S K) (L : Set (Ultrafilter S)) (x : K) : Set X :=
  {z | ∃ D : FiniteActionResponseData T L, (D.response.toFun (fun _ => x)).val = z}

/-- Cell masses in an ordered partition are precisely its cut widths. -/
theorem OrderedColourPartition.cell_real_width (O : OrderedColourPartition) (i : Fin O.partition.size) :
    colouringMeasure.real (O.partition.cell i) = O.cut (i.val + 1) - O.cut i.val := by
  have hpos := O.strict i.isLt.le i.isLt (Nat.lt_succ_self i.val)
  have he : colouringMeasure (O.partition.cell i) =
      ENNReal.ofReal (O.cut (i.val + 1) - O.cut i.val) := by
    rw [colouringMeasure, Measure.restrict_apply (O.partition.cell_measurable i),
      O.interval, Real.volume_Ioc]
  change (colouringMeasure (O.partition.cell i)).toReal = _
  rw [he, ENNReal.toReal_ofReal (sub_nonneg.mpr hpos.le)]

/-- The diagonal family is nonempty, even without an identity in S. -/
theorem finiteDiagonalSet_self (T : NonexpansiveAction S K) (L : Set (Ultrafilter S))
    (hc : Convex ℝ K) (ω : Ultrafilter S) (hω : ω ∈ L) (x : K) :
    x.val ∈ finiteDiagonalSet T L x := by
  let g : S := Classical.choice inferInstance
  refine ⟨FiniteActionResponseData.initial hc g ω hω, ?_⟩
  change ((ColourResponse.averaging hc).toFun
    (Colouring.ofIndex ColourPartition.trivial (fun _ => x.val) (fun _ => x.property))).val = x.val
  rw [Colouring.ofIndex_const, ColourResponse.averaging_const]

/-- Common right multiples and finite mixtures give convexity. -/
theorem finiteDiagonalSet_convex (T : NonexpansiveAction S K) (L : Set (Ultrafilter S))
    (hc : Convex ℝ K) (hLR : LeftReversible S) (ω : Ultrafilter S) (hω : ω ∈ L) (x : K) :
    Convex ℝ (finiteDiagonalSet T L x) := by
  intro u hu v hv a b ha hb hab
  rcases hu with ⟨D, hD⟩
  rcases hv with ⟨E, hE⟩
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    simpa only [ha0, hb1, zero_smul, one_smul, zero_add] using
      (show v ∈ finiteDiagonalSet T L x from ⟨E, hE⟩)
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by linarith
    simpa only [hb0, ha1, zero_smul, one_smul, add_zero] using
      (show u ∈ finiteDiagonalSet T L x from ⟨D, hD⟩)
  let w : Fin 2 → ℝ := ![a, b]
  have hw : ∀ i, 0 < w i := by
    intro i
    fin_cases i
    · exact lt_of_le_of_ne ha (Ne.symm ha0)
    · exact lt_of_le_of_ne hb (Ne.symm hb0)
  have hs : ∑ i, w i = 1 := by simpa [w, Fin.sum_univ_two] using hab
  let O := OrderedColourPartition.ofWeights 2 w hw hs
  let F : Fin O.partition.size → FiniteActionResponseData T L := ![D, E]
  have hm (i : Fin 2) : colouringMeasure.real (O.partition.cell i) = w i := by
    exact (O.cell_real_width i).trans
      (OrderedColourPartition.ofWeights_width 2 w hw hs i)
  obtain ⟨D', hD'⟩ := FiniteActionResponseData.exists_mixture O.partition F hc hLR ω hω
  refine ⟨D', ?_⟩
  have H := hD' x
  change (D'.response.toFun (fun _ => x)).val =
    ∑ i : Fin 2, colouringMeasure.real (O.partition.cell i) • ((F i).response.toFun (fun _ => x)).val at H
  rw [Fin.sum_univ_two, hm 0, hm 1] at H
  simpa only [F, w, Matrix.cons_val_zero, Matrix.cons_val_one, hD, hE] using H

/-- Minimality forces finite diagonals to be norm dense. -/
theorem finite_diagonal_dense (T : NonexpansiveAction S K) (L : Set (Ultrafilter S))
    (hclosed : IsClosed K) (hc : Convex ℝ K) (hmin : MinimalInvariant T)
    (hLR : LeftReversible S) (ω : Ultrafilter S) (hω : ω ∈ L)
    (x y : K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : FiniteActionResponseData T L, ‖(D.response.toFun (fun _ => x)).val - y.val‖ < δ := by
  let G := finiteDiagonalSet T L x
  have hsub : G ⊆ K := by rintro z ⟨D, rfl⟩; exact (D.response.toFun _).property
  have hclsub : closure G ⊆ K := closure_minimal hsub hclosed
  have hinv : Invariant T (closure G) := by
    intro s z hz
    rw [Metric.mem_closure_iff] at hz ⊢
    intro ε hε
    obtain ⟨w, hw, hdist⟩ := hz ε hε
    obtain ⟨D, hD⟩ := hw
    refine ⟨T.map s w, ?_, ?_⟩
    · exact ⟨D.postcompose s, congrArg (T.map s) hD⟩
    · have h := T.nonexpansive s z (hclsub (Metric.mem_closure_iff.mpr hz)) w (hsub ⟨D, hD⟩)
      have hdist' : ‖z - w‖ < ε := by simpa only [dist_eq_norm] using hdist
      simpa only [dist_eq_norm] using h.trans_lt hdist' 
  have heq : closure G = K := hmin (closure G) hclsub
    ⟨x.val, subset_closure (finiteDiagonalSet_self T L hc ω hω x)⟩ isClosed_closure
    (finiteDiagonalSet_convex T L hc hLR ω hω x).closure hinv
  have hy : y.val ∈ closure G := heq.symm ▸ y.property
  obtain ⟨z, ⟨D, hD⟩, hdist⟩ := Metric.mem_closure_iff.mp hy δ hδ
  refine ⟨D, ?_⟩
  rw [hD, ← dist_eq_norm, dist_comm]
  exact hdist
end Publication9
