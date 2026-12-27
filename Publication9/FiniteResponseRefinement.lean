module

public import Publication9.FiniteActionResponses

/-! Refining an explicitly represented response preserves the complete L¹
operator, the orbit equation and every two-point response curve. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators
namespace Publication9
namespace ColourPartition
variable {P Q : ColourPartition}

/-- The measure restricted to a coarse cell selects exactly its children. -/
theorem Refinement.restrict_cell (R : Refinement Q P) (i : Fin P.size) (k : Fin Q.size) :
    (colouringMeasure.restrict (P.cell i)).restrict (Q.cell k) =
      if R.parent k = i then colouringMeasure.restrict (Q.cell k) else 0 := by
  rw [Measure.restrict_restrict (Q.cell_measurable k)]
  by_cases h : R.parent k = i
  · simp only [h, ite_true]
    apply Measure.restrict_congr_set
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change (Q.index t = k ∧ P.index t = i) ↔ Q.index t = k
    constructor
    · exact And.left
    · intro hk
      exact ⟨hk, (R.index_eq t ht).symm.trans ((congrArg R.parent hk).trans h)⟩
  · simp only [h, ite_false]
    have he : Q.cell k ∩ P.cell i =ᵐ[colouringMeasure] (∅ : Set ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      change (Q.index t = k ∧ P.index t = i) ↔ False
      constructor
      · rintro ⟨hk, hi⟩
        exact h ((congrArg R.parent hk).symm.trans ((R.index_eq t ht).trans hi))
      · exact False.elim
    rw [Measure.restrict_congr_set he, Measure.restrict_empty]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Integrating on a coarse cell sums the integrals on its fine children. -/
theorem Refinement.integral_on_cell (R : Refinement Q P) (f : SimpleFunc ℝ X) (i : Fin P.size) :
    (∫ t in P.cell i, f t ∂colouringMeasure) =
      ∑ k, if R.parent k = i then (∫ t in Q.cell k, f t ∂colouringMeasure) else 0 := by
  have h := integral_iUnion_fintype (μ := colouringMeasure.restrict (P.cell i))
    Q.cell_measurable Q.cells_disjoint (fun _ => f.integrable_of_isFiniteMeasure.integrableOn)
  rw [Q.cells_cover, setIntegral_univ] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  rw [R.restrict_cell]
  by_cases hp : R.parent k = i <;> simp only [hp, ite_true, ite_false, integral_zero_measure]

/-- The tower identity for two nested finite interval partitions. -/
theorem Refinement.averageSimple_averageSimple (R : Refinement Q P) (f : SimpleFunc ℝ X) :
    P.averageSimple (Q.averageSimple f) = P.averageSimple f := by
  ext t
  change (⨍ s in P.cell (P.index t), (Q.index.map
    (fun k => ⨍ u in Q.cell k, f u ∂colouringMeasure)) s ∂colouringMeasure) =
      (⨍ s in P.cell (P.index t), f s ∂colouringMeasure)
  conv_lhs => rw [setAverage_eq]
  conv_rhs => rw [setAverage_eq]
  apply congrArg (fun z : X => (colouringMeasure.real (P.cell (P.index t)))⁻¹ • z)
  simp only [SimpleFunc.map_apply]
  rw [R.integral_index_on (P.index t) (fun k => ⨍ u in Q.cell k, f u ∂colouringMeasure),
    R.integral_on_cell f (P.index t)]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : R.parent k = P.index t
  · simp only [h, ite_true]
    simpa only [measureReal_restrict_apply_univ] using
      measure_smul_average (colouringMeasure.restrict (Q.cell k)) f
  · simp only [h, ite_false]
end ColourPartition

variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Semigroup S] {K : Set X}

/-- Nested cell averaging preserves all coarse cell means. -/
theorem Colouring.average_average_refinement {P Q : ColourPartition}
    (R : ColourPartition.Refinement Q P) (hc : Convex ℝ K) (F : Colouring K) :
    Colouring.average P hc (Colouring.average Q hc F) = Colouring.average P hc F := by
  change Colouring.average P hc (Colouring.ofSimple (Q.averageSimple (Colouring.rep F))
    (Q.step.map _) (Q.averageSimple_mem hc _ (Colouring.rep_mem F))) = _
  erw [Colouring.average_ofSimple]
  apply Subtype.ext
  change simpleColourL1 _ = simpleColourL1 _
  exact congrArg simpleColourL1 (R.averageSimple_averageSimple (Colouring.rep F))

/-- Cell means are fixed by their own averaging projection. -/
theorem ColourPartition.cellTuple_average (P : ColourPartition) (hc : Convex ℝ K)
    (F : Colouring K) : P.cellTuple hc (Colouring.average P hc F) = P.cellTuple hc F := by
  change P.cellTuple hc (Colouring.ofIndex P (fun i => (P.cellTuple hc F i).val)
    (fun i => (P.cellTuple hc F i).property)) = _
  exact P.cellTuple_ofIndex hc _

namespace PartitionResponse
variable {P Q : ColourPartition}

/-- The induced finite operator on a finer partition. -/
def refine (A : PartitionResponse P K) (hc : Convex ℝ K)
    (Q : ColourPartition) : PartitionResponse Q K := (A.toColourResponse hc).onPartition Q

/-- Refinement changes the finite presentation, not the L¹ operator. -/
theorem refine_response (A : PartitionResponse P K) (hc : Convex ℝ K)
    (R : ColourPartition.Refinement Q P) (F : Colouring K) :
    ((A.refine hc Q).toColourResponse hc).toFun F = (A.toColourResponse hc).toFun F := by
  change (((A.toColourResponse hc).onPartition Q).toColourResponse hc).toFun F = _
  rw [onPartition_toColourResponse]
  have he := congrArg (P.cellTuple hc) (Colouring.average_average_refinement R hc F)
  simp only [ColourPartition.cellTuple_average] at he
  exact congrArg A.toFun he

/-- Repeating the parent label preserves compatibility. -/
theorem Compatible.refine {T : NonexpansiveAction S K} {A : PartitionResponse P K}
    {labels : Fin P.size → S} {g : S} (hA : A.Compatible T labels g) (hc : Convex ℝ K)
    (R : ColourPartition.Refinement Q P) :
    (A.refine hc Q).Compatible T (fun j => labels (R.parent j)) g := by
  intro z
  have he : Colouring.ofIndex Q (fun j => T.map (labels (R.parent j)) z.val)
      (fun j => T.mapsTo _ z.property) =
      orbitColouring T (P.index.map labels) (P.step.map _) z := by
    apply Subtype.ext
    change simpleColourL1 _ = simpleColourL1 _
    apply simpleColourL1_congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change T.map (labels (R.parent (Q.index t))) z.val = T.map (labels (P.index t)) z.val
    rw [R.index_eq t ht]
  change ((A.toColourResponse hc).toFun (Colouring.ofIndex Q _ _)).val = _
  rw [he]
  exact hA.toColourResponse hc z
end PartitionResponse

namespace FiniteActionResponseData
variable {T : NonexpansiveAction S K} {L : Set (Ultrafilter S)}

/-- Refine the partition and repeat labels; keep the same ultrafilter. -/
def refine (D : FiniteActionResponseData T L) (hc : Convex ℝ K) (Q : ColourPartition)
    (R : ColourPartition.Refinement Q D.partition) : FiniteActionResponseData T L where
  partition := Q
  response := D.response.refine hc Q
  labels := fun j => D.labels (R.parent j)
  element := D.element
  orbit := D.orbit.refine hc R
  ultrafilter := D.ultrafilter
  ultrafilter_mem := D.ultrafilter_mem

/-- The orbit reference colouring is unchanged by repeating parent labels. -/
theorem refine_reference (D : FiniteActionResponseData T L) (hc : Convex ℝ K)
    (Q : ColourPartition) (R : ColourPartition.Refinement Q D.partition) (y : K) (ξ : S) :
    ((D.refine hc Q R).asData hc).reference y ξ = (D.asData hc).reference y ξ := by
  apply Subtype.ext
  change simpleColourL1 _ = simpleColourL1 _
  apply simpleColourL1_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change T.map (D.labels (R.parent (Q.index t)) * ξ) y.val =
    T.map (D.labels (D.partition.index t) * ξ) y.val
  rw [R.index_eq t ht]

/-- Every response curve, with independent y and x, is retained by refinement. -/
theorem refine_isCurveFrom_iff (D : FiniteActionResponseData T L) (hc : Convex ℝ K)
    (Q : ColourPartition) (R : ColourPartition.Refinement Q D.partition) (y x : K) (Γ : ℝ → X) :
    ((D.refine hc Q R).asData hc).IsCurveFrom y x Γ ↔ (D.asData hc).IsCurveFrom y x Γ := by
  have he (ξ : S) (t : ℝ) :
      ((D.refine hc Q R).asData hc).response.curve (Colouring.const x)
        (((D.refine hc Q R).asData hc).reference y ξ) t =
      (D.asData hc).response.curve (Colouring.const x) ((D.asData hc).reference y ξ) t := by
    change (((D.refine hc Q R).asData hc).response.toFun (Colouring.switch t (Colouring.const x)
      (((D.refine hc Q R).asData hc).reference y ξ))).val = _
    rw [D.refine_reference hc Q R y ξ]
    exact congrArg Subtype.val (D.response.refine_response hc R _)
  constructor
  · intro h t ht
    have H := h t ht
    change WeakTendsto (fun ξ => ((D.refine hc Q R).asData hc).response.curve (Colouring.const x)
      (((D.refine hc Q R).asData hc).reference y ξ) t) (D.ultrafilter : Filter S) (Γ t) at H
    rw [show (fun ξ => ((D.refine hc Q R).asData hc).response.curve (Colouring.const x)
      (((D.refine hc Q R).asData hc).reference y ξ) t) =
      (fun ξ => (D.asData hc).response.curve (Colouring.const x) ((D.asData hc).reference y ξ) t)
      from funext (fun ξ => he ξ t)] at H
    exact H
  · intro h t ht
    change WeakTendsto (fun ξ => ((D.refine hc Q R).asData hc).response.curve (Colouring.const x)
      (((D.refine hc Q R).asData hc).reference y ξ) t) (D.ultrafilter : Filter S) (Γ t)
    rw [show (fun ξ => ((D.refine hc Q R).asData hc).response.curve (Colouring.const x)
      (((D.refine hc Q R).asData hc).reference y ξ) t) =
      (fun ξ => (D.asData hc).response.curve (Colouring.const x) ((D.asData hc).reference y ξ) t)
      from funext (fun ξ => he ξ t)]
    exact h t ht

/-- The same curve is represented by the finer compatible datum. -/
theorem refine_mem_family (D : FiniteActionResponseData T L) (hc : Convex ℝ K)
    (Q : ColourPartition) (R : ColourPartition.Refinement Q D.partition) (y x : K) (Γ : ℝ → X)
    (hΓ : (D.asData hc).IsCurveFrom y x Γ) : Γ ∈ FiniteActionResponseCurvesFrom T L hc y x := by
  exact ⟨D.refine hc Q R, (D.refine_isCurveFrom_iff hc Q R y x Γ).mpr hΓ⟩
end FiniteActionResponseData
end Publication9
