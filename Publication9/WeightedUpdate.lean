module
public import Publication9.WeightedAverages

/-! Weighted local-map update on constant colourings (eq:response-update). -/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace Publication9
variable {X : Type} [NormedAddCommGroup X] {K : Set X}

namespace Colouring

/-- A colouring with a supplied value on each cell. -/
def ofIndex (P : ColourPartition) (v : Fin P.size → X) (hv : ∀ i, v i ∈ K) : Colouring K :=
  ofSimple (P.index.map v) (P.step.map v) (fun t => hv (P.index t))

/-- Local maps on a constant colouring give their cellwise values at that constant. -/
theorem localMap_const (Q : ColourPartition) (A : Fin Q.size → X → X)
    (hA : ∀ k, MapsTo (A k) K K) (x : K) :
    localMap Q A hA (const x) = ofIndex Q (fun k => A k x.val)
      (fun k => hA k x.property) := by
  have he : combineSimple A Q.index (SimpleFunc.const ℝ x.val) =
      Q.index.map (fun k => A k x.val) := by
    ext t
    rfl
  have h := localMap_ofSimple Q A hA (SimpleFunc.const ℝ x.val) (.const x.val)
    (fun _ => x.property)
  simpa only [const, ofIndex, he] using h

end Colouring

variable [NormedSpace ℝ X]
namespace ColourPartition

/-- Convexity ensures that the weighted coarse values still lie in K. -/
theorem weightedMeans_mem (P : ColourPartition) (a : Fin P.size) {n : ℕ}
    (w : Fin n → ℝ) (hsum : ∑ j, w j = 1) (hw : ∀ j, 0 ≤ w j)
    (hK : Convex ℝ K) (v : SplitLabel P a n → X) (hv : ∀ l, v l ∈ K)
    (i : Fin P.size) : weightedMeans P a w v i ∈ K := by
  unfold weightedMeans
  split_ifs
  · exact hK.sum_mem (fun j _ => hw j) hsum (fun j _ => hv (Sum.inr j))
  · exact hv _

end ColourPartition

variable [CompleteSpace X]
open ColourPartition
variable (P : ColourPartition) (a : Fin P.size) {n : ℕ} {α β : ℝ}
    (w : Fin n → ℝ) (hsum : ∑ j, w j = 1) (hab : α < β)
    (hw : ∀ j, 0 < w j) (hcell : P.cell a ∩ Ioc (0 : ℝ) 1 = Ioc α β)
    (hK : Convex ℝ K)

namespace Colouring

/-- The weighted averaging identity descends to K-valued L¹ colourings. -/
theorem average_weightedRefinement_index (v : SplitLabel P a n → X) (hv : ∀ l, v l ∈ K) :
    average P hK (ofIndex (weightedRefinement P a w hsum hab hw hcell)
      (splitValues P a w hsum hab hw hcell v) (fun k => hv ((splitEquiv P a).symm k))) =
      ofIndex P (weightedMeans P a w v)
        (weightedMeans_mem P a w hsum (fun j => (hw j).le) hK v hv) := by
  unfold ofIndex
  erw [average_ofSimple]
  apply Subtype.ext
  change simpleColourL1 _ = simpleColourL1 _
  exact congrArg simpleColourL1 (averageSimple_weightedRefinement P a w hsum hab hw hcell v)

/-- The mean of local maps at a constant is the weighted mean of their values. -/
theorem average_localMap_weightedRefinement_const
    (A : SplitLabel P a n → X → X) (hA : ∀ l, MapsTo (A l) K K) (x : K) :
    average P hK (localMap (weightedRefinement P a w hsum hab hw hcell)
      (splitValues P a w hsum hab hw hcell A)
      (fun k => hA ((splitEquiv P a).symm k)) (const x)) =
      ofIndex P (weightedMeans P a w (fun l => A l x.val))
        (weightedMeans_mem P a w hsum (fun j => (hw j).le) hK
          (fun l => A l x.val) (fun l => hA l x.property)) := by
  erw [localMap_const]
  have h := average_weightedRefinement_index P a w hsum hab hw hcell hK
    (fun l => A l x.val) (fun l => hA l x.property)
  unfold splitValues at h ⊢
  exact h

end Colouring

namespace ColourResponse

/-- Explicit diagonal formula for the weighted update of any response. -/
theorem update_weightedRefinement_const (R : ColourResponse K)
    (A : SplitLabel P a n → X → X) (hA : ∀ l, MapsTo (A l) K K)
    (hn : ∀ l, IsNonexpansiveOn K (A l)) (x : K) :
    (R.update P (weightedRefinement P a w hsum hab hw hcell) hK
      (splitValues P a w hsum hab hw hcell A)
      (fun k => hA ((splitEquiv P a).symm k))
      (fun k => hn ((splitEquiv P a).symm k))).toFun (Colouring.const x) =
      R.toFun (Colouring.ofIndex P (weightedMeans P a w (fun l => A l x.val))
        (weightedMeans_mem P a w hsum (fun j => (hw j).le) hK
          (fun l => A l x.val) (fun l => hA l x.property))) := by
  erw [update_apply, Colouring.average_localMap_weightedRefinement_const]

end ColourResponse
end Publication9
