module
public import Publication9.ActionCellSelection
public import Publication9.OrderedPartitions

@[expose] public section
noncomputable section
open Set
open scoped BigOperators
namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} [Semigroup S]

namespace OrderedColourPartition
/-- The selected positive weights produce actual geometric children. -/
def actionSubdivision (O : OrderedColourPartition)
    (d : Fin O.partition.size → ActionCellData S X) :
    ColourPartition.WeightedSubdivision O.partition :=
  O.subdivide (fun i => (d i).factors.length) (fun i => (d i).weights)
    (fun i => (d i).pos) (fun i => (d i).sum)

/-- Orbit values attached to the dependent child labels. -/
def actionValues (O : OrderedColourPartition)
    (d : Fin O.partition.size → ActionCellData S X)
    (T : NonexpansiveAction S K) (x : K) (h : Fin O.partition.size → S)
    (b : (O.actionSubdivision d).Label) : X :=
  T.map (h b.1 * (d b.1).factors.get b.2) x.val

omit [NormedSpace ℝ X] in
theorem actionValues_mem (O : OrderedColourPartition)
    (d : Fin O.partition.size → ActionCellData S X)
    (T : NonexpansiveAction S K) (x : K) (h : Fin O.partition.size → S)
    (b : (O.actionSubdivision d).Label) : O.actionValues d T x h b ∈ K :=
  T.mapsTo _ x.property

theorem actionSubdivision_means (O : OrderedColourPartition)
    (d : Fin O.partition.size → ActionCellData S X)
    (T : NonexpansiveAction S K) (x : K) (h : Fin O.partition.size → S)
    (i : Fin O.partition.size) :
    (O.actionSubdivision d).means (O.actionValues d T x h) i = (d i).mean T x (h i) := rfl

/-- The geometric means satisfy the same small-error bound as the selected data. -/
theorem actionSubdivision_means_close (O : OrderedColourPartition)
    (d : Fin O.partition.size → ActionCellData S X)
    (T : NonexpansiveAction S K) (hc : Convex ℝ K) (x : K)
    (A : ColourResponse K) (h : Fin O.partition.size → S) (g : S)
    (γ : Icc (0 : ℝ) 1 → X) (ω : Ultrafilter S) (ρ : ℝ)
    (error : Fin O.partition.size → ℕ → ℝ) (τ : ℝ)
    (hd : ∀ i, ActionCellGood T hc x A O.partition h g γ ω ρ error τ i
      (fun j => d ⟨j.val, j.isLt.trans i.isLt⟩) (d i)) (i : Fin O.partition.size) :
    ‖(O.actionSubdivision d).means (O.actionValues d T x h) i - x.val‖ < τ :=
  (hd i).2.2.2.2

end OrderedColourPartition

/-- Earlier prefix means agree with the means of the completed family. -/
theorem actionPrefixMeans_eq {N : ℕ} (T : NonexpansiveAction S K) (x : K)
    (h : Fin N → S) (d : Fin N → ActionCellData S X) (i j : Fin N)
    (hj : j.val < i.val) :
    actionPrefixMeans T x h i (fun k => d ⟨k.val, k.isLt.trans i.isLt⟩) j =
      (d j).mean T x (h j) := by
  simp only [actionPrefixMeans, hj, dite_true]

end Publication9
