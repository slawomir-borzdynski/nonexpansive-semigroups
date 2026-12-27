module

public import Publication9.ColourFamilySelection
public import Publication9.OrderedPartitions
public import Publication9.ChildErrorBudget

/-! Concrete geometric refinement from the arbitrary-family adaptive data.
The error budget is r/16, as required in Main-2026-12-11.tex. -/
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators
namespace Publication9
variable {X A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

namespace OrderedColourPartition

def familySubdivision (O : OrderedColourPartition)
    (d : Fin O.partition.size → ColourCellData A X) :
    ColourPartition.WeightedSubdivision O.partition :=
  O.subdivide (fun i => (d i).indices.length) (fun i => (d i).weights)
    (fun i => (d i).pos) (fun i => (d i).sum)

def familyValues (O : OrderedColourPartition)
    (F : ColourFamily K O.partition A) (d : Fin O.partition.size → ColourCellData A X)
    (b : (O.familySubdivision d).Label) : X :=
  F.values ((d b.1).indices.get b.2) b.1

theorem familyValues_mem (O : OrderedColourPartition)
    (F : ColourFamily K O.partition A) (d : Fin O.partition.size → ColourCellData A X)
    (b : (O.familySubdivision d).Label) : O.familyValues F d b ∈ K := F.mem _ _

theorem familySubdivision_means (O : OrderedColourPartition)
    (F : ColourFamily K O.partition A) (d : Fin O.partition.size → ColourCellData A X)
    (i : Fin O.partition.size) :
    (O.familySubdivision d).means (O.familyValues F d) i = (d i).mean F i := rfl

/-- The extra factor 1/2 converts the old r/8 budget to the required r/16. -/
theorem familySubdivision_error_budget (O : OrderedColourPartition)
    (d : Fin O.partition.size → ColourCellData A X) {r : ℝ} (hr : 0 ≤ r) :
    (∑ b : (O.familySubdivision d).Label, O.partition.childError (r / 2) b.1 b.2.val) ≤ r / 16 := by
  have h := (O.familySubdivision d).sum_childError_le (div_nonneg hr (by norm_num : (0 : ℝ) ≤ 2))
  convert h using 1 <;> ring

/-- All selected candidates remain legal in the realized refinement, and
the actual parent means approximate x. Compact tests may use earlier cells. -/
theorem exists_familySubdivision (O : OrderedColourPartition)
    (F : ColourFamily K O.partition A) (R : ColourResponse K)
    (hw : WeaklyCompact K) (x : K) (η : Fin O.partition.size → Ultrafilter A)
    (r : ℝ) (hr : 0 < r) (hflat : ∀ i, F.FlatAlong R (η i) r)
    (hweak : ∀ i, WeakTendsto (fun a => F.values a i) (η i : Filter A) x.val)
    (Q : (i : Fin O.partition.size) → CellPrefix (fun _ => ColourCellData A X) i → List A → Set X)
    (hQ : ∀ i p l, IsCompact (Q i p l)) (hQK : ∀ i p l, Q i p l ⊆ K)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ d : Fin O.partition.size → ColourCellData A X,
      (∀ i, AdaptiveLegal (F.CandidateAllowed R r
        (Q i (fun j => d ⟨j.val, j.isLt.trans i.isLt⟩)) (O.partition.childError (r / 2) i))
        (d i).indices) ∧
      (∀ i, ‖(O.familySubdivision d).means (O.familyValues F d) i - x.val‖ < τ) ∧
      (∑ b : (O.familySubdivision d).Label, O.partition.childError (r / 2) b.1 b.2.val) ≤ r / 16 := by
  obtain ⟨d, hd⟩ := F.exists_cell_data R hw x η r hflat hweak Q hQ hQK
    (O.partition.childError (r / 2))
    (fun i n => O.partition.childError_pos (div_pos hr (by norm_num)) i n) hτ
  exact ⟨d, fun i => (hd i).1, fun i => (hd i).2, O.familySubdivision_error_budget d hr.le⟩

end OrderedColourPartition
end Publication9
