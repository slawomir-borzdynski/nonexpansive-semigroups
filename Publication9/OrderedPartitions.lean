module
public import Publication9.CellMeshApproximation

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace Publication9

/-- A coarse partition whose numerical labels follow its geometric cuts. -/
structure OrderedColourPartition where
  partition : ColourPartition
  cut : ℕ → ℝ
  first : cut 0 = 0
  last : cut partition.size = 1
  strict : StrictMonoOn cut (Iic partition.size)
  interval : ∀ i : Fin partition.size, partition.cell i ∩ Ioc (0 : ℝ) 1 =
    Ioc (cut i.val) (cut (i.val + 1))

namespace OrderedColourPartition

def ofWeights (n : ℕ) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) :
    OrderedColourPartition where
  partition := {
    size := n
    index := weightedIndex 0 1 w hs
    step := weightedIndex_step 0 1 w hs
    interval := fun i => ⟨_, _, weightedCut_lt_succ zero_lt_one w hw i,
      weightedIndex_fiber zero_le_one w (fun j => (hw j).le) hs i⟩ }
  cut := weightedCut 0 1 w
  first := weightedCut_zero 0 1 w
  last := weightedCut_last 0 1 w hs
  strict := weightedCut_strictMonoOn zero_lt_one w hw
  interval := weightedIndex_fiber zero_le_one w (fun j => (hw j).le) hs

theorem ofWeights_width (n : ℕ) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) (i : Fin n) :
    (ofWeights n w hw hs).cut (i.val + 1) - (ofWeights n w hw hs).cut i.val = w i := by
  simpa only [ofWeights, sub_zero, one_mul] using weightedCut_succ_sub (0 : ℝ) 1 w i

def uniform (n : ℕ) (hn : 0 < n) : OrderedColourPartition :=
  ofWeights n (fun _ => 1 / (n : ℝ))
    (fun _ => one_div_pos.mpr (Nat.cast_pos.mpr hn)) (by
      have hnR : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
      simp [nsmul_eq_mul, hnR])

theorem uniform_width (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (uniform n hn).cut (i.val + 1) - (uniform n hn).cut i.val = 1 / (n : ℝ) := by
  unfold uniform
  exact ofWeights_width _ _ _ _ i

/-- The finite partition required before the adaptive construction exists at every positive mesh. -/
theorem exists_fine (δ : ℝ) (hδ : 0 < δ) :
    ∃ O : OrderedColourPartition, ∀ i : Fin O.partition.size,
      O.cut (i.val + 1) - O.cut i.val < δ := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨uniform (m + 1) (Nat.succ_pos m), ?_⟩
  intro i
  change Fin (m + 1) at i
  rw [uniform_width]
  simpa only [Nat.cast_add, Nat.cast_one] using hm

/-- A subdivision retains the ordered coarse cuts, without invoking choice of interval witnesses. -/
def subdivide (O : OrderedColourPartition) (n : Fin O.partition.size → ℕ)
    (w : ∀ i, Fin (n i) → ℝ) (hw : ∀ i j, 0 < w i j) (hs : ∀ i, ∑ j, w i j = 1) :
    ColourPartition.WeightedSubdivision O.partition where
  count := n
  left i := O.cut i.val
  right i := O.cut (i.val + 1)
  lt i := O.strict (show i.val ∈ Iic O.partition.size by exact i.isLt.le)
    (show i.val + 1 ∈ Iic O.partition.size by exact i.isLt) (Nat.lt_succ_self _)
  weights := w
  pos := hw
  sum := hs
  interval := O.interval

end OrderedColourPartition
end Publication9
