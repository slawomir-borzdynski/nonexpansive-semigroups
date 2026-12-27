module
public import Publication9.CellDistanceBounds
public import Publication9.IntervalCellOrder
public import Publication9.DeformedResponseCurves

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators
namespace Publication9
namespace Colouring
variable {X : Type} [NormedAddCommGroup X] {K : Set X}

/-- Switching may be computed on any supplied simple representatives. -/
theorem switch_ofSimple (t : ℝ) (f g : SimpleFunc ℝ X)
    (hf : IntervalStep f) (hg : IntervalStep g) (hmf : ∀ s, f s ∈ K) (hmg : ∀ s, g s ∈ K) :
    switch t (ofSimple f hf hmf) (ofSimple g hg hmg) =
      ofSimple (switchSimple t f g) (switchSimple_step t hf hg) (switchSimple_mem t f g hmf hmg) := by
  have hfr := rep_ae_of_eq (ofSimple f hf hmf) f rfl
  have hgr := rep_ae_of_eq (ofSimple g hg hmg) g rfl
  apply Subtype.ext
  change simpleColourL1 _ = simpleColourL1 _
  apply simpleColourL1_congr
  filter_upwards [hfr, hgr] with s hfs hgs
  by_cases hs : s ∈ Ioc (0 : ℝ) t <;> simp [switchSimple, SimpleFunc.piecewise_apply, hs, hfs, hgs]
end Colouring

namespace ColourPartition.WeightedSubdivision
variable {P : ColourPartition} (D : WeightedSubdivision P)

/-- A parameter which does not cross the interior of a coarse cell. -/
def IsBoundary (t : ℝ) : Prop := ∀ i, t ≤ D.left i ∨ D.right i ≤ t

def boundaryValues {Y : Type*} (t : ℝ) (v z : Fin P.size → Y) (i : Fin P.size) : Y :=
  if D.right i ≤ t then v i else z i

theorem boundaryValues_mem {Y : Type*} {K : Set Y} (t : ℝ) (v z : Fin P.size → Y)
    (hv : ∀ i, v i ∈ K) (hz : ∀ i, z i ∈ K) (i : Fin P.size) : D.boundaryValues t v z i ∈ K := by
  unfold boundaryValues
  split_ifs
  · exact hv i
  · exact hz i

theorem left_isBoundary (j : Fin P.size) : D.IsBoundary (D.left j) := by
  intro i
  by_cases hij : i = j
  · subst i
    exact Or.inl le_rfl
  · by_cases hle : D.left i ≤ D.left j
    · exact Or.inr (P.intervals_ordered i j hij (D.interval i) (D.interval j) (D.lt j) hle)
    · exact Or.inl (le_of_lt (lt_of_not_ge hle))

theorem right_isBoundary (j : Fin P.size) : D.IsBoundary (D.right j) := by
  intro i
  by_cases hij : i = j
  · subst i
    exact Or.inr le_rfl
  · by_cases hle : D.left i ≤ D.left j
    · exact Or.inr ((P.intervals_ordered i j hij (D.interval i) (D.interval j) (D.lt j) hle).trans (D.lt j).le)
    · exact Or.inl (P.intervals_ordered j i (Ne.symm hij) (D.interval j) (D.interval i)
        (D.lt i) (le_of_lt (lt_of_not_ge hle)))

theorem cutWeight_before (i : Fin P.size) (t : ℝ) (ht : t ≤ D.left i) (j : Fin (D.count i)) :
    D.cutWeight i t j = 0 := by
  have hs : D.left i ≤ weightedCut (D.left i) (D.right i) (D.weights i) j.val := by
    simpa only [weightedCut_zero] using
      weightedCut_monotone (D.lt i).le (D.weights i) (fun b => (D.pos i b).le) (Nat.zero_le j.val)
  exact D.cutWeight_of_le_left i j t (ht.trans hs)

theorem cutWeight_after (i : Fin P.size) (t : ℝ) (ht : D.right i ≤ t) (j : Fin (D.count i)) :
    D.cutWeight i t j = D.weights i j := by
  have hs : weightedCut (D.left i) (D.right i) (D.weights i) (j.val + 1) ≤ D.right i := by
    simpa only [weightedCut_last _ _ _ (D.sum i)] using
      weightedCut_monotone (D.lt i).le (D.weights i) (fun b => (D.pos i b).le)
        (show j.val + 1 ≤ D.count i by omega)
  exact D.cutWeight_of_right_le i j t (hs.trans ht)

theorem mem_cut_iff_at_boundary (t : ℝ) (ht : D.IsBoundary t) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    s ∈ Ioc (0 : ℝ) t ↔ D.right (P.index s) ≤ t := by
  have hi : s ∈ Ioc (D.left (P.index s)) (D.right (P.index s)) := by
    rw [← D.interval (P.index s)]
    exact ⟨rfl, hs⟩
  constructor
  · intro hcut
    rcases ht (P.index s) with hbefore | hafter
    · exact False.elim ((not_lt_of_ge (hcut.2.trans hbefore)) hi.1)
    · exact hafter
  · intro hafter
    exact ⟨hs.1, hi.2.trans hafter⟩

variable {X : Type} [NormedAddCommGroup X] {K : Set X}
omit [NormedAddCommGroup X] in
theorem switchSimple_coarse_boundary_ae (t : ℝ) (ht : D.IsBoundary t) (v z : Fin P.size → X) :
    switchSimple t (P.index.map v) (P.index.map z) =ᵐ[colouringMeasure]
      P.index.map (D.boundaryValues t v z) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have he := D.mem_cut_iff_at_boundary t ht hs
  by_cases h : D.right (P.index s) ≤ t
  · have hm := he.mpr h
    simp only [switchSimple, SimpleFunc.piecewise_apply, hm, ite_true, SimpleFunc.map_apply,
      boundaryValues, h]
  · have hm : s ∉ Ioc (0 : ℝ) t := fun hs => h (he.mp hs)
    simp only [switchSimple, SimpleFunc.piecewise_apply, hm, ite_false, SimpleFunc.map_apply,
      boundaryValues, h]

theorem switch_coarse_boundary (t : ℝ) (ht : D.IsBoundary t) (v z : Fin P.size → X)
    (hv : ∀ i, v i ∈ K) (hz : ∀ i, z i ∈ K) :
    Colouring.switch t (Colouring.ofIndex P v hv) (Colouring.ofIndex P z hz) =
      Colouring.ofIndex P (D.boundaryValues t v z) (D.boundaryValues_mem t v z hv hz) := by
  unfold Colouring.ofIndex
  erw [Colouring.switch_ofSimple]
  apply Subtype.ext
  change simpleColourL1 _ = simpleColourL1 _
  exact simpleColourL1_congr _ _ (D.switchSimple_coarse_boundary_ae t ht v z)

variable [NormedSpace ℝ X] [CompleteSpace X]
theorem average_cell_switch_boundary (t : ℝ) (ht : D.IsBoundary t)
    (v : D.Label → X) (z : Fin P.size → X) (i : Fin P.size) :
    (⨍ s in P.cell i, switchSimple t (D.partition.index.map (D.values v)) (P.index.map z) s
      ∂colouringMeasure) = D.boundaryValues t (D.means v) z i := by
  rw [D.average_cell_switch]
  by_cases h : D.right i ≤ t
  · simp only [boundaryValues, h, ite_true, predictionColour, cutWeights,
      D.cutWeight_after i t h, D.sum, sub_self, zero_smul, zero_add, means]
  · have hb := (ht i).resolve_right h
    simp only [boundaryValues, h, ite_false, predictionColour, cutWeights,
      D.cutWeight_before i t hb, Finset.sum_const_zero, sub_zero, one_smul,
      zero_smul, add_zero]

theorem averageSimple_switch_boundary (t : ℝ) (ht : D.IsBoundary t)
    (v : D.Label → X) (z : Fin P.size → X) :
    P.averageSimple (switchSimple t (D.partition.index.map (D.values v)) (P.index.map z)) =
      P.index.map (D.boundaryValues t (D.means v) z) := by
  ext s
  exact D.average_cell_switch_boundary t ht v z (P.index s)

theorem average_fine_switch_boundary (hK : Convex ℝ K) (t : ℝ) (ht : D.IsBoundary t)
    (v : D.Label → X) (z : Fin P.size → X) (hv : ∀ b, v b ∈ K) (hz : ∀ i, z i ∈ K) :
    Colouring.average P hK (Colouring.switch t (Colouring.ofIndex D.partition (D.values v)
      (fun k => hv (D.labelEquiv.symm k))) (Colouring.ofIndex P z hz)) =
      Colouring.ofIndex P (D.boundaryValues t (D.means v) z)
        (D.boundaryValues_mem t (D.means v) z (D.means_mem hK v hv) hz) := by
  unfold Colouring.ofIndex
  erw [Colouring.switch_ofSimple, Colouring.average_ofSimple]
  apply Subtype.ext
  change simpleColourL1 _ = simpleColourL1 _
  exact congrArg simpleColourL1 (D.averageSimple_switch_boundary t ht v z)

end ColourPartition.WeightedSubdivision
end Publication9
