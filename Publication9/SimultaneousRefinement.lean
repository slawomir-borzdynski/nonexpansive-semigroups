module
public import Publication9.WeightedRefinement

/-! Simultaneous weighted subdivision of every coarse cell.
Finite labels are dependent pairs, with no numerical/spatial order assumption. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace Publication9

/-- Finite interval step functions are closed under simple-function substitution. -/
theorem IntervalStep.bind {Y Z : Type*} {f : SimpleFunc ℝ Y} (hf : IntervalStep f)
    (g : Y → SimpleFunc ℝ Z) (hg : ∀ y, IntervalStep (g y)) : IntervalStep (f.bind g) := by
  induction hf with
  | const y =>
    have he : (SimpleFunc.const ℝ y).bind g = g y := by ext t; rfl
    rw [he]
    exact hg y
  | @paste a b f h hf hh ihf ihh =>
    have he : (SimpleFunc.piecewise (Ioc a b) measurableSet_Ioc f h).bind g =
        SimpleFunc.piecewise (Ioc a b) measurableSet_Ioc (f.bind g) (h.bind g) := by
      ext t
      by_cases ht : t ∈ Ioc a b <;> simp [SimpleFunc.piecewise_apply, ht]
    rw [he]
    exact .paste a b ihf ihh

namespace ColourPartition

/-- Geometric witnesses and positive weights for splitting every coarse cell. -/
structure WeightedSubdivision (P : ColourPartition) where
  count : Fin P.size → ℕ
  left : Fin P.size → ℝ
  right : Fin P.size → ℝ
  lt : ∀ i, left i < right i
  weights : ∀ i, Fin (count i) → ℝ
  pos : ∀ i j, 0 < weights i j
  sum : ∀ i, ∑ j, weights i j = 1
  interval : ∀ i, P.cell i ∩ Ioc (0 : ℝ) 1 = Ioc (left i) (right i)

namespace WeightedSubdivision
variable {P : ColourPartition}

/-- Supplied weights suffice: interval witnesses are already part of ColourPartition. -/
def ofWeights (P : ColourPartition) (n : Fin P.size → ℕ)
    (w : ∀ i, Fin (n i) → ℝ) (hw : ∀ i j, 0 < w i j) (hs : ∀ i, ∑ j, w i j = 1) :
    WeightedSubdivision P where
  count := n
  left i := (P.interval i).choose
  right i := (P.interval i).choose_spec.choose
  lt i := (P.interval i).choose_spec.choose_spec.1
  weights := w
  pos := hw
  sum := hs
  interval i := (P.interval i).choose_spec.choose_spec.2

variable (D : WeightedSubdivision P)
abbrev Label := Σ i : Fin P.size, Fin (D.count i)

def rawIndex : SimpleFunc ℝ D.Label :=
  P.index.bind (fun i => (weightedIndex (D.left i) (D.right i) (D.weights i) (D.sum i)).map
    (fun j => (⟨i, j⟩ : D.Label)))

theorem rawIndex_step : IntervalStep D.rawIndex :=
  P.step.bind _ (fun i => (weightedIndex_step (D.left i) (D.right i) (D.weights i) (D.sum i)).map _)

theorem rawIndex_parent (t : ℝ) : (D.rawIndex t).1 = P.index t := rfl

theorem rawIndex_eq_iff (i : Fin P.size) (j : Fin (D.count i)) (t : ℝ) :
    D.rawIndex t = ⟨i, j⟩ ↔ P.index t = i ∧
      weightedIndex (D.left i) (D.right i) (D.weights i) (D.sum i) t = j := by
  have he : D.rawIndex t = ⟨P.index t,
      weightedIndex (D.left (P.index t)) (D.right (P.index t))
        (D.weights (P.index t)) (D.sum (P.index t)) t⟩ := rfl
  constructor
  · intro h
    have hp : P.index t = i := (D.rawIndex_parent t).symm.trans (congrArg Sigma.fst h)
    refine ⟨hp, ?_⟩
    rw [he, hp] at h
    exact (sigma_mk_injective (β := fun k : Fin P.size => Fin (D.count k)) (i := i)) h
  · rintro ⟨hp, hj⟩
    rw [he, hp, hj]

theorem rawIndex_fiber (i : Fin P.size) (j : Fin (D.count i)) :
    (D.rawIndex ⁻¹' {⟨i, j⟩}) ∩ Ioc (0 : ℝ) 1 =
      Ioc (weightedCut (D.left i) (D.right i) (D.weights i) j.val)
        (weightedCut (D.left i) (D.right i) (D.weights i) (j.val + 1)) := by
  rw [← weightedIndex_fiber (D.lt i).le (D.weights i) (fun j => (D.pos i j).le) (D.sum i) j,
    ← D.interval i]
  ext t
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, D.rawIndex_eq_iff, cell]
  tauto

def labelEquiv : D.Label ≃ Fin (Fintype.card D.Label) := Fintype.equivFin _

/-- The complete weighted refinement, all coarse cells subdivided at once. -/
def partition : ColourPartition where
  size := Fintype.card D.Label
  index := D.rawIndex.map D.labelEquiv
  step := D.rawIndex_step.map _
  interval := by
    intro k
    let b := D.labelEquiv.symm k
    refine ⟨_, _, weightedCut_lt_succ (D.lt b.1) (D.weights b.1) (D.pos b.1) b.2, ?_⟩
    rw [← D.rawIndex_fiber b.1 b.2]
    ext t
    change (D.labelEquiv (D.rawIndex t) = k ∧ _) ↔ (D.rawIndex t = b ∧ _)
    exact and_congr_left (fun _ => D.labelEquiv.eq_symm_apply.symm)

def refinement : Refinement D.partition P where
  parent k := (D.labelEquiv.symm k).1
  index_eq := by
    intro t _
    change (D.labelEquiv.symm (D.labelEquiv (D.rawIndex t))).1 = P.index t
    rw [Equiv.symm_apply_apply]
    exact D.rawIndex_parent t

def child (i : Fin P.size) (j : Fin (D.count i)) : Fin D.partition.size :=
  D.labelEquiv ⟨i, j⟩

theorem child_parent (i : Fin P.size) (j : Fin (D.count i)) :
    D.refinement.parent (D.child i j) = i := by
  change (D.labelEquiv.symm (D.labelEquiv ⟨i, j⟩)).1 = i
  rw [Equiv.symm_apply_apply]

theorem child_fiber (i : Fin P.size) (j : Fin (D.count i)) :
    D.partition.cell (D.child i j) ∩ Ioc (0 : ℝ) 1 =
      Ioc (weightedCut (D.left i) (D.right i) (D.weights i) j.val)
        (weightedCut (D.left i) (D.right i) (D.weights i) (j.val + 1)) := by
  rw [← D.rawIndex_fiber i j]
  ext t
  change (D.labelEquiv (D.rawIndex t) = D.labelEquiv ⟨i, j⟩ ∧ _) ↔ _
  rw [D.labelEquiv.injective.eq_iff]
  rfl

theorem child_measure (i : Fin P.size) (j : Fin (D.count i)) :
    colouringMeasure (D.partition.cell (D.child i j)) =
      ENNReal.ofReal (D.weights i j) * colouringMeasure (P.cell i) := by
  rw [colouringMeasure, Measure.restrict_apply (D.partition.cell_measurable _),
    D.child_fiber, weightedCut_volume, Measure.restrict_apply (P.cell_measurable i),
    D.interval i, Real.volume_Ioc, ENNReal.ofReal_mul (sub_nonneg.mpr (D.lt i).le), mul_comm]

end WeightedSubdivision
end ColourPartition
end Publication9
