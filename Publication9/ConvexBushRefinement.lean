module

public import Publication9.SimultaneousAverages
public import Publication9.AveragingResponse
public import Mathlib.Analysis.Convex.Caratheodory

/-! Exact finite splittings used in the epsilon-bush argument of
`prop:rnp-characterization`, Main-2026-12-12.tex. These are geometric
consequences of a supplied splitting property, not an axiom relating it to RNP. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace Publication9
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- An exact positive convex decomposition into separated points of the same set. -/
structure BushSplit (B : Set X) (ε : ℝ) (x : X) where
  size : ℕ
  weight : Fin size → ℝ
  point : Fin size → X
  pos : ∀ i, 0 < weight i
  sum : ∑ i, weight i = 1
  mem : ∀ i, point i ∈ B
  mean : ∑ i, weight i • point i = x
  separated : ∀ i, ε ≤ ‖point i - x‖

/-- The sole local bush property used by the manuscript construction. -/
def HasBushSplittings (B : Set X) (ε : ℝ) : Prop :=
  ∀ x ∈ B, Nonempty (BushSplit B ε x)

/-- Exact convex-hull membership gives positive, finitely indexed splittings.
There is deliberately no closure on the convex hull in this statement. -/
theorem bushSplit_nonempty_iff {B : Set X} {ε : ℝ} {x : X} :
    Nonempty (BushSplit B ε x) ↔ x ∈ convexHull ℝ {y ∈ B | ε ≤ ‖y - x‖} := by
  classical
  constructor
  · rintro ⟨d⟩
    exact mem_convexHull_of_exists_fintype d.weight d.point
      (fun i => (d.pos i).le) d.sum (fun i => ⟨d.mem i, d.separated i⟩) d.mean
  · intro hx
    obtain ⟨ι, _, z, w, hz, _, hw, hs, hmean⟩ := eq_pos_convex_span_of_mem_convexHull hx
    let e := Fintype.equivFin ι
    exact ⟨{
      size := Fintype.card ι
      weight := fun i => w (e.symm i)
      point := fun i => z (e.symm i)
      pos := fun i => hw (e.symm i)
      sum := (e.symm.sum_comp w).trans hs
      mem := fun i => (hz (mem_range_self (e.symm i))).1
      mean := (e.symm.sum_comp (fun j => w j • z j)).trans hmean
      separated := fun i => (hz (mem_range_self (e.symm i))).2 }⟩

/-- Refine all cells simultaneously, retaining their exact mean and separating
every new value from its own parent, including outside the integration interval. -/
theorem exists_bush_step_refinement [CompleteSpace X]
    {B : Set X} {ε : ℝ} (hB : HasBushSplittings B ε)
    (P : ColourPartition) (g : Fin P.size → X) (hg : ∀ i, g i ∈ B) :
    ∃ h : SimpleFunc ℝ X, IntervalStep h ∧ (∀ t, h t ∈ B) ∧
      (∀ t, ε ≤ ‖h t - g (P.index t)‖) ∧
      P.averageSimple h = P.index.map g := by
  classical
  let d : ∀ i : Fin P.size, BushSplit B ε (g i) := fun i => (hB (g i) (hg i)).some
  let D := ColourPartition.WeightedSubdivision.ofWeights P
    (fun i => (d i).size) (fun i => (d i).weight) (fun i => (d i).pos) (fun i => (d i).sum)
  let v : D.Label → X := fun b => (d b.1).point b.2
  have hmean : D.means v = g := by
    funext i
    exact (d i).mean
  let h := D.partition.index.map (D.values v)
  refine ⟨h, D.partition.step.map _, ?_, ?_, ?_⟩
  · intro t
    exact (d (D.labelEquiv.symm (D.partition.index t)).1).mem _
  · intro t
    have heq : D.labelEquiv.symm (D.partition.index t) = D.rawIndex t :=
      D.labelEquiv.symm_apply_apply _
    change ε ≤ ‖v (D.labelEquiv.symm (D.partition.index t)) - g (P.index t)‖
    rw [heq]
    exact (d (P.index t)).separated _
  · exact (D.averageSimple_values v).trans (congrArg (fun z => P.index.map z) hmean)

/-- The complete cellwise refinement exists whenever every bush point lies in
the exact convex hull of its separated successors. -/
theorem exists_bush_step_refinement_of_convexHull [CompleteSpace X]
    {B : Set X} {ε : ℝ}
    (hB : ∀ x ∈ B, x ∈ convexHull ℝ {y ∈ B | ε ≤ ‖y - x‖})
    (P : ColourPartition) (g : Fin P.size → X) (hg : ∀ i, g i ∈ B) :
    ∃ h : SimpleFunc ℝ X, IntervalStep h ∧ (∀ t, h t ∈ B) ∧
      (∀ t, ε ≤ ‖h t - g (P.index t)‖) ∧
      P.averageSimple h = P.index.map g := by
  exact exists_bush_step_refinement (fun x hx => bushSplit_nonempty_iff.mpr (hB x hx)) P g hg

omit [NormedSpace ℝ X] in
/-- Pointwise separation persists in the L¹ metric, with no loss of epsilon. -/
theorem simpleColourL1_dist_ge_of_separated (f g : SimpleFunc ℝ X) (ε : ℝ)
    (hsep : ∀ t, ε ≤ ‖f t - g t‖) :
    ε ≤ dist (simpleColourL1 f) (simpleColourL1 g) := by
  rw [simpleColourL1_dist]
  have hint : Integrable (fun t => ‖f t - g t‖) colouringMeasure :=
    (f.integrable_of_isFiniteMeasure.sub g.integrable_of_isFiniteMeasure).norm
  simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    one_mul] using integral_mono (integrable_const ε) hint hsep

/-- Bounded slopes, exact coarse averages and a fixed L¹ separation in one
refinement. The bound is inherited from B, not postulated for the output. -/
theorem exists_bounded_bush_step_refinement [CompleteSpace X]
    {B : Set X} {ε M : ℝ} (hB : HasBushSplittings B ε)
    (hM : ∀ x ∈ B, ‖x‖ ≤ M)
    (P : ColourPartition) (g : Fin P.size → X) (hg : ∀ i, g i ∈ B) :
    ∃ h : SimpleFunc ℝ X, IntervalStep h ∧ (∀ t, h t ∈ B) ∧
      (∀ t, ‖h t‖ ≤ M) ∧ (∀ t, ε ≤ ‖h t - g (P.index t)‖) ∧
      ε ≤ dist (simpleColourL1 h) (simpleColourL1 (P.index.map g)) ∧
      P.averageSimple h = P.index.map g := by
  obtain ⟨h, hstep, hmem, hsep, hmean⟩ := exists_bush_step_refinement hB P g hg
  exact ⟨h, hstep, hmem, fun t => hM _ (hmem t), hsep,
    simpleColourL1_dist_ge_of_separated h (P.index.map g) ε hsep, hmean⟩

end Publication9
