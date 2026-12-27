module

public import Publication9.Basic

/-! Interval step colourings, as a subspace of Bochner L¹.
The recursive presentation uses constants and pasting along half-open intervals.
Formalizes Main.tex def:response and eq:response-update. The manuscript
attributes the ordered switching method to OpenAI; these elementary proofs
are written here for the response-operator presentation. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
local infixr:25 " →ₛ " => MeasureTheory.SimpleFunc

namespace Publication9

/-- Finite interval step functions; values at finitely many endpoints are immaterial in L¹. -/
inductive IntervalStep {Y : Type*} : (ℝ →ₛ Y) → Prop
  | const (y : Y) : IntervalStep (SimpleFunc.const ℝ y)
  | paste (a b : ℝ) {f g : ℝ →ₛ Y} (hf : IntervalStep f) (hg : IntervalStep g) :
      IntervalStep (SimpleFunc.piecewise (Ioc a b) measurableSet_Ioc f g)

theorem IntervalStep.map {Y Z : Type*} {f : ℝ →ₛ Y} (hf : IntervalStep f) (T : Y → Z) :
    IntervalStep (f.map T) := by
  induction hf with
  | const y => simpa only [SimpleFunc.map_const] using IntervalStep.const (T y)
  | @paste a b f g hf hg ihf ihg =>
    have heq : (SimpleFunc.piecewise (Ioc a b) measurableSet_Ioc f g).map T =
        SimpleFunc.piecewise (Ioc a b) measurableSet_Ioc (f.map T) (g.map T) := by
      ext t
      by_cases ht : t ∈ Ioc a b <;> simp [SimpleFunc.piecewise_apply, ht]
    rw [heq]
    exact .paste a b ihf ihg

/-- Pointwise combination of two simple functions. -/
def combineSimple {Y Z W : Type*} (T : Y → Z → W) (f : ℝ →ₛ Y) (g : ℝ →ₛ Z) : ℝ →ₛ W :=
  (f.pair g).map (fun p => T p.1 p.2)

@[simp] theorem combineSimple_apply {Y Z W : Type*} (T : Y → Z → W)
    (f : ℝ →ₛ Y) (g : ℝ →ₛ Z) (t : ℝ) : combineSimple T f g t = T (f t) (g t) := rfl

theorem IntervalStep.combine {Y Z W : Type*} {f : ℝ →ₛ Y} {g : ℝ →ₛ Z}
    (hf : IntervalStep f) (hg : IntervalStep g) (T : Y → Z → W) :
    IntervalStep (combineSimple T f g) := by
  induction hf with
  | const y =>
    have heq : combineSimple T (SimpleFunc.const ℝ y) g = g.map (T y) := by ext; rfl
    rw [heq]
    exact hg.map (T y)
  | @paste a b f h hf hh ihf ihh =>
    have heq : combineSimple T (SimpleFunc.piecewise (Ioc a b) measurableSet_Ioc f h) g =
        SimpleFunc.piecewise (Ioc a b) measurableSet_Ioc (combineSimple T f g)
          (combineSimple T h g) := by
      ext t
      by_cases ht : t ∈ Ioc a b <;> simp [SimpleFunc.piecewise_apply, ht]
    rw [heq]
    exact .paste a b ihf ihh

/-- Lebesgue measure on the colouring interval. -/
def colouringMeasure : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

instance : IsFiniteMeasure colouringMeasure := by unfold colouringMeasure; infer_instance

variable {X : Type} [NormedAddCommGroup X]

/-- The L¹ class of a simple function on the colouring interval. -/
def simpleColourL1 (f : ℝ →ₛ X) : ℝ →₁[colouringMeasure] X :=
  f.integrable_of_isFiniteMeasure.toL1 f

theorem simpleColourL1_dist (f g : ℝ →ₛ X) :
    dist (simpleColourL1 f) (simpleColourL1 g) =
      ∫ t, ‖f t - g t‖ ∂colouringMeasure := by
  have hf := f.integrable_of_isFiniteMeasure (μ := colouringMeasure)
  have hg := g.integrable_of_isFiniteMeasure (μ := colouringMeasure)
  rw [simpleColourL1, simpleColourL1, dist_eq_norm, ← Integrable.toL1_sub,
    Integrable.norm_toL1_eq_lintegral_norm]
  symm
  exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => norm_nonneg _))
    ((hf.sub hg).norm.aestronglyMeasurable)

/-- Interval step colourings with values in K, identified almost everywhere. -/
abbrev Colouring (K : Set X) := {F : ℝ →₁[colouringMeasure] X //
  ∃ f : ℝ →ₛ X, IntervalStep f ∧ (∀ t, f t ∈ K) ∧ simpleColourL1 f = F}

namespace Colouring
variable {K : Set X}

def ofSimple (f : ℝ →ₛ X) (hf : IntervalStep f) (hK : ∀ t, f t ∈ K) : Colouring K :=
  ⟨simpleColourL1 f, f, hf, hK, rfl⟩

def const (x : K) : Colouring K :=
  ofSimple (SimpleFunc.const ℝ x.val) (.const x.val) (fun _ => x.property)

def rep (F : Colouring K) : ℝ →ₛ X := F.property.choose

theorem rep_step (F : Colouring K) : IntervalStep (rep F) := F.property.choose_spec.1

theorem rep_mem (F : Colouring K) (t : ℝ) : rep F t ∈ K := F.property.choose_spec.2.1 t

theorem rep_L1 (F : Colouring K) : simpleColourL1 (rep F) = F.val := F.property.choose_spec.2.2

theorem dist_rep (F G : Colouring K) :
    dist F G = ∫ t, ‖rep F t - rep G t‖ ∂colouringMeasure := by
  rw [Subtype.dist_eq, ← rep_L1 F, ← rep_L1 G, simpleColourL1_dist]

end Colouring

/-- A finite interval partition, encoded by its finite-valued cell index.
The index outside (0,1] has no effect on any colouring. -/
structure ColourPartition where
  size : ℕ
  index : ℝ →ₛ Fin size
  step : IntervalStep index
  interval : ∀ i, ∃ a b : ℝ, a < b ∧
    (index ⁻¹' {i}) ∩ Ioc (0 : ℝ) 1 = Ioc a b

namespace ColourPartition

def cell (P : ColourPartition) (i : Fin P.size) : Set ℝ := P.index ⁻¹' {i}

theorem cell_measurable (P : ColourPartition) (i : Fin P.size) : MeasurableSet (P.cell i) :=
  P.index.measurableSet_preimage {i}

theorem cell_measure_pos (P : ColourPartition) (i : Fin P.size) : 0 < colouringMeasure (P.cell i) := by
  obtain ⟨a, b, hab, heq⟩ := P.interval i
  rw [colouringMeasure, Measure.restrict_apply (P.cell_measurable i), cell, heq, Real.volume_Ioc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

theorem cells_cover (P : ColourPartition) : ⋃ i, P.cell i = univ := by
  ext t
  simp only [mem_iUnion, cell, mem_preimage, mem_singleton_iff, mem_univ, iff_true]
  exact ⟨P.index t, rfl⟩

theorem cells_disjoint (P : ColourPartition) : Pairwise (fun i j => Disjoint (P.cell i) (P.cell j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro t hi hj
  exact hij (hi.symm.trans hj)

variable [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
theorem integral_eq_sum_cells (P : ColourPartition) {f : ℝ → X}
    (hf : Integrable f colouringMeasure) :
    ∫ t, f t ∂colouringMeasure = ∑ i, ∫ t in P.cell i, f t ∂colouringMeasure := by
  have h := integral_iUnion_fintype P.cell_measurable P.cells_disjoint
    (fun _ => hf.integrableOn)
  simpa only [P.cells_cover, setIntegral_univ] using h

/-- The finite cell average, still a simple interval step function. -/
def averageSimple (P : ColourPartition) (f : ℝ →ₛ X) : ℝ →ₛ X :=
  P.index.map (fun i => ⨍ t in P.cell i, f t ∂colouringMeasure)

/-- Finite convex combinations suffice; K need not be closed. -/
theorem averageSimple_mem (P : ColourPartition) {K : Set X} (hK : Convex ℝ K)
    (f : ℝ →ₛ X) (hf : ∀ t, f t ∈ K) (t : ℝ) : P.averageSimple f t ∈ K := by
  have hHull := (convex_convexHull ℝ (range f)).set_average_mem
    ((f.finite_range.isCompact_convexHull ℝ).isClosed)
    (ne_of_gt (P.cell_measure_pos (P.index t))) (measure_ne_top _ _)
    (Eventually.of_forall (fun x => subset_convexHull ℝ _ (mem_range_self x)))
    (f.integrable_of_isFiniteMeasure.integrableOn (μ := colouringMeasure))
  have hsub : range f ⊆ K := by
    rintro x ⟨s, rfl⟩
    exact hf s
  exact (convexHull_min hsub hK) hHull

/-- Integrating a cellwise constant scalar function is a weighted finite sum. -/
theorem integral_index (P : ColourPartition) (v : Fin P.size → ℝ) :
    ∫ t, v (P.index t) ∂colouringMeasure =
      ∑ i, colouringMeasure.real (P.cell i) * v i := by
  change (∫ t, (P.index.map v) t ∂colouringMeasure) = _
  rw [P.integral_eq_sum_cells (P.index.map v).integrable_of_isFiniteMeasure]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∫ _ in P.cell i, v i ∂colouringMeasure := by
      apply setIntegral_congr_fun (P.cell_measurable i)
      intro t ht
      exact congrArg v ht
    _ = _ := by simp only [setIntegral_const, smul_eq_mul]

/-- Averaging contracts the L¹ distance. -/
theorem averageSimple_dist_le (P : ColourPartition) (f g : ℝ →ₛ X) :
    dist (simpleColourL1 (P.averageSimple f)) (simpleColourL1 (P.averageSimple g)) ≤
      dist (simpleColourL1 f) (simpleColourL1 g) := by
  rw [simpleColourL1_dist, simpleColourL1_dist]
  change (∫ t, ‖(⨍ s in P.cell (P.index t), f s ∂colouringMeasure) -
      (⨍ s in P.cell (P.index t), g s ∂colouringMeasure)‖ ∂colouringMeasure) ≤ _
  have hnorm : Integrable (fun t => ‖f t - g t‖) colouringMeasure :=
    ((f.integrable_of_isFiniteMeasure (μ := colouringMeasure)).sub
      g.integrable_of_isFiniteMeasure).norm
  rw [P.integral_index (fun i => ‖(⨍ s in P.cell i, f s ∂colouringMeasure) -
    (⨍ s in P.cell i, g s ∂colouringMeasure)‖), P.integral_eq_sum_cells hnorm]
  apply Finset.sum_le_sum
  intro i _
  have hf := (f.integrable_of_isFiniteMeasure (μ := colouringMeasure)).integrableOn (s := P.cell i)
  have hg := (g.integrable_of_isFiniteMeasure (μ := colouringMeasure)).integrableOn (s := P.cell i)
  rw [← average_sub hf hg]
  simp only [Pi.sub_apply]
  calc
    _ = ‖colouringMeasure.real (P.cell i) •
        (⨍ s in P.cell i, f s - g s ∂colouringMeasure)‖ := by
      rw [norm_smul, Real.norm_of_nonneg measureReal_nonneg]
    _ = ‖∫ s in P.cell i, f s - g s ∂colouringMeasure‖ := by
      congr 1
      simpa only [measureReal_restrict_apply_univ] using
        measure_smul_average (colouringMeasure.restrict (P.cell i)) (fun s => f s - g s)
    _ ≤ _ := norm_integral_le_integral_norm _

theorem averageSimple_index (P : ColourPartition) (v : Fin P.size → X) :
    P.averageSimple (P.index.map v) = P.index.map v := by
  ext t
  change (⨍ s in P.cell (P.index t), v (P.index s) ∂colouringMeasure) = v (P.index t)
  calc
    _ = ⨍ _ in P.cell (P.index t), v (P.index t) ∂colouringMeasure := by
      apply setAverage_congr_fun (P.cell_measurable _)
      exact Eventually.of_forall (fun s hs => congrArg v hs)
    _ = _ := setAverage_const (ne_of_gt (P.cell_measure_pos _)) (measure_ne_top _ _) _

/-- The one-cell partition exists, so the partition interface is non-vacuous. -/
def trivial : ColourPartition where
  size := 1
  index := SimpleFunc.const ℝ 0
  step := .const 0
  interval := by
    intro i
    refine ⟨0, 1, zero_lt_one, ?_⟩
    ext t
    change ((0 : Fin 1) = i ∧ t ∈ Ioc (0 : ℝ) 1) ↔ t ∈ Ioc (0 : ℝ) 1
    simp only [Subsingleton.elim (0 : Fin 1) i, true_and]

end ColourPartition

namespace Colouring
variable [NormedSpace ℝ X] [CompleteSpace X] {K : Set X}

/-- Finite conditional averaging on the colouring subspace. -/
def average (P : ColourPartition) (hK : Convex ℝ K) (F : Colouring K) : Colouring K :=
  ofSimple (P.averageSimple (rep F)) (P.step.map _) (P.averageSimple_mem hK _ (rep_mem F))

theorem average_lipschitz (P : ColourPartition) (hK : Convex ℝ K) :
    LipschitzWith 1 (average P hK) := by
  apply LipschitzWith.of_dist_le_mul
  intro F G
  simp only [NNReal.coe_one, one_mul]
  change dist (simpleColourL1 (P.averageSimple (rep F)))
    (simpleColourL1 (P.averageSimple (rep G))) ≤ dist F.val G.val
  rw [← rep_L1 F, ← rep_L1 G]
  exact P.averageSimple_dist_le _ _

/-- Averaging agrees with its formula on every simple representative. -/
theorem average_ofSimple (P : ColourPartition) (hK : Convex ℝ K)
    (f : ℝ →ₛ X) (hf : IntervalStep f) (hm : ∀ t, f t ∈ K) :
    average P hK (ofSimple f hf hm) =
      ofSimple (P.averageSimple f) (P.step.map _) (P.averageSimple_mem hK f hm) := by
  apply Subtype.ext
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  change dist (simpleColourL1 (P.averageSimple (rep (ofSimple f hf hm))))
    (simpleColourL1 (P.averageSimple f)) ≤ 0
  have h := P.averageSimple_dist_le (rep (ofSimple f hf hm)) f
  simpa only [rep_L1, ofSimple, dist_self] using h

/-- Cellwise constant colourings are fixed by their averaging operator. -/
theorem average_fixes_index (P : ColourPartition) (hK : Convex ℝ K)
    (v : Fin P.size → X) (hv : ∀ i, v i ∈ K) :
    average P hK (ofSimple (P.index.map v) (P.step.map v) (fun t => hv (P.index t))) =
      ofSimple (P.index.map v) (P.step.map v) (fun t => hv (P.index t)) := by
  apply (average_ofSimple P hK (P.index.map v) (P.step.map v) (fun t => hv (P.index t))).trans
  apply Subtype.ext
  change simpleColourL1 (P.averageSimple (P.index.map v)) = simpleColourL1 (P.index.map v)
  rw [P.averageSimple_index]

/-- Finite averaging is a projection on colourings. -/
theorem average_idempotent (P : ColourPartition) (hK : Convex ℝ K) :
    ∀ F, average P hK (average P hK F) = average P hK F := by
  intro F
  apply (average_ofSimple P hK (P.averageSimple (rep F)) (P.step.map _)
    (P.averageSimple_mem hK _ (rep_mem F))).trans
  apply Subtype.ext
  change simpleColourL1 (P.averageSimple (P.averageSimple (rep F))) =
    simpleColourL1 (P.averageSimple (rep F))
  exact congrArg simpleColourL1 (P.averageSimple_index _)

/-- Apply the selected nonexpansive map on each cell. -/
def localMap (Q : ColourPartition) (T : Fin Q.size → X → X)
    (hm : ∀ i, MapsTo (T i) K K) (F : Colouring K) : Colouring K :=
  ofSimple (combineSimple T Q.index (rep F)) (Q.step.combine (rep_step F) T)
    (fun t => hm (Q.index t) (rep_mem F t))

omit [NormedSpace ℝ X] [CompleteSpace X] in
theorem localMap_lipschitz (Q : ColourPartition) (T : Fin Q.size → X → X)
    (hm : ∀ i, MapsTo (T i) K K) (hn : ∀ i, IsNonexpansiveOn K (T i)) :
    LipschitzWith 1 (localMap Q T hm) := by
  apply LipschitzWith.of_dist_le_mul
  intro F G
  simp only [NNReal.coe_one, one_mul]
  change dist (simpleColourL1 _) (simpleColourL1 _) ≤ dist F G
  rw [simpleColourL1_dist, dist_rep]
  apply integral_mono
  · exact ((combineSimple T Q.index (rep F)).integrable_of_isFiniteMeasure.sub
      (combineSimple T Q.index (rep G)).integrable_of_isFiniteMeasure).norm
  · exact ((rep F).integrable_of_isFiniteMeasure.sub (rep G).integrable_of_isFiniteMeasure).norm
  · intro t
    exact hn (Q.index t) _ (rep_mem F t) _ (rep_mem G t)

end Colouring

/-- A response is a nonexpansive K-valued map on interval step colourings. -/
structure ColourResponse (K : Set X) where
  toFun : Colouring K → K
  nonexpansive : LipschitzWith 1 toFun

namespace ColourResponse
variable [NormedSpace ℝ X] [CompleteSpace X] {K : Set X}

/-- Main.tex eq:response-update. No refinement assumption is needed for nonexpansiveness. -/
def update (R : ColourResponse K) (P Q : ColourPartition) (hK : Convex ℝ K)
    (T : Fin Q.size → X → X) (hm : ∀ i, MapsTo (T i) K K)
    (hn : ∀ i, IsNonexpansiveOn K (T i)) : ColourResponse K where
  toFun F := R.toFun (Colouring.average P hK (Colouring.localMap Q T hm F))
  nonexpansive := by
    apply LipschitzWith.of_dist_le_mul
    intro F G
    have h := (R.nonexpansive.comp
      ((Colouring.average_lipschitz P hK).comp (Colouring.localMap_lipschitz Q T hm hn))).dist_le_mul F G
    simpa only [NNReal.coe_one, mul_one, one_mul, NNReal.coe_mul, Function.comp_apply] using h

@[simp] theorem update_apply (R : ColourResponse K) (P Q : ColourPartition) (hK : Convex ℝ K)
    (T : Fin Q.size → X → X) (hm : ∀ i, MapsTo (T i) K K)
    (hn : ∀ i, IsNonexpansiveOn K (T i)) (F : Colouring K) :
    (R.update P Q hK T hm hn).toFun F =
      R.toFun (Colouring.average P hK (Colouring.localMap Q T hm F)) := rfl

end ColourResponse
end Publication9
