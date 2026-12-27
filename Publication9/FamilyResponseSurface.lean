module

public import Publication9.ColourFamilySelection
public import Publication9.WeakCurveLimits
public import Publication9.CellDistanceBounds

/-! Simultaneous weak limits parametrized by time and arbitrary coarse
colourings, for the compact test sets in `lem:curve-deformation`.
Our switch takes its first colouring on (0,t]; hence the target tuple is
its first argument, while the reference family is its second argument. -/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace Publication9
variable {X A : Type} [NormedAddCommGroup X] {K : Set X}

namespace Colouring
/-- Switching is a contraction in the first colouring as well. -/
theorem switch_first_dist_le (t : ℝ) (F G W : Colouring K) :
    dist (switch t F W) (switch t G W) ≤ dist F G := by
  change dist (simpleColourL1 (switchSimple t (rep F) (rep W)))
    (simpleColourL1 (switchSimple t (rep G) (rep W))) ≤ _
  rw [simpleColourL1_dist, dist_rep]
  apply integral_mono
  · exact ((switchSimple t (rep F) (rep W)).integrable_of_isFiniteMeasure.sub
      (switchSimple t (rep G) (rep W)).integrable_of_isFiniteMeasure).norm
  · exact ((rep F).integrable_of_isFiniteMeasure.sub (rep G).integrable_of_isFiniteMeasure).norm
  · intro s
    by_cases hs : s ∈ Ioc (0 : ℝ) t <;>
      simp [switchSimple, SimpleFunc.piecewise_apply, hs]

/-- Coarse tuples embed contractively for the finite-product supremum metric. -/
theorem ofIndex_dist_le (P : ColourPartition) (v w : Fin P.size → K) :
    dist (ofIndex P (fun i => (v i).val) (fun i => (v i).property))
      (ofIndex P (fun i => (w i).val) (fun i => (w i).property)) ≤ dist v w := by
  rw [ofIndex_dist]
  calc
    _ ≤ ∑ i : Fin P.size, colouringMeasure.real (P.cell i) * dist v w := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
      simpa only [Subtype.dist_eq, dist_eq_norm] using dist_le_pi_dist v w i
    _ = dist v w := by rw [← Finset.sum_mul, P.cell_real_sum, one_mul]
end Colouring

variable [NormedSpace ℝ X] [CompleteSpace X] {P : ColourPartition}
namespace ColourResponse

/-- Extend the aggregator on coarse tuples by coarse averaging. -/
def coarsen (R : ColourResponse K) (P : ColourPartition) (hc : Convex ℝ K) :
    ColourResponse K where
  toFun F := R.toFun (Colouring.average P hc F)
  nonexpansive := by
    simpa only [one_mul, Function.comp_def] using R.nonexpansive.comp (Colouring.average_lipschitz P hc)

/-- Time and the target colouring control the response uniformly in its reference. -/
theorem curve_target_dist_le (R : ColourResponse K) (hd : Metric.diam K = 1)
    (H H' W : Colouring K) (t u : Icc (0 : ℝ) 1) :
    ‖R.curve H W t - R.curve H' W u‖ ≤ dist t u + dist H H' := by
  calc
    _ ≤ ‖R.curve H W t - R.curve H W u‖ + ‖R.curve H W u - R.curve H' W u‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ dist t u + dist H H' := by
      apply add_le_add
      · simpa only [Subtype.dist_eq, dist_eq_norm, one_mul, NNReal.coe_one] using
          (R.curve_lipschitzOn_diam_one hd H W).dist_le_mul t t.property u u.property
      · have hb := (R.nonexpansive.dist_le_mul
          (Colouring.switch u H W) (Colouring.switch u H' W)).trans
            (by simpa only [one_mul, NNReal.coe_one] using Colouring.switch_first_dist_le (u : ℝ) H H' W)
        simpa only [curve, Subtype.dist_eq, dist_eq_norm] using hb
end ColourResponse

namespace ColourFamily

/-- All weak limits of the response are chosen together; their dependence
on both parameters is norm Lipschitz. No weak continuity is assumed. -/
theorem exists_response_surface (F : ColourFamily K P A) (R : ColourResponse K)
    (hw : WeaklyCompact K) (hc : Convex ℝ K) (hd : Metric.diam K = 1)
    (ω : Ultrafilter A) :
    ∃ Φ : Icc (0 : ℝ) 1 × (Fin P.size → K) → X,
      (∀ z, Φ z ∈ K) ∧
      (∀ z, WeakTendsto (fun a => (R.coarsen P hc).curve
        (Colouring.ofIndex P (fun i => (z.2 i).val) (fun i => (z.2 i).property))
        (F.colouring a) z.1) (ω : Filter A) (Φ z)) ∧
      LipschitzWith 2 Φ := by
  obtain ⟨Φ, hΦK, hΦweak⟩ := exists_pointwise_weak_ultrafilter_limit hw
    (fun (a : A) (z : Icc (0 : ℝ) 1 × (Fin P.size → K)) => (R.coarsen P hc).curve
      (Colouring.ofIndex P (fun i => (z.2 i).val) (fun i => (z.2 i).property))
      (F.colouring a) z.1)
    (fun a z => (R.coarsen P hc).curve_mem _ _ _) ω
  refine ⟨Φ, hΦK, hΦweak, LipschitzWith.of_dist_le_mul ?_⟩
  intro z z'
  rw [dist_eq_norm]
  apply norm_sub_le_of_weakTendsto (hΦweak z) (hΦweak z')
  apply Eventually.of_forall
  intro a
  calc
    _ ≤ dist z.1 z'.1 + dist
        (Colouring.ofIndex P (fun i => (z.2 i).val) (fun i => (z.2 i).property))
        (Colouring.ofIndex P (fun i => (z'.2 i).val) (fun i => (z'.2 i).property)) :=
      (R.coarsen P hc).curve_target_dist_le hd _ _ _ z.1 z'.1
    _ ≤ dist z.1 z'.1 + dist z.2 z'.2 :=
      add_le_add le_rfl (Colouring.ofIndex_dist_le P z.2 z'.2)
    _ ≤ (2 : ℝ) * dist z z' := by
      rw [Prod.dist_eq]
      change dist z.1 z'.1 + dist z.2 z'.2 ≤ 2 * max (dist z.1 z'.1) (dist z.2 z'.2)
      linarith [le_max_left (dist z.1 z'.1) (dist z.2 z'.2),
        le_max_right (dist z.1 z'.1) (dist z.2 z'.2)]

/-- The selected response surface takes norm-compact tuple sets to
norm-compact sets, supplying Q_n before choosing the next candidate. -/
theorem exists_compact_surface (F : ColourFamily K P A) (R : ColourResponse K)
    (hw : WeaklyCompact K) (hc : Convex ℝ K) (hd : Metric.diam K = 1)
    (ω : Ultrafilter A) {D : Set X} (hD : IsCompact D) (hDK : D ⊆ K) :
    ∃ Φ : Icc (0 : ℝ) 1 × (Fin P.size → K) → X,
      (∀ z, Φ z ∈ K) ∧
      (∀ z, WeakTendsto (fun a => (R.coarsen P hc).curve
        (Colouring.ofIndex P (fun i => (z.2 i).val) (fun i => (z.2 i).property))
        (F.colouring a) z.1) (ω : Filter A) (Φ z)) ∧
      IsCompact (range (fun z : Icc (0 : ℝ) 1 × (Fin P.size → D) =>
        Φ (z.1, fun i => ⟨(z.2 i).val, hDK (z.2 i).property⟩))) := by
  obtain ⟨Φ, hΦK, hΦweak, hΦlip⟩ := F.exists_response_surface R hw hc hd ω
  refine ⟨Φ, hΦK, hΦweak, ?_⟩
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  apply isCompact_range
  apply hΦlip.continuous.comp
  fun_prop

end ColourFamily
end Publication9
