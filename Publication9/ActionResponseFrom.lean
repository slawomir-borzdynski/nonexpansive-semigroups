module

public import Publication9.ActionColourFamily
public import Publication9.VariationStability

/-! Compatible response curves with independent orbit start y and target x.
This is the family used in Main-2026-12-11.tex `lem:switching-obstruction`. -/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Semigroup S] {K : Set X}

namespace ActionResponseData
variable {T : NonexpansiveAction S K} {L : Set (Ultrafilter S)}

/-- The orbit starts in y; the switched constant is x. -/
def IsCurveFrom (D : ActionResponseData T L) (y x : K) (Γ : ℝ → X) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, WeakTendsto
    (fun a => D.response.curve (Colouring.const x) (D.reference y a) t)
    (D.ultrafilter : Filter S) (Γ t)

theorem isCurveFrom_lipschitz (D : ActionResponseData T L) (hd : Metric.diam K = 1)
    (y x : K) {Γ : ℝ → X} (hΓ : D.IsCurveFrom y x Γ) :
    LipschitzOnWith 1 Γ (Icc (0 : ℝ) 1) := by
  exact lipschitzOnWith_of_pointwise_weakTendsto _ Γ 1 _
    (fun a => D.response.curve_lipschitzOn_diam_one hd (Colouring.const x) (D.reference y a)) hΓ

theorem exists_curve_from (D : ActionResponseData T L) (hw : WeaklyCompact K)
    (hd : Metric.diam K = 1) (y x : K) :
    ∃ Γ : ℝ → X, MapsTo Γ (Icc (0 : ℝ) 1) K ∧ D.IsCurveFrom y x Γ ∧
      LipschitzOnWith 1 Γ (Icc (0 : ℝ) 1) := by
  obtain ⟨Γ, hΓK, hΓ, hlip⟩ := exists_weak_response_curve_lipschitz hw hd
    (fun _ : S => D.response) (fun _ => Colouring.const x) (D.reference y) D.ultrafilter
  exact ⟨Γ, fun t _ => hΓK t, fun t _ => hΓ t, hlip⟩

end ActionResponseData

/-- All compatible weak response curves with the prescribed y and x. -/
def ActionResponseCurvesFrom (T : NonexpansiveAction S K) (L : Set (Ultrafilter S)) (y x : K) :
    Set (ℝ → X) := {Γ | ∃ D : ActionResponseData T L, D.IsCurveFrom y x Γ}

theorem actionResponseCurvesFrom_nonempty [Nonempty S] (T : NonexpansiveAction S K)
    (L : Set (Ultrafilter S)) (hw : WeaklyCompact K) (hc : Convex ℝ K)
    (hd : Metric.diam K = 1) (hL : L.Nonempty) (y x : K) :
    (ActionResponseCurvesFrom T L y x).Nonempty := by
  obtain ⟨ω, hω⟩ := hL
  let g : S := Classical.choice inferInstance
  let D : ActionResponseData T L := ActionResponseData.initial hc g ω hω
  obtain ⟨Γ, _, hΓ, _⟩ := D.exists_curve_from hw hd y x
  exact ⟨Γ, D, hΓ⟩

/-- The RNP supplies a stable member of the correct two-point curve family. -/
theorem exists_variation_stable_action_curve_from [Nonempty S] (hRNP : HasRNP X)
    (T : NonexpansiveAction S K) (L : Set (Ultrafilter S)) (hw : WeaklyCompact K)
    (hc : Convex ℝ K) (hd : Metric.diam K = 1) (hL : L.Nonempty) (y x : K)
    (c : ℝ) (hcpos : 0 < c) :
    ∃ (D : ActionResponseData T L) (Γ : ℝ → X), D.IsCurveFrom y x Γ ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ (D' : ActionResponseData T L) (β : ℝ → X),
        D'.IsCurveFrom y x β → (∀ t ∈ Icc (0 : ℝ) 1, ‖β t - Γ t‖ < ε) →
        eVariationOn (fun t => β t - Γ t) (Icc (0 : ℝ) 1) < ENNReal.ofReal c := by
  obtain ⟨Γ, ⟨D, hD⟩, ε, hε, hstable⟩ := variation_stability_of_rnp hRNP
    (ActionResponseCurvesFrom T L y x)
    (actionResponseCurvesFrom_nonempty T L hw hc hd hL y x) 1
    (fun Γ ⟨D, hD⟩ => D.isCurveFrom_lipschitz hd y x hD) c hcpos
  exact ⟨D, Γ, hD, ε, hε, fun D' β hβ hclose => hstable β ⟨D', hβ⟩ hclose⟩

/-- Coarsening preserves the orbit equation on coarse labels. -/
theorem OrbitResponse.coarsen {T : NonexpansiveAction S K} {R : ColourResponse K}
    (P : ColourPartition) (hc : Convex ℝ K) (labels : Fin P.size → S) (g : S)
    (hR : OrbitResponse T R (P.index.map labels) (P.step.map labels) g) :
    OrbitResponse T (R.coarsen P hc) (P.index.map labels) (P.step.map labels) g := by
  intro z
  change (R.toFun (Colouring.average P hc
    (orbitColouring T (P.index.map labels) (P.step.map labels) z))).val = T.map g z.val
  rw [average_orbitColouring_index hc T P labels z]
  exact hR z

/-- The reference curve in the deformation data belongs to the RNP family. -/
theorem FamilyDeformationData.gammaX_mem_actionResponseCurvesFrom
    {T : NonexpansiveAction S K} {O : OrderedColourPartition}
    (labels : Fin O.partition.size → S) (y x : K) (R : ColourResponse K) (g : S)
    (hc : Convex ℝ K) (L : Set (Ultrafilter S)) (ω : Ultrafilter S) (hω : ω ∈ L)
    (hR : OrbitResponse T R (O.partition.index.map labels) (O.partition.step.map labels) g)
    {r τ : ℝ} (B : FamilyDeformationData (T.colourFamily O.partition labels y) R hc x ω r τ) :
    B.gammaX ∈ ActionResponseCurvesFrom T L y x := by
  let D : ActionResponseData T L := {
    response := R.coarsen O.partition hc
    labels := O.partition.index.map labels
    labels_step := O.partition.step.map labels
    element := g
    orbit := hR.coarsen O.partition hc labels g
    ultrafilter := ω
    ultrafilter_mem := hω }
  refine ⟨D, ?_⟩
  intro t _
  change WeakTendsto (fun a => (R.coarsen O.partition hc).curve (Colouring.const x)
    (orbitColouring T ((O.partition.index.map labels).map (fun s => s * a))
      ((O.partition.step.map labels).map _) y) t) (ω : Filter S) (B.gammaX t)
  simpa only [NonexpansiveAction.colourFamily_colouring] using B.gammaX_weak t

end Publication9
