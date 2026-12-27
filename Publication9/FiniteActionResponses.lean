module

public import Publication9.BlockResponseEndpoints
public import Publication9.ActionResponseFrom
public import Publication9.ActionResponseLift

/-! The RNP family with an explicit finite weighted representation.
It is closed under the genuine block substitution, with independent y and x. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Semigroup S] {K : Set X}

/-- Restriction to cell-constant inputs retains the compatibility equation. -/
theorem OrbitResponse.onPartition {T : NonexpansiveAction S K} {R : ColourResponse K}
    (P : ColourPartition) (labels : Fin P.size → S) (g : S)
    (hR : OrbitResponse T R (P.index.map labels) (P.step.map labels) g) :
    (R.onPartition P).Compatible T labels g := by
  intro z
  have h := hR z
  rw [orbitColouring_index] at h
  exact h

/-- A member of the response family retains its finite partition and operator. -/
structure FiniteActionResponseData (T : NonexpansiveAction S K) (L : Set (Ultrafilter S)) where
  partition : ColourPartition
  response : PartitionResponse partition K
  labels : Fin partition.size → S
  element : S
  orbit : response.Compatible T labels element
  ultrafilter : Ultrafilter S
  ultrafilter_mem : ultrafilter ∈ L

namespace FiniteActionResponseData
variable {T : NonexpansiveAction S K} {L : Set (Ultrafilter S)}

/-- The L¹ interpretation is an existing two-point action response datum. -/
def asData (D : FiniteActionResponseData T L) (hc : Convex ℝ K) : ActionResponseData T L where
  response := D.response.toColourResponse hc
  labels := D.partition.index.map D.labels
  labels_step := D.partition.step.map _
  element := D.element
  orbit := D.orbit.toColourResponse hc
  ultrafilter := D.ultrafilter
  ultrafilter_mem := D.ultrafilter_mem

/-- The initial one-cell response belongs to the finite family. -/
def initial (hc : Convex ℝ K) (g : S) (ω : Ultrafilter S) (hω : ω ∈ L) :
    FiniteActionResponseData T L where
  partition := ColourPartition.trivial
  response := (ColourResponse.averaging hc).onPartition ColourPartition.trivial
  labels := fun _ => g
  element := g
  orbit := (show OrbitResponse T (ColourResponse.averaging hc)
    (ColourPartition.trivial.index.map (fun _ => g)) (ColourPartition.trivial.step.map _) g from by
      simpa only [ColourPartition.trivial, SimpleFunc.map_const] using averaging_orbitResponse hc T g).onPartition _ _ _
  ultrafilter := ω
  ultrafilter_mem := hω

/-- The block construction stays in the represented family. -/
def block (D E : FiniteActionResponseData T L) (a b : Fin D.partition.size → S) (v : S)
    (hfactor : ∀ i, a i * E.element * b i = v) (ω : Ultrafilter S) (hω : ω ∈ L) :
    FiniteActionResponseData T L where
  partition := (D.partition.blockSubdivision E.partition).partition
  response := D.response.actionBlock T E.response D.labels a
  labels := (D.partition.blockSubdivision E.partition).values (fun ij => E.labels ij.2 * b ij.1)
  element := D.element * v
  orbit := D.response.actionBlock_compatible T E.response D.labels E.labels D.element E.element v a b
    D.orbit E.orbit hfactor
  ultrafilter := ω
  ultrafilter_mem := hω

/-- Left reversibility supplies all right factors and a preimage ultrafilter. -/
theorem exists_block [Nonempty S] (D E : FiniteActionResponseData T L)
    (hLR : LeftReversible S) (hL : ∀ v, Ultrafilter.map (fun a => v * a) '' L = L)
    (a : Fin D.partition.size → S) :
    ∃ (v : S) (b : Fin D.partition.size → S) (hfactor : ∀ i, a i * E.element * b i = v)
      (ω : Ultrafilter S) (hω : ω ∈ L),
      Ultrafilter.map (fun a => v * a) (D.block E a b v hfactor ω hω).ultrafilter = D.ultrafilter := by
  obtain ⟨v, b, hfactor⟩ := hLR.exists_common_right_multiple (fun i => a i * E.element)
  obtain ⟨ω, hω, hmap⟩ := exists_left_ultrafilter_preimage L v (hL v)
    D.ultrafilter D.ultrafilter_mem
  exact ⟨v, b, hfactor, ω, hω, hmap⟩
end FiniteActionResponseData

/-- Only responses with an explicit finite representation enter this RNP family. -/
def FiniteActionResponseCurvesFrom (T : NonexpansiveAction S K) (L : Set (Ultrafilter S))
    (hc : Convex ℝ K) (y x : K) : Set (ℝ → X) :=
  {Γ | ∃ D : FiniteActionResponseData T L, (D.asData hc).IsCurveFrom y x Γ}

theorem finiteActionResponseCurvesFrom_nonempty [Nonempty S] (T : NonexpansiveAction S K)
    (L : Set (Ultrafilter S)) (hw : WeaklyCompact K) (hc : Convex ℝ K)
    (hd : Metric.diam K = 1) (hL : L.Nonempty) (y x : K) :
    (FiniteActionResponseCurvesFrom T L hc y x).Nonempty := by
  obtain ⟨ω, hω⟩ := hL
  let g : S := Classical.choice inferInstance
  let D : FiniteActionResponseData T L := FiniteActionResponseData.initial hc g ω hω
  obtain ⟨Γ, _, hΓ, _⟩ := (D.asData hc).exists_curve_from hw hd y x
  exact ⟨Γ, D, hΓ⟩

/-- Variation stability inside the finite represented family. -/
theorem exists_variation_stable_finite_action_curve_from [Nonempty S] (hRNP : HasRNP X)
    (T : NonexpansiveAction S K) (L : Set (Ultrafilter S)) (hw : WeaklyCompact K)
    (hc : Convex ℝ K) (hd : Metric.diam K = 1) (hL : L.Nonempty) (y x : K)
    (c : ℝ) (hcpos : 0 < c) :
    ∃ (D : FiniteActionResponseData T L) (Γ : ℝ → X), (D.asData hc).IsCurveFrom y x Γ ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ (D' : FiniteActionResponseData T L) (β : ℝ → X),
        (D'.asData hc).IsCurveFrom y x β → (∀ t ∈ Icc (0 : ℝ) 1, ‖β t - Γ t‖ < ε) →
        eVariationOn (fun t => β t - Γ t) (Icc (0 : ℝ) 1) < ENNReal.ofReal c := by
  obtain ⟨Γ, ⟨D, hD⟩, ε, hε, hstable⟩ := variation_stability_of_rnp hRNP
    (FiniteActionResponseCurvesFrom T L hc y x)
    (finiteActionResponseCurvesFrom_nonempty T L hw hc hd hL y x) 1
    (fun Γ ⟨D, hD⟩ => (D.asData hc).isCurveFrom_lipschitz hd y x hD) c hcpos
  exact ⟨D, Γ, hD, ε, hε, fun D' β hβ hclose => hstable β ⟨D', hβ⟩ hclose⟩

end Publication9
