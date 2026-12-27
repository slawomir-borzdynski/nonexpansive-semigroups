module

public import Publication9.OrderedResponseRefinement
public import Publication9.FiniteBlockCurves

/-! Deformation of a represented response and its actual adaptive refinement. -/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Semigroup S] {K : Set X}

namespace PartitionResponse
/-- Averaging on the representing partition does not change the operator. -/
theorem toColourResponse_coarsen {P : ColourPartition} (A : PartitionResponse P K)
    (hc : Convex ℝ K) : (A.toColourResponse hc).coarsen P hc = A.toColourResponse hc := by
  unfold ColourResponse.coarsen
  congr 1
  funext F
  change A.toFun (P.cellTuple hc (Colouring.average P hc F)) = A.toFun (P.cellTuple hc F)
  rw [P.cellTuple_average]
end PartitionResponse

namespace FamilyDeformationData
variable {T : NonexpansiveAction S K} {L : Set (Ultrafilter S)}
    {O : OrderedColourPartition} {P : PartitionResponse O.partition K}
    {labels : Fin O.partition.size → S} {hc : Convex ℝ K} {y x : K}
    {ω : Ultrafilter S} {r τ : ℝ}

/-- The selected reference limit is the original represented curve. -/
theorem gammaX_eq_of_finite
    (B : FamilyDeformationData (T.colourFamily O.partition labels y)
      (P.toColourResponse hc) hc x ω r τ)
    (Γ : ℝ → X)
    (hΓ : ∀ t ∈ Icc (0 : ℝ) 1, WeakTendsto
      (fun a => (P.toColourResponse hc).curve (Colouring.const x)
        ((T.colourFamily O.partition labels y).colouring a) t) (ω : Filter S) (Γ t)) :
    ∀ t ∈ Icc (0 : ℝ) 1, B.gammaX t = Γ t := by
  intro t ht
  apply (toWeakSpace ℝ X).injective
  have h := B.gammaX_weak t
  rw [P.toColourResponse_coarsen hc] at h
  exact tendsto_nhds_unique h (hΓ t ht)

/-- The induced compatible finite datum on the actual adaptive subdivision. -/
def finiteDatum
    (B : FamilyDeformationData (T.colourFamily O.partition labels y)
      (P.toColourResponse hc) hc x ω r τ)
    (g : S) (horbit : P.Compatible T labels g) (hω : ω ∈ L) :
    FiniteActionResponseData T L where
  partition := B.subdivision.partition
  response := P.refine hc B.subdivision.partition
  labels := fun j => labels (B.subdivision.refinement.parent j)
  element := g
  orbit := horbit.refine hc B.subdivision.refinement
  ultrafilter := ω
  ultrafilter_mem := hω

/-- Adaptive candidates form exactly the tuple required by the block construction. -/
theorem finiteDatum_target
    (B : FamilyDeformationData (T.colourFamily O.partition labels y)
      (P.toColourResponse hc) hc x ω r τ)
    (g : S) (horbit : P.Compatible T labels g) (hω : ω ∈ L) :
    (B.finiteDatum g horbit hω).target
      (fun j => B.candidate (B.subdivision.labelEquiv.symm j)) y =
      Colouring.ofIndex B.subdivision.partition (B.subdivision.values B.values)
        (fun j => O.familyValues_mem (T.colourFamily O.partition labels y)
          B.data (B.subdivision.labelEquiv.symm j)) := by
  apply Subtype.ext
  change simpleColourL1 _ = simpleColourL1 _
  congr 1

/-- The deformed weak curve supplies hG for exists_block_curve on the real refinement. -/
theorem finiteDatum_gamma_weak
    (B : FamilyDeformationData (T.colourFamily O.partition labels y)
      (P.toColourResponse hc) hc x ω r τ)
    (g : S) (horbit : P.Compatible T labels g) (hω : ω ∈ L) :
    ∀ t ∈ Icc (0 : ℝ) 1, WeakTendsto
      (fun a => ((B.finiteDatum g horbit hω).asData hc).response.curve
        ((B.finiteDatum g horbit hω).target
          (fun j => B.candidate (B.subdivision.labelEquiv.symm j)) y)
        (((B.finiteDatum g horbit hω).asData hc).reference y a) t)
      (ω : Filter S) (B.gamma t) := by
  let D : FiniteActionResponseData T L := {
    partition := O.partition
    response := P
    labels := labels
    element := g
    orbit := horbit
    ultrafilter := ω
    ultrafilter_mem := hω }
  have he (a : S) (t : ℝ) :
      ((B.finiteDatum g horbit hω).asData hc).response.curve
        ((B.finiteDatum g horbit hω).target
          (fun j => B.candidate (B.subdivision.labelEquiv.symm j)) y)
        (((B.finiteDatum g horbit hω).asData hc).reference y a) t =
      ((P.toColourResponse hc).coarsen O.partition hc).curve
        (Colouring.ofIndex B.subdivision.partition (B.subdivision.values B.values)
          (fun j => O.familyValues_mem (T.colourFamily O.partition labels y)
            B.data (B.subdivision.labelEquiv.symm j)))
        ((T.colourFamily O.partition labels y).colouring a) t := by
    rw [B.finiteDatum_target g horbit hω]
    have href := D.refine_reference hc B.subdivision.partition B.subdivision.refinement y a
    change ((B.finiteDatum g horbit hω).asData hc).reference y a =
      (D.asData hc).reference y a at href
    unfold ColourResponse.curve
    rw [href]
    change (((P.refine hc B.subdivision.partition).toColourResponse hc).toFun _).val = _
    rw [P.refine_response hc B.subdivision.refinement, P.toColourResponse_coarsen hc]
    rfl
  intro t _
  simpa only [he] using B.gamma_weak t

/-- The deformed curve can be approximated at all adaptive cell boundaries. -/
theorem exists_finite_block_curve [Nonempty S]
    (B : FamilyDeformationData (T.colourFamily O.partition labels y)
      (P.toColourResponse hc) hc x ω r τ)
    (g : S) (horbit : P.Compatible T labels g) (hω : ω ∈ L)
    (E : FiniteActionResponseData T L)
    (hw : WeaklyCompact K) (hd : Metric.diam K = 1)
    (hLR : LeftReversible S) (hL : ∀ v, Ultrafilter.map (fun a => v * a) '' L = L)
    (δ : ℝ) (hδ : 0 ≤ δ) (hxy : ‖(E.response.toFun (fun _ => x)).val - y.val‖ ≤ δ) :
    ∃ (D' : FiniteActionResponseData T L) (β : ℝ → X),
      (D'.asData hc).IsCurveFrom y x β ∧ LipschitzOnWith 1 β (Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ((B.finiteDatum g horbit hω).partition.blockSubdivision E.partition).IsBoundary t →
        ‖β t - B.gamma t‖ ≤ δ := by
  exact (B.finiteDatum g horbit hω).exists_block_curve E hw hc hd hLR hL
    (fun j => B.candidate (B.subdivision.labelEquiv.symm j)) x y δ hδ hxy
    B.gamma (B.finiteDatum_gamma_weak g horbit hω)
end FamilyDeformationData
end Publication9
