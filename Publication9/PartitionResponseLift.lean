module

public import Publication9.BlockResponses
public import Publication9.FamilyResponseSurface

/-! Lift finite weighted responses to L¹ colourings by cell averaging. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators
namespace Publication9
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {K : Set X}

namespace ColourPartition
/-- Every cell average of a finite K-valued colouring is in convex K. -/
theorem average_cell_mem (P : ColourPartition) (hc : Convex ℝ K) (F : Colouring K)
    (i : Fin P.size) : (⨍ t in P.cell i, Colouring.rep F t ∂colouringMeasure) ∈ K := by
  obtain ⟨a, b, hab, he⟩ := P.interval i
  have hb : b ∈ P.cell i ∩ Ioc (0 : ℝ) 1 := by
    change b ∈ (P.index ⁻¹' {i}) ∩ Ioc (0 : ℝ) 1
    rw [he]
    exact ⟨hab, le_rfl⟩
  have h := P.averageSimple_mem hc (Colouring.rep F) (Colouring.rep_mem F) b
  change (⨍ t in P.cell (P.index b), Colouring.rep F t ∂colouringMeasure) ∈ K at h
  rw [show P.index b = i from hb.1] at h
  exact h

/-- The finite tuple of cell averages, before application of a response. -/
def cellTuple (P : ColourPartition) (hc : Convex ℝ K) (F : Colouring K) : Fin P.size → K :=
  fun i => ⟨_, P.average_cell_mem hc F i⟩

@[simp] theorem cellTuple_ofIndex (P : ColourPartition) (hc : Convex ℝ K) (u : Fin P.size → K) :
    P.cellTuple hc (Colouring.ofIndex P (fun i => (u i).val) (fun i => (u i).property)) = u := by
  funext i
  apply Subtype.ext
  let F := Colouring.ofIndex P (fun j => (u j).val) (fun j => (u j).property)
  have he : Colouring.rep F =ᵐ[colouringMeasure] P.index.map (fun j => (u j).val) :=
    (Integrable.toL1_eq_toL1_iff _ _ (Colouring.rep F).integrable_of_isFiniteMeasure
      (P.index.map (fun j => (u j).val)).integrable_of_isFiniteMeasure).mp (Colouring.rep_L1 F)
  change (⨍ t in P.cell i, Colouring.rep _ t ∂colouringMeasure) = (u i).val
  calc
    _ = ⨍ t in P.cell i, (u (P.index t)).val ∂colouringMeasure :=
      setAverage_congr_fun (P.cell_measurable i) (he.mono (fun _ h _ => h))
    _ = ⨍ _ in P.cell i, (u i).val ∂colouringMeasure :=
      setAverage_congr_fun (P.cell_measurable i)
        (Eventually.of_forall (fun t ht => congrArg (fun j => (u j).val) ht))
    _ = _ := setAverage_const (ne_of_gt (P.cell_measure_pos i)) (measure_ne_top _ _) _
end ColourPartition

namespace PartitionResponse
variable {P : ColourPartition}

/-- Extend a finite response by cell averaging; no weak continuity is used. -/
def toColourResponse (R : PartitionResponse P K) (hc : Convex ℝ K) : ColourResponse K where
  toFun F := R.toFun (P.cellTuple hc F)
  nonexpansive := by
    apply LipschitzWith.of_dist_le_mul
    intro F G
    simp only [NNReal.coe_one, one_mul]
    calc
      _ ≤ ∑ i, colouringMeasure.real (P.cell i) *
          dist (P.cellTuple hc F i) (P.cellTuple hc G i) := R.dist_le _ _
      _ = dist (Colouring.average P hc F) (Colouring.average P hc G) := by
        symm
        change dist
          (Colouring.ofIndex P (fun i => (P.cellTuple hc F i).val) (fun i => (P.cellTuple hc F i).property))
          (Colouring.ofIndex P (fun i => (P.cellTuple hc G i).val) (fun i => (P.cellTuple hc G i).property)) = _
        rw [Colouring.ofIndex_dist]
        simp only [Subtype.dist_eq, dist_eq_norm]
      _ ≤ dist F G := by
        simpa only [NNReal.coe_one, one_mul] using (Colouring.average_lipschitz P hc).dist_le_mul F G

@[simp] theorem toColourResponse_ofIndex (R : PartitionResponse P K) (hc : Convex ℝ K)
    (u : Fin P.size → K) :
    (R.toColourResponse hc).toFun
      (Colouring.ofIndex P (fun i => (u i).val) (fun i => (u i).property)) = R.toFun u := by
  change R.toFun (P.cellTuple hc _) = _
  rw [P.cellTuple_ofIndex hc u]

/-- Finite compatibility becomes the original L¹ orbit equation. -/
theorem Compatible.toColourResponse {S : Type} [Semigroup S]
    {T : NonexpansiveAction S K} {R : PartitionResponse P K}
    {labels : Fin P.size → S} {g : S} (hR : R.Compatible T labels g) (hc : Convex ℝ K) :
    OrbitResponse T (R.toColourResponse hc) (P.index.map labels) (P.step.map labels) g := by
  intro z
  rw [orbitColouring_index]
  exact (congrArg Subtype.val (toColourResponse_ofIndex R hc
    (fun i => ⟨T.map (labels i) z.val, T.mapsTo _ z.property⟩))).trans (hR z)

/-- Restricting and extending a response gives exactly its coarse averaging. -/
theorem onPartition_toColourResponse (R : ColourResponse K) (P : ColourPartition)
    (hc : Convex ℝ K) (F : Colouring K) :
    ((R.onPartition P).toColourResponse hc).toFun F = (R.coarsen P hc).toFun F := by
  rfl

end PartitionResponse
end Publication9
