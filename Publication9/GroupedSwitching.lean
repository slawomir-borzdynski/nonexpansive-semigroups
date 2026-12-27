module

public import Publication9.FamilyCompactTests
public import Publication9.CutEndpoints
public import Publication9.BoundaryAverages

/-! Grouping a switched fine tuple by its exposed mass. This is the finite-sum
identity in Main-2026-12-11.tex, proof of `lem:curve-deformation`. -/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace Publication9
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The normalized exposed part, with a prescribed value at zero mass. -/
def exposedMean {n : ℕ} (θ : PredictionWeights n) (v : Fin n → X) (x : X) : X :=
  if (∑ j, θ.val j) = 0 then x else (∑ j, θ.val j)⁻¹ • ∑ j, θ.val j • v j

theorem exposedMean_smul {n : ℕ} (θ : PredictionWeights n) (v : Fin n → X) (x : X) :
    (∑ j, θ.val j) • exposedMean θ v x = ∑ j, θ.val j • v j := by
  unfold exposedMean
  split_ifs with h
  · have hz : ∀ j, θ.val j = 0 := by
      intro j
      exact le_antisymm ((Finset.single_le_sum (fun j _ => θ.property.1 j)
        (Finset.mem_univ j)).trans_eq h) (θ.property.1 j)
    simp only [zero_smul, hz, Finset.sum_const_zero]
  · rw [smul_smul, mul_inv_cancel₀ h, one_smul]

/-- Only indices with nonzero exposed mass need belong to the convex set. -/
theorem exposedMean_mem {n : ℕ} {D : Set X} (hD : Convex ℝ D)
    (θ : PredictionWeights n) (v : Fin n → X) {x : X} (hx : x ∈ D)
    (hv : ∀ j, θ.val j ≠ 0 → v j ∈ D) : exposedMean θ v x ∈ D := by
  unfold exposedMean
  split_ifs with h
  · exact hx
  · let w : Fin n → X := fun j => if θ.val j = 0 then x else v j
    have he : (∑ j, θ.val j • w j) = ∑ j, θ.val j • v j := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : θ.val j = 0 <;> simp [w, hj]
    have hp : 0 < ∑ j, θ.val j := lt_of_le_of_ne
      (Finset.sum_nonneg (fun j _ => θ.property.1 j)) (Ne.symm h)
    have hm := hD.centerMass_mem (t := Finset.univ) (w := θ.val) (z := w)
      (fun j _ => θ.property.1 j) hp (fun j _ => by
        dsimp only [w]
        split_ifs with hj
        · exact hx
        · exact hv j hj)
    simpa only [Finset.centerMass, he] using hm

namespace ColourPartition.WeightedSubdivision
variable {P : ColourPartition} (D : WeightedSubdivision P)

/-- Coarse tuple obtained by normalizing the exposed children in each cell. -/
def groupedValues (v : D.Label → X) (x : X) (t : ℝ) (i : Fin P.size) : X :=
  exposedMean (D.cutWeights i t) (fun j => v ⟨i, j⟩) x

theorem groupedValues_mem {K : Set X} (hc : Convex ℝ K) (v : D.Label → X)
    (hv : ∀ b, v b ∈ K) (x : K) (t : ℝ) (i : Fin P.size) :
    D.groupedValues v x.val t i ∈ K :=
  exposedMean_mem hc _ _ x.property (fun j _ => hv ⟨i, j⟩)

variable [CompleteSpace X]

/-- Pure finite-sum grouping, before applying a nonlinear response. -/
theorem average_cell_switch_grouped (v : D.Label → X) (z : Fin P.size → X)
    (x : X) (t : ℝ) (i : Fin P.size) :
    (⨍ s in P.cell i, switchSimple t (D.partition.index.map (D.values v))
      (P.index.map z) s ∂colouringMeasure) =
    (⨍ s in P.cell i, switchSimple t (P.index.map (D.groupedValues v x t))
      (P.index.map z) s ∂colouringMeasure) := by
  let h := D.groupedValues v x t
  have he : (⨍ s in P.cell i, switchSimple t (P.index.map h)
      (P.index.map z) s ∂colouringMeasure) =
      predictionColour (D.cutWeights i t) (fun _ => h i) (z i) := by
    rw [← D.average_cell_switch (fun b => h b.1) z i t]
    apply setAverage_congr_fun (P.cell_measurable i)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs _
    have hp := D.refinement.index_eq s hs
    have hl : (D.labelEquiv.symm (D.partition.index s)).1 = P.index s := hp
    simp only [switchSimple, SimpleFunc.piecewise_apply, SimpleFunc.map_apply, values, hl]
  rw [D.average_cell_switch, he]
  change (1 - ∑ j, D.cutWeight i t j) • z i +
      (∑ j, D.cutWeight i t j • v ⟨i, j⟩) =
    (1 - ∑ j, D.cutWeight i t j) • z i + ∑ j, D.cutWeight i t j • h i
  rw [← Finset.sum_smul]
  congr 1
  exact (exposedMean_smul (D.cutWeights i t) (fun j => v ⟨i, j⟩) x).symm

/-- Equality in the L¹ colouring space, including its averaging projection. -/
theorem average_switch_grouped {K : Set X} (hc : Convex ℝ K)
    (v : D.Label → X) (hv : ∀ b, v b ∈ K) (z : Fin P.size → X)
    (hz : ∀ i, z i ∈ K) (x : K) (t : ℝ) :
    Colouring.average P hc (Colouring.switch t
      (Colouring.ofIndex D.partition (D.values v) (fun k => hv (D.labelEquiv.symm k)))
      (Colouring.ofIndex P z hz)) =
    Colouring.average P hc (Colouring.switch t
      (Colouring.ofIndex P (D.groupedValues v x.val t) (D.groupedValues_mem hc v hv x t))
      (Colouring.ofIndex P z hz)) := by
  unfold Colouring.ofIndex
  erw [Colouring.switch_ofSimple, Colouring.average_ofSimple,
    Colouring.switch_ofSimple, Colouring.average_ofSimple]
  apply Subtype.ext
  change simpleColourL1 _ = simpleColourL1 _
  apply congrArg simpleColourL1
  ext s
  exact D.average_cell_switch_grouped v z x.val t (P.index s)

/-- The grouped tuple represents the same response curve at the switch time. -/
theorem coarsen_curve_grouped {K : Set X} (R : ColourResponse K) (hc : Convex ℝ K)
    (v : D.Label → X) (hv : ∀ b, v b ∈ K) (z : Fin P.size → X)
    (hz : ∀ i, z i ∈ K) (x : K) (t : ℝ) :
    (R.coarsen P hc).curve
      (Colouring.ofIndex D.partition (D.values v) (fun k => hv (D.labelEquiv.symm k)))
      (Colouring.ofIndex P z hz) t =
    (R.coarsen P hc).curve
      (Colouring.ofIndex P (D.groupedValues v x.val t) (D.groupedValues_mem hc v hv x t))
      (Colouring.ofIndex P z hz) t := by
  exact congrArg (fun H => (R.toFun H).val) (D.average_switch_grouped hc v hv z hz x t)

end ColourPartition.WeightedSubdivision
end Publication9
