module

public import Publication9.BlockResponseApproximation
public import Publication9.BoundaryAverages

/-! The block estimate on actual L¹ switched colourings at outer endpoints. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Publication9
variable {X : Type} [NormedAddCommGroup X] {K : Set X}

namespace ColourPartition.WeightedSubdivision
variable {P : ColourPartition} (D : WeightedSubdivision P)

/-- At an outer boundary, each inner block switches as a whole. -/
theorem switch_block_boundary (t : ℝ) (ht : D.IsBoundary t)
    (x : K) (v : D.Label → X) (hv : ∀ ij, v ij ∈ K) :
    Colouring.switch t (Colouring.const x)
      (Colouring.ofIndex D.partition (D.values v) (fun k => hv (D.labelEquiv.symm k))) =
      Colouring.ofIndex D.partition
        (D.values (fun ij => if D.right ij.1 ≤ t then x.val else v ij))
        (fun k => by
          dsimp only [values]
          split_ifs
          · exact x.property
          · exact hv _) := by
  unfold Colouring.const Colouring.ofIndex
  erw [Colouring.switch_ofSimple]
  apply Subtype.ext
  change simpleColourL1 _ = simpleColourL1 _
  apply simpleColourL1_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hp : (D.labelEquiv.symm (D.partition.index s)).1 = P.index s :=
    D.refinement.index_eq s hs
  have he := D.mem_cut_iff_at_boundary t ht hs
  simp only [switchSimple, SimpleFunc.piecewise_apply, SimpleFunc.const_apply,
    SimpleFunc.map_apply, ColourPartition.WeightedSubdivision.values]
  simp only [hp]
  by_cases h : s ∈ Ioc (0 : ℝ) t
  · simp only [h, he.mp h, ite_true]
  · have hn : ¬ D.right (P.index s) ≤ t := fun h' => h (he.mpr h')
    simp only [h, hn, ite_false]
end ColourPartition.WeightedSubdivision

private theorem ofIndex_eq_of_pointwise (P : ColourPartition) (v w : Fin P.size → X)
    (hv : ∀ i, v i ∈ K) (hw : ∀ i, w i ∈ K) (h : ∀ i, v i = w i) :
    Colouring.ofIndex P v hv = Colouring.ofIndex P w hw := by
  apply Subtype.ext
  change simpleColourL1 _ = simpleColourL1 _
  congr 1
  ext s
  exact h (P.index s)

namespace PartitionResponse
variable [NormedSpace ℝ X] [CompleteSpace X] {P Q : ColourPartition}

/-- The manuscript endpoint bound, for the genuine substituted L¹ response. -/
theorem actionBlock_curve_boundary_le {S : Type} [Semigroup S]
    (T : NonexpansiveAction S K) (R : PartitionResponse P K) (R₀ : PartitionResponse Q K)
    (hc : Convex ℝ K) (labels : Fin P.size → S) (labels₀ : Fin Q.size → S) (g₀ v : S)
    (a b : Fin P.size → S) (hR₀ : R₀.Compatible T labels₀ g₀)
    (hfactor : ∀ i, a i * g₀ * b i = v) (t : ℝ) (ht : (P.blockSubdivision Q).IsBoundary t)
    (x y z : K) (δ : ℝ) (hδ : 0 ≤ δ)
    (hxy : ‖(R₀.toFun (fun _ => x)).val - y.val‖ ≤ δ) :
    ‖((R.actionBlock T R₀ labels a).toColourResponse hc).curve (Colouring.const x)
        (orbitColouring T
          ((P.blockSubdivision Q).partition.index.map
            ((P.blockSubdivision Q).values (fun ij => labels₀ ij.2 * b ij.1)))
          ((P.blockSubdivision Q).partition.step.map _) z) t -
      (R.toColourResponse hc).curve
        (Colouring.ofIndex P (fun i => T.map (labels i * a i) y.val)
          (fun i => T.mapsTo _ y.property))
        (orbitColouring T (P.index.map (fun i => labels i * v)) (P.step.map _) z) t‖ ≤ δ := by
  let D := P.blockSubdivision Q
  let u : Fin D.partition.size → K := D.values (fun ij => if D.right ij.1 ≤ t then x else
    ⟨T.map (labels₀ ij.2 * b ij.1) z.val, T.mapsTo _ z.property⟩)
  let w : Fin P.size → K := fun i => if D.right i ≤ t then
    ⟨T.map (labels i * a i) y.val, T.mapsTo _ y.property⟩ else
    ⟨T.map (labels i * v) z.val, T.mapsTo _ z.property⟩
  have hleft : Colouring.switch t (Colouring.const x)
      (orbitColouring T (D.partition.index.map (D.values (fun ij => labels₀ ij.2 * b ij.1)))
        (D.partition.step.map _) z) =
      Colouring.ofIndex D.partition (fun k => (u k).val) (fun k => (u k).property) := by
    have horbit : orbitColouring T
        (D.partition.index.map (D.values (fun ij => labels₀ ij.2 * b ij.1))) (D.partition.step.map _) z =
        Colouring.ofIndex D.partition (D.values (fun ij => T.map (labels₀ ij.2 * b ij.1) z.val))
          (fun k => T.mapsTo _ z.property) := by
      apply Subtype.ext
      change simpleColourL1 _ = simpleColourL1 _
      congr 1
    rw [horbit]
    refine (D.switch_block_boundary t ht x (fun ij => T.map (labels₀ ij.2 * b ij.1) z.val)
      (fun ij => T.mapsTo _ z.property)).trans ?_
    apply ofIndex_eq_of_pointwise
    intro k
    simp only [u, ColourPartition.WeightedSubdivision.values]
    split_ifs <;> rfl
  have hright : Colouring.switch t
      (Colouring.ofIndex P (fun i => T.map (labels i * a i) y.val) (fun i => T.mapsTo _ y.property))
      (orbitColouring T (P.index.map (fun i => labels i * v)) (P.step.map _) z) =
      Colouring.ofIndex P (fun i => (w i).val) (fun i => (w i).property) := by
    rw [orbitColouring_index]
    erw [D.switch_coarse_boundary t ht (fun i => T.map (labels i * a i) y.val)
      (fun i => T.map (labels i * v) z.val)
      (fun i => T.mapsTo _ y.property) (fun i => T.mapsTo _ z.property)]
    apply ofIndex_eq_of_pointwise
    intro i
    simp only [ColourPartition.WeightedSubdivision.boundaryValues, w]
    split_ifs <;> rfl
  simp only [ColourResponse.curve]
  rw [hleft, hright, toColourResponse_ofIndex, toColourResponse_ofIndex]
  simpa only [Subtype.dist_eq, dist_eq_norm, u, w] using
    R.actionBlock_mixed_close T R₀ labels labels₀ g₀ v a b hR₀ hfactor
      (fun i => D.right i ≤ t) x y z δ hδ hxy

end PartitionResponse
end Publication9
