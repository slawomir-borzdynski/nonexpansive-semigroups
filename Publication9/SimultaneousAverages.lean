module
public import Publication9.SimultaneousRefinement
public import Publication9.WeightedUpdate

/-! Coarse means for a simultaneous weighted subdivision, including local maps. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace Publication9
namespace ColourPartition.WeightedSubdivision
variable {P : ColourPartition} (D : WeightedSubdivision P)

/-- Transfer a value on each dependent label to the encoded fine index. -/
def values {Y : Type*} (v : D.Label → Y) : Fin D.partition.size → Y :=
  fun k => v (D.labelEquiv.symm k)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

/-- The weighted value of the children of each coarse cell. -/
def means (v : D.Label → X) (i : Fin P.size) : X :=
  ∑ j, D.weights i j • v ⟨i, j⟩

theorem means_mem (hK : Convex ℝ K) (v : D.Label → X) (hv : ∀ b, v b ∈ K)
    (i : Fin P.size) : D.means v i ∈ K := by
  exact hK.sum_mem (fun j _ => (D.pos i j).le) (D.sum i) (fun j _ => hv ⟨i, j⟩)

variable [CompleteSpace X]

/-- Integrating on a coarse cell selects exactly its own children. -/
theorem integral_cell_values (v : D.Label → X) (i : Fin P.size) :
    (∫ t in P.cell i, D.values v (D.partition.index t) ∂colouringMeasure) =
      colouringMeasure.real (P.cell i) • D.means v i := by
  rw [D.refinement.integral_index_on]
  let f : Fin D.partition.size → X := fun k =>
    if D.refinement.parent k = i then colouringMeasure.real (D.partition.cell k) • D.values v k else 0
  change (∑ k, f k) = _
  calc
    _ = ∑ b : D.Label, f (D.labelEquiv b) := (D.labelEquiv.sum_comp f).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      have hp (a : Fin P.size) (j : Fin (D.count a)) :
          D.refinement.parent (D.labelEquiv ⟨a, j⟩) = a := by
        simpa only [child] using D.child_parent a j
      simp only [f, hp, values, Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single i]
      · simp only [ite_true]
        unfold means
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [smul_smul]
        congr 1
        have hm := congrArg ENNReal.toReal (D.child_measure i j)
        simpa only [child, ENNReal.toReal_mul, ENNReal.toReal_ofReal (D.pos i j).le,
          measureReal_def, mul_comm] using hm
      · intro a _ hne
        simp only [hne, ite_false, Finset.sum_const_zero]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))

/-- The average on every coarse cell is the weighted mean of its children. -/
theorem average_cell_values (v : D.Label → X) (i : Fin P.size) :
    (⨍ t in P.cell i, D.values v (D.partition.index t) ∂colouringMeasure) = D.means v i := by
  rw [setAverage_eq, D.integral_cell_values, smul_smul, inv_mul_cancel₀, one_smul]
  exact (measureReal_ne_zero_iff).mpr (ne_of_gt (P.cell_measure_pos i))

theorem averageSimple_values (v : D.Label → X) :
    P.averageSimple (D.partition.index.map (D.values v)) = P.index.map (D.means v) := by
  ext t
  change (⨍ s in P.cell (P.index t), D.values v (D.partition.index s) ∂colouringMeasure) = _
  exact D.average_cell_values v (P.index t)

/-- The full averaging formula on the K-valued L¹ colouring space. -/
theorem average_colouring (hK : Convex ℝ K) (v : D.Label → X) (hv : ∀ b, v b ∈ K) :
    Colouring.average P hK (Colouring.ofIndex D.partition (D.values v)
      (fun k => hv (D.labelEquiv.symm k))) =
      Colouring.ofIndex P (D.means v) (D.means_mem hK v hv) := by
  unfold Colouring.ofIndex
  erw [Colouring.average_ofSimple]
  apply Subtype.ext
  change simpleColourL1 _ = simpleColourL1 _
  exact congrArg simpleColourL1 (D.averageSimple_values v)

/-- Coarse averaging of a local map at x gives the mean of the values A_b(x) on every cell. -/
theorem average_localMap_const (hK : Convex ℝ K) (A : D.Label → X → X)
    (hA : ∀ b, MapsTo (A b) K K) (x : K) :
    Colouring.average P hK (Colouring.localMap D.partition (D.values A)
      (fun k => hA (D.labelEquiv.symm k)) (Colouring.const x)) =
      Colouring.ofIndex P (D.means (fun b => A b x.val))
        (D.means_mem hK (fun b => A b x.val) (fun b => hA b x.property)) := by
  erw [Colouring.localMap_const]
  have h := D.average_colouring hK (fun b => A b x.val) (fun b => hA b x.property)
  unfold values at h ⊢
  exact h

end ColourPartition.WeightedSubdivision
end Publication9
