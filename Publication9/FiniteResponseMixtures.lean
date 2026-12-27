module

public import Publication9.FiniteActionResponses

/-! Finite mixtures of actual finite responses on a dependent sum of cells. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators
namespace Publication9
namespace ColourPartition

/-- Copy the masses of a possibly different inner partition into each outer cell. -/
def heterogeneousSubdivision (P : ColourPartition) (Q : Fin P.size → ColourPartition) :
    WeightedSubdivision P :=
  .ofWeights P (fun i => (Q i).size)
    (fun i j => colouringMeasure.real ((Q i).cell j))
    (fun i j => ENNReal.toReal_pos (ne_of_gt ((Q i).cell_measure_pos j)) (measure_ne_top _ _))
    (fun i => (Q i).cell_real_sum)

/-- The dependent concatenation has the product cell masses. -/
theorem heterogeneousSubdivision_sum (P : ColourPartition) (Q : Fin P.size → ColourPartition)
    (f : Fin (P.heterogeneousSubdivision Q).partition.size → ℝ) :
    (∑ k, colouringMeasure.real ((P.heterogeneousSubdivision Q).partition.cell k) * f k) =
      ∑ i, colouringMeasure.real (P.cell i) *
        ∑ j : Fin (Q i).size, colouringMeasure.real ((Q i).cell j) *
          f ((P.heterogeneousSubdivision Q).child i j) := by
  let D := P.heterogeneousSubdivision Q
  calc
    _ = ∑ ij : D.Label, colouringMeasure.real (D.partition.cell (D.child ij.1 ij.2)) *
        f (D.child ij.1 ij.2) := (D.labelEquiv.sum_comp _).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hm : colouringMeasure.real (D.partition.cell (D.child i j)) =
          colouringMeasure.real ((Q i).cell j) * colouringMeasure.real (P.cell i) := by
        have h := congrArg ENNReal.toReal (D.child_measure i j)
        change (colouringMeasure (D.partition.cell (D.child i j))).toReal =
          (ENNReal.ofReal (colouringMeasure.real ((Q i).cell j)) * colouringMeasure (P.cell i)).toReal at h
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal measureReal_nonneg] at h
        exact h
      rw [hm]
      ring
end ColourPartition

variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Semigroup S] {K : Set X}
namespace PartitionResponse

/-- Weighted finite responses act independently on the disjoint rows. -/
def mixture (P : ColourPartition) (Q : Fin P.size → ColourPartition)
    (A : ∀ i, PartitionResponse (Q i) K) (hc : Convex ℝ K) :
    PartitionResponse (P.heterogeneousSubdivision Q).partition K where
  toFun u := ⟨∑ i, colouringMeasure.real (P.cell i) •
      (A i |>.toFun (fun j => u ((P.heterogeneousSubdivision Q).child i j))).val,
    hc.sum_mem (fun _ _ => measureReal_nonneg) P.cell_real_sum (fun i _ => (A i |>.toFun _).property)⟩
  dist_le := by
    intro u v
    let D := P.heterogeneousSubdivision Q
    let U : ∀ i, K := fun i => (A i).toFun (fun j => u (D.child i j))
    let V : ∀ i, K := fun i => (A i).toFun (fun j => v (D.child i j))
    rw [Subtype.dist_eq, dist_eq_norm]
    change ‖(∑ i, colouringMeasure.real (P.cell i) • (U i).val) -
      (∑ i, colouringMeasure.real (P.cell i) • (V i).val)‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, ‖colouringMeasure.real (P.cell i) • (U i).val -
          colouringMeasure.real (P.cell i) • (V i).val‖ := norm_sum_le _ _
      _ = ∑ i, colouringMeasure.real (P.cell i) * dist (U i) (V i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        simp only [Subtype.dist_eq, dist_eq_norm]
      _ ≤ ∑ i, colouringMeasure.real (P.cell i) *
          ∑ j : Fin (Q i).size, colouringMeasure.real ((Q i).cell j) *
            dist (u (D.child i j)) (v (D.child i j)) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left ((A i).dist_le _ _) measureReal_nonneg
      _ = _ := (P.heterogeneousSubdivision_sum Q (fun k => dist (u k) (v k))).symm

/-- Common right factors make the weighted mixture compatible. -/
theorem mixture_compatible (P : ColourPartition) (Q : Fin P.size → ColourPartition)
    (A : ∀ i, PartitionResponse (Q i) K) (hc : Convex ℝ K)
    (T : NonexpansiveAction S K) (labels : ∀ i, Fin (Q i).size → S) (g : Fin P.size → S)
    (horbit : ∀ i, (A i).Compatible T (labels i) (g i))
    (v : S) (b : Fin P.size → S) (hfactor : ∀ i, g i * b i = v) :
    (mixture P Q A hc).Compatible T
      ((P.heterogeneousSubdivision Q).values (fun ij => labels ij.1 ij.2 * b ij.1)) v := by
  intro z
  let D := P.heterogeneousSubdivision Q
  have hrow (i : Fin P.size) :
      ((A i).toFun (fun j => ⟨T.map (D.values (fun ij => labels ij.1 ij.2 * b ij.1)
        (D.child i j)) z.val, T.mapsTo _ z.property⟩)).val = T.map v z.val := by
    have he : (fun j => (⟨T.map (D.values (fun ij => labels ij.1 ij.2 * b ij.1)
        (D.child i j)) z.val, T.mapsTo _ z.property⟩ : K)) =
        (fun j => (⟨T.map (labels i j) (T.map (b i) z.val),
          T.mapsTo _ (T.mapsTo _ z.property)⟩ : K)) := by
      funext j
      apply Subtype.ext
      change T.map (labels (D.labelEquiv.symm (D.child i j)).1
        (D.labelEquiv.symm (D.child i j)).2 * b (D.labelEquiv.symm (D.child i j)).1) z.val = _
      have hk : D.labelEquiv.symm (D.child i j) = (⟨i, j⟩ : D.Label) :=
        D.labelEquiv.symm_apply_apply _
      rw [hk]
      exact T.mul_apply _ _ _ z.property
    exact (congrArg (fun u => ((A i).toFun u).val) he).trans
      ((horbit i ⟨T.map (b i) z.val, T.mapsTo _ z.property⟩).trans
        ((T.mul_apply _ _ _ z.property).symm.trans (congrArg (fun s => T.map s z.val) (hfactor i))))
  change (∑ i, colouringMeasure.real (P.cell i) •
    ((A i).toFun (fun j => ⟨T.map (D.values (fun ij => labels ij.1 ij.2 * b ij.1)
      (D.child i j)) z.val, T.mapsTo _ z.property⟩)).val) = T.map v z.val
  simp only [hrow, ← Finset.sum_smul, P.cell_real_sum, one_smul]
end PartitionResponse

namespace FiniteActionResponseData
variable {T : NonexpansiveAction S K} {L : Set (Ultrafilter S)}

/-- A convex mixture retains an actual finite representation. -/
def mixture (P : ColourPartition) (D : Fin P.size → FiniteActionResponseData T L)
    (hc : Convex ℝ K) (v : S) (b : Fin P.size → S)
    (hfactor : ∀ i, (D i).element * b i = v) (ω : Ultrafilter S) (hω : ω ∈ L) :
    FiniteActionResponseData T L where
  partition := (P.heterogeneousSubdivision (fun i => (D i).partition)).partition
  response := PartitionResponse.mixture P (fun i => (D i).partition) (fun i => (D i).response) hc
  labels := (P.heterogeneousSubdivision (fun i => (D i).partition)).values
    (fun ij => (D ij.1).labels ij.2 * b ij.1)
  element := v
  orbit := PartitionResponse.mixture_compatible P (fun i => (D i).partition)
    (fun i => (D i).response) hc T (fun i => (D i).labels) (fun i => (D i).element)
    (fun i => (D i).orbit) v b hfactor
  ultrafilter := ω
  ultrafilter_mem := hω

/-- The diagonal of the new finite response is the desired weighted combination. -/
theorem mixture_diagonal (P : ColourPartition) (D : Fin P.size → FiniteActionResponseData T L)
    (hc : Convex ℝ K) (v : S) (b : Fin P.size → S)
    (hfactor : ∀ i, (D i).element * b i = v) (ω : Ultrafilter S) (hω : ω ∈ L) (x : K) :
    ((mixture P D hc v b hfactor ω hω).response.toFun (fun _ => x)).val =
      ∑ i, colouringMeasure.real (P.cell i) • ((D i).response.toFun (fun _ => x)).val := rfl

/-- Left reversibility closes finite represented diagonals under weighted mixtures. -/
theorem exists_mixture [Nonempty S] (P : ColourPartition)
    (D : Fin P.size → FiniteActionResponseData T L) (hc : Convex ℝ K)
    (hLR : LeftReversible S) (ω : Ultrafilter S) (hω : ω ∈ L) :
    ∃ E : FiniteActionResponseData T L, ∀ x : K,
      (E.response.toFun (fun _ => x)).val =
        ∑ i, colouringMeasure.real (P.cell i) • ((D i).response.toFun (fun _ => x)).val := by
  obtain ⟨v, b, hf⟩ := hLR.exists_common_right_multiple (fun i => (D i).element)
  exact ⟨mixture P D hc v b hf ω hω, fun x => mixture_diagonal P D hc v b hf ω hω x⟩
end FiniteActionResponseData
end Publication9
