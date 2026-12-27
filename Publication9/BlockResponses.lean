module

public import Publication9.CellDistanceBounds
public import Publication9.SimultaneousAverages

/-! Finite weighted response operators and genuine substitution inside blocks.
This is the finite-tuple construction of P⁺ in `lem:switching-obstruction`.
The inner response is applied before the action on each outer cell. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace Publication9
variable {X : Type} [NormedAddCommGroup X] {K : Set X}

/-- A response on the actual finite tuple, with the cell-weighted l¹ bound. -/
structure PartitionResponse (P : ColourPartition) (K : Set X) where
  toFun : (Fin P.size → K) → K
  dist_le : ∀ u v, dist (toFun u) (toFun v) ≤
    ∑ i, colouringMeasure.real (P.cell i) * dist (u i) (v i)

namespace ColourResponse
/-- Restrict an L¹ response to tuples constant on P. -/
def onPartition (R : ColourResponse K) (P : ColourPartition) : PartitionResponse P K where
  toFun u := R.toFun (Colouring.ofIndex P (fun i => (u i).val) (fun i => (u i).property))
  dist_le := by
    intro u v
    have h := R.nonexpansive.dist_le_mul
      (Colouring.ofIndex P (fun i => (u i).val) (fun i => (u i).property))
      (Colouring.ofIndex P (fun i => (v i).val) (fun i => (v i).property))
    rw [Colouring.ofIndex_dist] at h
    simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm] using h
end ColourResponse

namespace ColourPartition
/-- Copy the inner partition weights into every outer cell. -/
abbrev blockSubdivision (P Q : ColourPartition) : WeightedSubdivision P where
  count := fun _ => Q.size
  left i := (P.interval i).choose
  right i := (P.interval i).choose_spec.choose
  lt i := (P.interval i).choose_spec.choose_spec.1
  weights := fun _ j => colouringMeasure.real (Q.cell j)
  pos := fun _ j => ENNReal.toReal_pos (ne_of_gt (Q.cell_measure_pos j)) (measure_ne_top _ _)
  sum := fun _ => Q.cell_real_sum
  interval i := (P.interval i).choose_spec.choose_spec.2

/-- The geometric product partition has exactly the product cell masses. -/
theorem blockSubdivision_sum (P Q : ColourPartition)
    (f : Fin (P.blockSubdivision Q).partition.size → ℝ) :
    (∑ k, colouringMeasure.real ((P.blockSubdivision Q).partition.cell k) * f k) =
      ∑ i, colouringMeasure.real (P.cell i) *
        ∑ j : Fin Q.size, colouringMeasure.real (Q.cell j) * f ((P.blockSubdivision Q).child i j) := by
  let D := P.blockSubdivision Q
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
          colouringMeasure.real (Q.cell j) * colouringMeasure.real (P.cell i) := by
        have h := congrArg ENNReal.toReal (D.child_measure i j)
        change (colouringMeasure (D.partition.cell (D.child i j))).toReal =
          (ENNReal.ofReal (colouringMeasure.real (Q.cell j)) * colouringMeasure (P.cell i)).toReal at h
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal measureReal_nonneg] at h
        exact h
      rw [hm]
      ring
end ColourPartition

namespace PartitionResponse
variable {P Q : ColourPartition}

/-- Genuine substitution: each row is first evaluated by the inner response. -/
def blockSubstitute (R : PartitionResponse P K) (R₀ : PartitionResponse Q K)
    (B : Fin P.size → K → K) (hB : ∀ i u v, dist (B i u) (B i v) ≤ dist u v) :
    PartitionResponse (P.blockSubdivision Q).partition K where
  toFun u := R.toFun (fun i => B i (R₀.toFun (fun j => u ((P.blockSubdivision Q).child i j))))
  dist_le := by
    intro u v
    calc
      _ ≤ ∑ i, colouringMeasure.real (P.cell i) *
          dist (B i (R₀.toFun (fun j => u ((P.blockSubdivision Q).child i j))))
            (B i (R₀.toFun (fun j => v ((P.blockSubdivision Q).child i j)))) := R.dist_le _ _
      _ ≤ ∑ i, colouringMeasure.real (P.cell i) *
          ∑ j : Fin Q.size, colouringMeasure.real (Q.cell j) *
            dist (u ((P.blockSubdivision Q).child i j)) (v ((P.blockSubdivision Q).child i j)) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left ((hB i _ _).trans (R₀.dist_le _ _)) measureReal_nonneg
      _ = _ := (P.blockSubdivision_sum Q (fun k => dist (u k) (v k))).symm

/-- A finite compatible response has the same orbit equation as the manuscript. -/
def Compatible {S : Type} [Semigroup S] (R : PartitionResponse P K)
    (T : NonexpansiveAction S K) (labels : Fin P.size → S) (g : S) : Prop :=
  ∀ z : K, (R.toFun (fun i => ⟨T.map (labels i) z.val, T.mapsTo _ z.property⟩)).val = T.map g z.val

/-- Substitution preserves compatibility using the actual common right factors. -/
theorem blockSubstitute_compatible {S : Type} [Semigroup S]
    (T : NonexpansiveAction S K) (R : PartitionResponse P K) (R₀ : PartitionResponse Q K)
    (labels : Fin P.size → S) (labels₀ : Fin Q.size → S) (g g₀ v : S)
    (a b : Fin P.size → S) (hR : R.Compatible T labels g) (hR₀ : R₀.Compatible T labels₀ g₀)
    (hfactor : ∀ i, a i * g₀ * b i = v) :
    (R.blockSubstitute R₀ (fun i z => ⟨T.map (labels i * a i) z.val, T.mapsTo _ z.property⟩)
      (fun i (u w : K) => by
        simpa only [Subtype.dist_eq, dist_eq_norm] using
          T.nonexpansive (labels i * a i) u.val u.property w.val w.property)).Compatible T
      ((P.blockSubdivision Q).values (fun ij => labels₀ ij.2 * b ij.1)) (g * v) := by
  intro z
  let D := P.blockSubdivision Q
  have hrow (i : Fin P.size) :
      R₀.toFun (fun j => ⟨T.map (D.values (fun ij => labels₀ ij.2 * b ij.1)
        (D.child i j)) z.val, T.mapsTo _ z.property⟩) =
        ⟨T.map (g₀ * b i) z.val, T.mapsTo _ z.property⟩ := by
    have he : (fun j => (⟨T.map (D.values (fun ij => labels₀ ij.2 * b ij.1)
        (D.child i j)) z.val, T.mapsTo _ z.property⟩ : K)) =
        (fun j => (⟨T.map (labels₀ j) (T.map (b i) z.val),
          T.mapsTo _ (T.mapsTo _ z.property)⟩ : K)) := by
      funext j
      apply Subtype.ext
      change T.map (labels₀ (D.labelEquiv.symm (D.child i j)).2 *
        b (D.labelEquiv.symm (D.child i j)).1) z.val = _
      have hk : D.labelEquiv.symm (D.child i j) = (⟨i, j⟩ : D.Label) :=
        D.labelEquiv.symm_apply_apply _
      rw [hk]
      exact T.mul_apply _ _ _ z.property
    rw [he]
    apply Subtype.ext
    exact (hR₀ ⟨T.map (b i) z.val, T.mapsTo _ z.property⟩).trans
      (T.mul_apply _ _ _ z.property).symm
  have he : (fun i => (⟨T.map (labels i * a i)
      (R₀.toFun (fun j => ⟨T.map (D.values (fun ij => labels₀ ij.2 * b ij.1)
        (D.child i j)) z.val, T.mapsTo _ z.property⟩)).val,
        T.mapsTo _ (R₀.toFun _).property⟩ : K)) =
      (fun i => (⟨T.map (labels i) (T.map v z.val), T.mapsTo _ (T.mapsTo _ z.property)⟩ : K)) := by
    funext i
    apply Subtype.ext
    change T.map (labels i * a i) (R₀.toFun _).val = _
    rw [hrow i]
    rw [← T.mul_apply _ _ _ z.property, mul_assoc (labels i), ← mul_assoc (a i), hfactor i]
    exact T.mul_apply _ _ _ z.property
  change (R.toFun _).val = _
  exact (congrArg (fun u => (R.toFun u).val) he).trans
    ((hR ⟨T.map v z.val, T.mapsTo _ z.property⟩).trans
      (T.mul_apply _ _ _ z.property).symm)

end PartitionResponse
end Publication9
