module

public import Publication9.PartitionResponseLift

/-! The two block identities and the uniform error at a whole-block switch. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [Semigroup S] {K : Set X}
namespace PartitionResponse
variable {P Q : ColourPartition}

/-- A common error bound on all output blocks bounds the outer response error. -/
theorem blockSubstitute_dist_le (R : PartitionResponse P K) (R₀ : PartitionResponse Q K)
    (B : Fin P.size → K → K) (hB : ∀ i u v, dist (B i u) (B i v) ≤ dist u v)
    (u : Fin (P.blockSubdivision Q).partition.size → K) (z : Fin P.size → K) (δ : ℝ)
    (h : ∀ i, dist (B i (R₀.toFun (fun j => u ((P.blockSubdivision Q).child i j)))) (z i) ≤ δ) :
    dist ((R.blockSubstitute R₀ B hB).toFun u) (R.toFun z) ≤ δ := by
  calc
    _ ≤ ∑ i, colouringMeasure.real (P.cell i) *
        dist (B i (R₀.toFun (fun j => u ((P.blockSubdivision Q).child i j)))) (z i) := R.dist_le _ _
    _ ≤ ∑ i, colouringMeasure.real (P.cell i) * δ := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (h i) measureReal_nonneg
    _ = δ := by rw [← Finset.sum_mul, P.cell_real_sum, one_mul]

/-- The block response used for a nonexpansive action. -/
def actionBlock (T : NonexpansiveAction S K) (R : PartitionResponse P K)
    (R₀ : PartitionResponse Q K) (labels a : Fin P.size → S) :
    PartitionResponse (P.blockSubdivision Q).partition K :=
  R.blockSubstitute R₀ (fun i z => ⟨T.map (labels i * a i) z.val, T.mapsTo _ z.property⟩)
    (fun i (u w : K) => by
      simpa only [Subtype.dist_eq, dist_eq_norm] using
        T.nonexpansive (labels i * a i) u.val u.property w.val w.property)

/-- The exact orbit equation of P⁺. -/
theorem actionBlock_compatible (T : NonexpansiveAction S K)
    (R : PartitionResponse P K) (R₀ : PartitionResponse Q K)
    (labels : Fin P.size → S) (labels₀ : Fin Q.size → S) (g g₀ v : S)
    (a b : Fin P.size → S) (hR : R.Compatible T labels g) (hR₀ : R₀.Compatible T labels₀ g₀)
    (hfactor : ∀ i, a i * g₀ * b i = v) :
    (R.actionBlock T R₀ labels a).Compatible T
      ((P.blockSubdivision Q).values (fun ij => labels₀ ij.2 * b ij.1)) (g * v) :=
  blockSubstitute_compatible T R R₀ labels labels₀ g g₀ v a b hR hR₀ hfactor

/-- At a whole-block switch, the switched blocks approximate g and the
unswitched blocks reproduce the translated reference exactly. -/
theorem actionBlock_mixed_close (T : NonexpansiveAction S K)
    (R : PartitionResponse P K) (R₀ : PartitionResponse Q K)
    (labels : Fin P.size → S) (labels₀ : Fin Q.size → S) (g₀ v : S)
    (a b : Fin P.size → S) (hR₀ : R₀.Compatible T labels₀ g₀)
    (hfactor : ∀ i, a i * g₀ * b i = v) (χ : Fin P.size → Prop) [DecidablePred χ]
    (x y z : K) (δ : ℝ) (hδ : 0 ≤ δ)
    (hxy : ‖(R₀.toFun (fun _ => x)).val - y.val‖ ≤ δ) :
    dist ((R.actionBlock T R₀ labels a).toFun
      ((P.blockSubdivision Q).values (fun ij => if χ ij.1 then x else
        ⟨T.map (labels₀ ij.2 * b ij.1) z.val, T.mapsTo _ z.property⟩)))
      (R.toFun (fun i => if χ i then
        ⟨T.map (labels i * a i) y.val, T.mapsTo _ y.property⟩ else
        ⟨T.map (labels i * v) z.val, T.mapsTo _ z.property⟩)) ≤ δ := by
  let D := P.blockSubdivision Q
  apply R.blockSubstitute_dist_le R₀ _ _ _ _ δ
  intro i
  have hk (j : Fin Q.size) : D.labelEquiv.symm (D.child i j) = (⟨i, j⟩ : D.Label) :=
    D.labelEquiv.symm_apply_apply _
  by_cases hi : χ i
  · have he : (fun j => D.values (fun ij => if χ ij.1 then x else
          (⟨T.map (labels₀ ij.2 * b ij.1) z.val, T.mapsTo _ z.property⟩ : K)) (D.child i j)) =
        (fun _ : Fin Q.size => x) := by
      funext j
      change (if χ (D.labelEquiv.symm (D.child i j)).1 then x else _) = x
      rw [hk j]
      simp only [hi, ite_true]
    change dist (⟨T.map (labels i * a i) (R₀.toFun _).val, _⟩ : K) _ ≤ δ
    rw [he]
    simpa only [hi, ite_true, Subtype.dist_eq, dist_eq_norm] using
      (T.nonexpansive (labels i * a i) (R₀.toFun (fun _ => x)).val
        (R₀.toFun _).property y.val y.property).trans hxy
  · have he : (fun j => D.values (fun ij => if χ ij.1 then x else
          (⟨T.map (labels₀ ij.2 * b ij.1) z.val, T.mapsTo _ z.property⟩ : K)) (D.child i j)) =
        (fun j => (⟨T.map (labels₀ j) (T.map (b i) z.val),
          T.mapsTo _ (T.mapsTo _ z.property)⟩ : K)) := by
      funext j
      apply Subtype.ext
      change (if χ (D.labelEquiv.symm (D.child i j)).1 then x else _).val = _
      rw [hk j]
      simp only [hi, ite_false]
      exact T.mul_apply _ _ _ z.property
    change dist (⟨T.map (labels i * a i) (R₀.toFun _).val, _⟩ : K) _ ≤ δ
    simp only [hi, ite_false, Subtype.dist_eq, dist_eq_norm]
    rw [he, hR₀ ⟨T.map (b i) z.val, T.mapsTo _ z.property⟩,
      ← T.mul_apply g₀ (b i) z.val z.property,
      ← T.mul_apply (labels i * a i) (g₀ * b i) z.val z.property,
      mul_assoc (labels i), ← mul_assoc (a i), hfactor i]
    simpa only [sub_self, norm_zero] using hδ

end PartitionResponse
end Publication9
