module

public import Publication9.StepPrimitiveVariation
public import Publication9.OrderedResponseRefinement

/-! The geometric obstruction in `prop:rnp-characterization`: a supplied
bounded bush yields a uniformly oscillating family of actual primitives.
No implication from failure of vector-measure RNP to a bush is assumed. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
namespace Publication9
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- A bush split with explicit fine labels, their parent map and exact coarse means. -/
theorem exists_bush_partition_refinement {B : Set X} {ε : ℝ}
    (hB : HasBushSplittings B ε) (P : ColourPartition)
    (g : Fin P.size → X) (hg : ∀ i, g i ∈ B) :
    ∃ (Q : ColourPartition) (R : ColourPartition.Refinement Q P) (v : Fin Q.size → X),
      (∀ i, v i ∈ B) ∧ (∀ i, ε ≤ ‖v i - g (R.parent i)‖) ∧
      P.averageSimple (Q.index.map v) = P.index.map g := by
  classical
  let d : ∀ i : Fin P.size, BushSplit B ε (g i) := fun i => (hB (g i) (hg i)).some
  let D := ColourPartition.WeightedSubdivision.ofWeights P
    (fun i => (d i).size) (fun i => (d i).weight)
    (fun i => (d i).pos) (fun i => (d i).sum)
  let v : D.Label → X := fun b => (d b.1).point b.2
  have hmean : D.means v = g := by
    funext i
    exact (d i).mean
  exact ⟨D.partition, D.refinement, D.values v,
    (fun i => (d (D.labelEquiv.symm i).1).mem _),
    (fun i => (d (D.labelEquiv.symm i).1).separated _),
    (D.averageSimple_values v).trans (congrArg (fun z => P.index.map z) hmean)⟩

omit [CompleteSpace X] in
/-- Taking primitives commutes with subtraction of simple densities. -/
theorem stepPrimitive_sub (f g : SimpleFunc ℝ X) (t : ℝ) :
    stepPrimitive (f - g) t = stepPrimitive f t - stepPrimitive g t := by
  change (∫ s in (0 : ℝ)..t, f s - g s) = _
  exact intervalIntegral.integral_sub
    ⟨f.integrable_of_isFiniteMeasure, f.integrable_of_isFiniteMeasure⟩
    ⟨g.integrable_of_isFiniteMeasure, g.integrable_of_isFiniteMeasure⟩

omit [CompleteSpace X] in
/-- Values of a density outside the unit interval do not affect its primitive there. -/
theorem stepPrimitive_congr_unit (f g : SimpleFunc ℝ X)
    (h : ∀ t ∈ Ioc (0 : ℝ) 1, f t = g t) (t : Icc (0 : ℝ) 1) :
    stepPrimitive f t = stepPrimitive g t := by
  unfold stepPrimitive
  rw [intervalIntegral.integral_of_le t.property.1,
    intervalIntegral.integral_of_le t.property.1]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  exact h s ⟨hs.1, hs.2.trans t.property.2⟩

omit [CompleteSpace X] in
/-- Equal cell averages imply equal integrals on each genuine cell. -/
theorem ColourPartition.integral_cell_of_average_eq (P : ColourPartition)
    (f g : SimpleFunc ℝ X) (h : P.averageSimple f = P.averageSimple g)
    (i : Fin P.size) :
    (∫ t in P.cell i, f t ∂colouringMeasure) =
      ∫ t in P.cell i, g t ∂colouringMeasure := by
  obtain ⟨a, b, hab, hcell⟩ := P.interval i
  have hb : b ∈ P.cell i ∩ Ioc (0 : ℝ) 1 := by
    rw [ColourPartition.cell, hcell]
    exact ⟨hab, le_rfl⟩
  have hav := congrArg (fun F : SimpleFunc ℝ X => F b) h
  change (⨍ t in P.cell (P.index b), f t ∂colouringMeasure) =
    (⨍ t in P.cell (P.index b), g t ∂colouringMeasure) at hav
  rw [hb.1] at hav
  calc
    _ = colouringMeasure.real (P.cell i) •
        (⨍ t in P.cell i, f t ∂colouringMeasure) :=
      by simpa only [measureReal_restrict_apply_univ] using
        (measure_smul_average (colouringMeasure.restrict (P.cell i)) f).symm
    _ = colouringMeasure.real (P.cell i) •
        (⨍ t in P.cell i, g t ∂colouringMeasure) := congrArg _ hav
    _ = _ := by simpa only [measureReal_restrict_apply_univ] using
      measure_smul_average (colouringMeasure.restrict (P.cell i)) g

/-- Exact cell averages force primitive agreement at every ordered coarse cut. -/
theorem OrderedColourPartition.primitive_eq_at_cuts (O : OrderedColourPartition)
    (f g : SimpleFunc ℝ X) (h : O.partition.averageSimple f = O.partition.averageSimple g)
    (k : ℕ) (hk : k ≤ O.partition.size) :
    stepPrimitive f (O.cut k) = stepPrimitive g (O.cut k) := by
  induction k with
  | zero => simp [O.first, stepPrimitive]
  | succ k ih =>
    have hkn : k < O.partition.size := by omega
    let i : Fin O.partition.size := ⟨k, hkn⟩
    have hlt : O.cut k < O.cut (k + 1) :=
      O.strict hkn.le hk (Nat.lt_succ_self k)
    have hc (q : SimpleFunc ℝ X) :
        (∫ s in O.cut k..O.cut (k + 1), q s) =
          ∫ s in O.partition.cell i, q s ∂colouringMeasure := by
      rw [intervalIntegral.integral_of_le hlt.le]
      change (∫ s in Ioc (O.cut k) (O.cut (k + 1)), q s) =
        ∫ s, q s ∂((volume.restrict (Ioc (0 : ℝ) 1)).restrict (O.partition.cell i))
      rw [Measure.restrict_restrict (O.partition.cell_measurable i), O.interval i]
    have hi : stepPrimitive f (O.cut (k + 1)) - stepPrimitive f (O.cut k) =
        stepPrimitive g (O.cut (k + 1)) - stepPrimitive g (O.cut k) := by
      rw [stepPrimitive_increment, stepPrimitive_increment, hc f, hc g]
      exact O.partition.integral_cell_of_average_eq f g h i
    rw [ih hkn.le] at hi
    exact sub_left_inj.mp hi

/-- Matching coarse means and a fine mesh give uniform primitive closeness. -/
theorem OrderedColourPartition.primitive_close (O : OrderedColourPartition)
    (f g : SimpleFunc ℝ X) (M : ℝ≥0)
    (hf : ∀ t, ‖f t‖ ≤ M) (hg : ∀ t, ‖g t‖ ≤ M)
    (hmean : O.partition.averageSimple f = O.partition.averageSimple g)
    {δ η : ℝ} (hδ : 0 < δ) (hbound : 2 * (M : ℝ) * η < δ)
    (hmesh : ∀ i : Fin O.partition.size, O.cut (i.val + 1) - O.cut i.val < η) :
    ∀ t : Icc (0 : ℝ) 1, ‖stepPrimitive f t - stepPrimitive g t‖ < δ := by
  intro t
  by_cases ht0 : (t : ℝ) = 0
  · simpa only [ht0, stepPrimitive, intervalIntegral.integral_same, sub_self, norm_zero]
      using hδ
  have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
  let i := O.partition.index t
  have ht : (t : ℝ) ∈ Ioc (O.cut i.val) (O.cut (i.val + 1)) := by
    rw [← O.interval i]
    exact ⟨rfl, htpos, t.property.2⟩
  have heq := O.primitive_eq_at_cuts f g hmean i.val i.isLt.le
  have hfl := stepPrimitive_lipschitz f M hf
  have hgl := stepPrimitive_lipschitz g M hg
  calc
    ‖stepPrimitive f t - stepPrimitive g t‖ =
        ‖(stepPrimitive f t - stepPrimitive f (O.cut i.val)) -
          (stepPrimitive g t - stepPrimitive g (O.cut i.val))‖ := by
      congr 1
      rw [heq]
      abel
    _ ≤ ‖stepPrimitive f t - stepPrimitive f (O.cut i.val)‖ +
        ‖stepPrimitive g t - stepPrimitive g (O.cut i.val)‖ := norm_sub_le _ _
    _ ≤ (M : ℝ) * |(t : ℝ) - O.cut i.val| +
        (M : ℝ) * |(t : ℝ) - O.cut i.val| := add_le_add
      (by simpa only [dist_eq_norm, Real.norm_eq_abs] using hfl.dist_le_mul t (O.cut i.val))
      (by simpa only [dist_eq_norm, Real.norm_eq_abs] using hgl.dist_le_mul t (O.cut i.val))
    _ = 2 * (M : ℝ) * ((t : ℝ) - O.cut i.val) := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
      ring
    _ ≤ 2 * (M : ℝ) * η := mul_le_mul_of_nonneg_left
      (by linarith [hmesh i, ht.2]) (by positivity)
    _ < δ := hbound

/-- A nonempty bounded exact bush contradicts condition (3) of the manuscript. -/
theorem not_piecewiseAffineVariationStability_of_bush {B : Set X} {ε : ℝ}
    (hne : B.Nonempty) (hε : 0 < ε) (M : ℝ≥0)
    (hM : ∀ x ∈ B, ‖x‖ ≤ M) (hB : HasBushSplittings B ε) :
    ¬ HasPiecewiseAffineVariationStability X := by
  classical
  let R : Set (Icc (0 : ℝ) 1 → X) := {γ | ∃ (P : ColourPartition)
    (g : Fin P.size → X), (∀ i, g i ∈ B) ∧
      γ = fun t : Icc (0 : ℝ) 1 => stepPrimitive (P.index.map g) t}
  have hR : R.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨_, ColourPartition.trivial, (fun _ => x), (fun _ => hx), rfl⟩
  have hP : ∀ γ ∈ R, IsPiecewiseAffineUnitCurve γ := by
    rintro γ ⟨P, g, hg, rfl⟩
    exact stepPrimitive_isPiecewiseAffine P g
  have hlip : ∀ γ ∈ R, LipschitzWith M γ := by
    rintro γ ⟨P, g, hg, rfl⟩
    exact (lipschitz_restrict_unit_iff _ _).mpr
      (stepPrimitive_lipschitz (P.index.map g) M
        (fun t => hM _ (hg (P.index t)))).lipschitzOnWith
  apply not_variationStabilityFor_of_oscillation R hR hP M hlip ε hε
  rintro γ ⟨P, g, hg, rfl⟩ δ hδ
  let η : ℝ := δ / (2 * (M : ℝ) + 1)
  have hη : 0 < η := div_pos hδ (by positivity)
  have hbound : 2 * (M : ℝ) * η < δ := by
    dsimp [η]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 2 * (M : ℝ) + 1)]
    nlinarith
  obtain ⟨O, A, hmesh⟩ := OrderedColourPartition.exists_fine_refinement P η hη
  let z : Fin O.partition.size → X := fun i => g (A.parent i)
  have hz : ∀ i, z i ∈ B := fun i => hg (A.parent i)
  have heq : ∀ t : Icc (0 : ℝ) 1,
      stepPrimitive (O.partition.index.map z) t = stepPrimitive (P.index.map g) t := by
    apply stepPrimitive_congr_unit
    intro t ht
    exact congrArg g (A.index_eq t ht)
  obtain ⟨Q, D, v, hv, hsep, hmean⟩ := exists_bush_partition_refinement hB O.partition z hz
  let β : Icc (0 : ℝ) 1 → X := fun t => stepPrimitive (Q.index.map v) t
  refine ⟨β, ⟨Q, v, hv, rfl⟩, ?_, ?_⟩
  · intro t
    change ‖stepPrimitive (Q.index.map v) t - stepPrimitive (P.index.map g) t‖ < δ
    rw [← heq t]
    exact O.primitive_close _ _ M (fun s => hM _ (hv (Q.index s)))
      (fun s => hM _ (hz (O.partition.index s)))
      (hmean.trans (O.partition.averageSimple_index z).symm) hδ hbound hmesh t
  · let w : Fin Q.size → X := fun i => v i - z (D.parent i)
    have hw : ∀ i, ‖w i‖ ≤ (2 * M : ℝ≥0) := by
      intro i
      exact (norm_sub_le _ _).trans (by
        have h1 := hM _ (hv i)
        have h2 := hM _ (hz (D.parent i))
        change ‖v i‖ + ‖z (D.parent i)‖ ≤ 2 * (M : ℝ)
        linarith)
    have hdiff : (fun t : Icc (0 : ℝ) 1 => β t - stepPrimitive (P.index.map g) t) =
        (fun t : Icc (0 : ℝ) 1 => stepPrimitive (Q.index.map w) t) := by
      funext t
      rw [← heq t]
      have hc := stepPrimitive_congr_unit (Q.index.map w)
        ((Q.index.map v) - (O.partition.index.map z)) (by
          intro s hs
          change v (Q.index s) - z (D.parent (Q.index s)) =
            v (Q.index s) - z (O.partition.index s)
          rw [D.index_eq s hs]) t
      exact (hc.trans (stepPrimitive_sub _ _ t)).symm
    rw [hdiff]
    exact stepPrimitive_realVariation_ge Q w (2 * M) hw hε.le hsep

end Publication9
