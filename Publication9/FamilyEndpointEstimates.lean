module

public import Publication9.FamilyDeformationData
public import Publication9.SubdivisionVariation
public import Publication9.FineSwitchPrediction

/-! Prefix comparisons, compact midpoint tests, and endpoint estimates for
Main-2026-12-11.tex `lem:curve-deformation`. -/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace Publication9.FamilyDeformationData
variable {X A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {K : Set X} {O : OrderedColourPartition} {F : ColourFamily K O.partition A}
    {R : ColourResponse K} {hc : Convex ℝ K} {x : K} {ω : Ultrafilter A} {r τ : ℝ}
    (B : FamilyDeformationData F R hc x ω r τ)

def tests (b : B.Label) : Set X :=
  F.historyTests x hc B.surface b.1
    (fun h => B.data ⟨h.val, h.isLt.trans b.1.isLt⟩) ((B.data b.1).indices.take b.2.val)

theorem left_mem (b : B.Label) : B.left b ∈ Icc (0 : ℝ) 1 := by
  have hl := weightedCut_lt_succ (B.subdivision.lt b.1)
    (B.subdivision.weights b.1) (B.subdivision.pos b.1) b.2
  have hb := B.subdivision.partition.interval_bounds (B.subdivision.child b.1 b.2)
    hl (B.subdivision.child_fiber b.1 b.2)
  exact ⟨hb.1, hl.le.trans hb.2⟩

theorem right_mem (b : B.Label) : B.right b ∈ Icc (0 : ℝ) 1 := by
  have hl := weightedCut_lt_succ (B.subdivision.lt b.1)
    (B.subdivision.weights b.1) (B.subdivision.pos b.1) b.2
  have hb := B.subdivision.partition.interval_bounds (B.subdivision.child b.1 b.2)
    hl (B.subdivision.child_fiber b.1 b.2)
  exact ⟨hb.1.trans hl.le, hb.2⟩

/-- The comparison property for precisely the child's own adaptive prefix. -/
theorem comparisons (b : B.Label) :
    (∀ p ∈ B.tests b, |‖(R.toFun (F.colouring (B.candidate b))).val - p‖ - r| < B.error b) ∧
    ∀ i, ∀ p ∈ B.tests b, |‖F.values (B.candidate b) i - p‖ - r| < B.error b := by
  have h := (B.legal b.1).prefix b.2
  dsimp only [ColourFamily.CandidateAllowed] at h
  have hj : b.2.val ≤ (B.data b.1).indices.length := b.2.isLt.le
  rw [List.length_take, Nat.min_eq_left hj] at h
  exact h

theorem gammaX_surface (t : Icc (0 : ℝ) 1) :
    B.gammaX t = B.surface (t, fun _ => x) := by
  apply (toWeakSpace ℝ X).injective
  apply tendsto_nhds_unique (B.gammaX_weak t)
  have h := B.surface_weak (t, fun _ => x)
  change WeakTendsto _ _ _
  simpa only [Colouring.ofIndex_const] using h

/-- The midpoint used for separating an increment is a genuine compact test. -/
theorem midpoint_mem_tests (b : B.Label) :
    (1 / 2 : ℝ) • (B.gamma (B.left b) + B.gammaX (B.right b)) ∈ B.tests b := by
  let D := F.childHistory x B.data b.1 b.2
  have hDK : D ⊆ K := F.historyHull_subset x hc _ _ _
  have hg : B.gamma (B.left b) ∈ ColourFamily.surfaceImage B.surface D hDK := by
    rw [F.weak_surface_eq B.subdivision R hc ω B.values (O.familyValues_mem F B.data)
      x B.surface B.surface_weak B.gamma B.gamma_weak ⟨B.left b, B.left_mem b⟩]
    exact ⟨(⟨B.left b, B.left_mem b⟩, fun h =>
      ⟨B.subdivision.groupedValues B.values x.val (B.left b) h,
        F.groupedValues_left_mem x B.data b.1 b.2 h⟩), rfl⟩
  have hx : B.gammaX (B.right b) ∈ ColourFamily.surfaceImage B.surface D hDK := by
    rw [B.gammaX_surface ⟨B.right b, B.right_mem b⟩]
    exact ⟨(⟨B.right b, B.right_mem b⟩, fun _ => ⟨x.val,
      F.childHistory_x_mem x B.data b.1 b.2⟩), rfl⟩
  exact Or.inr ⟨_, ⟨_, hg, _, hx, rfl⟩, rfl⟩

theorem gammaX_mem_tests (b : B.Label) (t : Icc (0 : ℝ) 1) :
    B.gammaX t ∈ B.tests b := by
  let D := F.childHistory x B.data b.1 b.2
  have hDK : D ⊆ K := F.historyHull_subset x hc _ _ _
  have hx : B.gammaX t ∈ ColourFamily.surfaceImage B.surface D hDK := by
    rw [B.gammaX_surface t]
    exact ⟨(t, fun _ => ⟨x.val, F.childHistory_x_mem x B.data b.1 b.2⟩), rfl⟩
  have hm : (1 / 2 : ℝ) • (B.gammaX t + B.gammaX t) ∈ B.tests b :=
    Or.inr ⟨_, ⟨_, hx, _, hx, rfl⟩, rfl⟩
  convert hm using 1 <;> module

/-- Nonexpansiveness saves the full mass of the current child. -/
theorem right_endpoint_bound (hr : 0 < r) (hflat : F.FlatAlong R ω r) (b : B.Label) :
    ‖(R.toFun (F.colouring (B.candidate b))).val - B.gamma (B.right b)‖ ≤
      (1 - colouringMeasure.real (B.subdivision.partition.cell
        (B.subdivision.child b.1 b.2))) * r + B.error b := by
  let D := B.subdivision
  let v := B.values
  let z := F.values (B.candidate b)
  let V (a : A) (i : Fin O.partition.size) :=
    predictionColour (D.cutWeights i (B.right b)) (fun j => v ⟨i, j⟩) (F.values a i)
  have he : 0 < B.error b :=
    O.partition.childError_pos (div_pos hr (by norm_num)) b.1 b.2.val
  have hv : ∀ c, v c ∈ K := O.familyValues_mem F B.data
  have hV : ∀ a i, V a i ∈ K := fun a i =>
    predictionColour_mem hc _ _ (fun j => hv ⟨i, j⟩) (F.mem a i)
  have hprior (i : Fin O.partition.size) (j : Fin (B.data i).indices.length)
      (hi : i.val < b.1.val ∨ (∃ e : i = b.1, j.val < b.2.val)) (k : Fin O.partition.size) :
      ‖v ⟨i, j⟩ - z k‖ ≤ r + B.error b := by
    have hm : v ⟨i, j⟩ ∈ B.tests b :=
      Or.inl (F.childHistory_prior_mem x B.data b.1 b.2 i j hi i)
    have h := (abs_lt.mp ((B.comparisons b).2 k _ hm)).2
    rw [norm_sub_rev]
    linarith
  have href : ∀ᶠ a in (ω : Filter A), ∀ i, ‖F.values a i - z i‖ ≤ r + B.error b := by
    apply Filter.eventually_all.mpr
    intro i
    exact ((tendsto_order.mp (hflat.2 i (z i) (F.mem (B.candidate b) i))).2
      (r + B.error b) (by linarith)).mono (fun a ha => ha.le)
  have hbound : ∀ᶠ a in (ω : Filter A),
      ‖(R.coarsen O.partition hc).curve
        (Colouring.ofIndex D.partition (D.values v) (fun k => hv (D.labelEquiv.symm k)))
        (F.colouring a) (B.right b) - (R.toFun (F.colouring (B.candidate b))).val‖ ≤
      (1 - colouringMeasure.real (D.partition.cell (D.child b.1 b.2))) * r + B.error b := by
    filter_upwards [href] with a ha
    have hactive : ‖V a b.1 - z b.1‖ ≤ (1 - D.weights b.1 b.2) * (r + B.error b) := by
      change ‖predictionColour (D.cutWeights b.1 (weightedCut (D.left b.1)
        (D.right b.1) (D.weights b.1) (b.2.val + 1)))
        (fun j => v ⟨b.1, j⟩) (F.values a b.1) - v ⟨b.1, b.2⟩‖ ≤ _
      rw [D.cutWeights_atCut]
      exact D.prefix_prediction_norm_sub_le b.1 b.2 _ _ _ (ha b.1)
        (fun j hj => hprior b.1 j (Or.inr ⟨rfl, hj⟩) b.1)
    have hother (i : Fin O.partition.size) (hi : i ≠ b.1) :
        ‖V a i - z i‖ ≤ r + B.error b := by
      by_cases hlt : i.val < b.1.val
      · have hb := predictionColour_norm_sub_le (D.cutWeights i (B.right b))
          (fun j => v ⟨i, j⟩) (F.values a i) (z i)
        apply hb.trans
        calc
          _ ≤ (1 - ∑ j, D.cutWeight i (B.right b) j) * (r + B.error b) +
              ∑ j, D.cutWeight i (B.right b) j * (r + B.error b) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left (ha i)
                (sub_nonneg.mpr (D.cutWeights i (B.right b)).property.2)
            · exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
                (hprior i j (Or.inl hlt) i) (D.cutWeight_nonneg i (B.right b) j))
          _ = r + B.error b := by rw [← Finset.sum_mul]; ring
      · have hlt' : b.1.val < i.val := by
          have hne : i.val ≠ b.1.val := fun h => hi (Fin.ext h)
          omega
        have ht : B.right b ≤ D.left i := by
          have hcut : B.right b ≤ O.cut (b.1.val + 1) := by
            change weightedCut (D.left b.1) (D.right b.1) (D.weights b.1) (b.2.val + 1) ≤ D.right b.1
            simpa only [weightedCut_last _ _ _ (D.sum b.1)] using
              weightedCut_monotone (D.lt b.1).le (D.weights b.1) (fun j => (D.pos b.1 j).le)
                (show b.2.val + 1 ≤ D.count b.1 from b.2.isLt)
          exact hcut.trans (O.strict.monotoneOn b.1.isLt i.isLt.le (Nat.succ_le_of_lt hlt'))
        have hz : ∀ j, D.cutWeight i (B.right b) j = 0 := D.cutWeight_before i (B.right b) ht
        simpa only [V, predictionColour, ColourPartition.WeightedSubdivision.cutWeights, hz,
          Finset.sum_const_zero, sub_zero, one_smul, zero_smul, add_zero] using ha i
    have hresp := R.cell_improvement_with_error O.partition (V a) z (hV a)
      (F.mem (B.candidate b)) b.1 (D.weights b.1 b.2) r (B.error b)
      (D.pos b.1 b.2).le he.le hactive hother
    have havg := D.average_switch_prediction hc v hv (F.values a) (F.mem a) (B.right b)
    have hmass : colouringMeasure.real (D.partition.cell (D.child b.1 b.2)) =
        D.weights b.1 b.2 * colouringMeasure.real (O.partition.cell b.1) := by
      have hm := congrArg ENNReal.toReal (D.child_measure b.1 b.2)
      simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (D.pos b.1 b.2).le] using hm
    change ‖(R.toFun (Colouring.average O.partition hc (Colouring.switch (B.right b)
      (Colouring.ofIndex D.partition (D.values v) (fun k => hv (D.labelEquiv.symm k)))
      (Colouring.ofIndex O.partition (F.values a) (F.mem a))))).val -
      (R.toFun (F.colouring (B.candidate b))).val‖ ≤ _
    rw [havg, hmass]
    simpa only [Subtype.dist_eq, dist_eq_norm, mul_comm, ColourFamily.colouring] using hresp
  rw [norm_sub_rev]
  exact norm_sub_le_of_weakTendsto (B.gamma_weak (B.right b))
    (show WeakTendsto (fun _ : A => (R.toFun (F.colouring (B.candidate b))).val)
      (ω : Filter A) (R.toFun (F.colouring (B.candidate b))).val from tendsto_const_nhds) hbound

/-- The increment estimate r|J|-4e_J, with the original error budget. -/
theorem child_increment_bound (hr : 0 < r) (hflat : F.FlatAlong R ω r) (b : B.Label) :
    r * colouringMeasure.real (B.subdivision.partition.cell (B.subdivision.child b.1 b.2)) -
      4 * B.error b ≤
    ‖(B.gamma (B.right b) - B.gammaX (B.right b)) -
      (B.gamma (B.left b) - B.gammaX (B.left b))‖ := by
  have hmid := (abs_lt.mp ((B.comparisons b).1 _ (B.midpoint_mem_tests b))).1
  have hleft := (abs_lt.mp ((B.comparisons b).1 _
    (B.gammaX_mem_tests b ⟨B.left b, B.left_mem b⟩))).2
  have hright := B.right_endpoint_bound hr hflat b
  have h := switching_increment_lower_bound
    (R.toFun (F.colouring (B.candidate b))).val
    (B.gamma (B.left b)) (B.gamma (B.right b))
    (B.gammaX (B.left b)) (B.gammaX (B.right b))
    r (colouringMeasure.real (B.subdivision.partition.cell (B.subdivision.child b.1 b.2)))
    (2 * B.error b) (by linarith) (by nlinarith [hright])
    (by linarith)
  convert h using 1 <;> first | ring | congr 1 <;> abel

/-- Finite variation on the constructed refinement, as in the manuscript. -/
theorem finite_variation_lower (hr : 0 < r) (hflat : F.FlatAlong R ω r) :
    3 * r / 4 ≤ ∑ b : B.Label,
      ‖(B.gamma (B.right b) - B.gammaX (B.right b)) -
        (B.gamma (B.left b) - B.gammaX (B.left b))‖ := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun b _ => B.child_increment_bound hr hflat b)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    B.subdivision.child_real_sum, mul_one] at h
  have hb : ∑ b : B.Label, B.error b ≤ r / 16 := B.budget
  linarith

/-- The finite variation estimate also bounds total variation from below. -/
theorem variation_lower (hr : 0 < r) (hflat : F.FlatAlong R ω r) :
    ENNReal.ofReal (3 * r / 4) ≤ eVariationOn (fun t => B.gamma t - B.gammaX t) (Icc (0 : ℝ) 1) :=
  (ENNReal.ofReal_le_ofReal (B.finite_variation_lower hr hflat)).trans
    (B.subdivision.child_norm_sum_le_variation (fun t => B.gamma t - B.gammaX t))

end Publication9.FamilyDeformationData
