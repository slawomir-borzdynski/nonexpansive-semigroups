module

public import Publication9.Main
public import Publication9.WeakCurveLimits
public import Publication9.Revision20261222.BasedLoops
public import Publication9.Revision20261222.NullSimplex
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Rzeczywista przestrzeń Banacha refleksywna ma RNP. W Main-2026-12-27.tex, wiersz 792, to
cytowanie [Pisier, Corollary 2.11]. Dowód używa propozycji 5.2 dla C = Z: słaba pochodna
krzywej lipschitzowskiej istnieje prawie wszędzie, jest mierzalna i całkuje się do krzywej. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped NNReal unitInterval
namespace Publication9.Revision20261222

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Ciąg funkcjonałów normujący ośrodkową podprzestrzeń. -/
theorem exists_norming_sequence (E : Submodule ℝ Z) [SeparableSpace E] :
    ∃ f : ℕ → StrongDual ℝ Z, ∀ z ∈ E, ∀ r : ℝ, ‖z‖ ≤ r ↔ ∀ k, f k z ≤ r := by
  choose f hf1 hfz using fun k => exists_dual_vector'' ℝ ((denseSeq E k : E) : Z)
  refine ⟨f, fun z hz r => ⟨fun h k => ?_, fun h => ?_⟩⟩
  · exact (le_abs_self _).trans (((f k).le_opNorm z).trans
      ((mul_le_of_le_one_left (norm_nonneg z) (hf1 k)).trans h))
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨k, hk⟩ := (denseRange_denseSeq E).exists_dist_lt (⟨z, hz⟩ : E) (half_pos hδ)
    let y : Z := (denseSeq E k : E)
    have h1 : ‖z - y‖ < δ / 2 := by
      rw [← dist_eq_norm]
      exact hk
    have h2 : ‖y‖ = f k z - f k (z - y) := by
      rw [map_sub, sub_sub_cancel]
      exact (hfz k).symm
    have h3 : |f k (z - y)| ≤ ‖z - y‖ :=
      ((f k).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hf1 k))
    have h4 : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by simpa using norm_add_le (z - y) y
    linarith [h k, neg_abs_le (f k (z - y))]

/-- Mierzalność odwzorowania w przestrzeń ośrodkową, sprawdzana na odległościach od punktów. -/
theorem measurable_of_measurable_dist {E : Type} [PseudoMetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {g : ℝ → E}
    (hd : ∀ a, Measurable fun t => dist (g t) a) : Measurable g := by
  refine measurable_of_isOpen fun s hs => ?_
  choose ε hε hsub using Metric.isOpen_iff.mp hs
  let U : s → Set E := fun x => Metric.ball x (ε x x.property)
  have heq : s = ⋃ x : s, U x := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun x => hsub x x.property)
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hε x hx)⟩
  obtain ⟨T, hTc, hT⟩ := isOpen_iUnion_countable U fun x : s =>
    Metric.isOpen_ball (x := (x : E)) (ε := ε x x.property)
  rw [heq, ← hT, preimage_iUnion₂]
  exact MeasurableSet.biUnion hTc fun x _ => (hd x) measurableSet_Iio

/-- Krzywa lipschitzowska w przestrzeni refleksywnej jest różniczkowalna prawie wszędzie. -/
theorem ae_hasDerivAt_of_reflexive [CompleteSpace Z] (h : BanachReflexive Z) {Γ : ℝ → Z}
    {M : ℝ≥0} (hΓ : LipschitzWith M Γ) : ∃ w : ℝ → Z, ∀ᵐ t, HasDerivAt Γ (w t) t := by
  classical
  let q : ℕ → ℝ → Z := fun n t => ((n : ℝ) + 1) • (Γ (t + ((n : ℝ) + 1)⁻¹) - Γ t)
  have hq (n : ℕ) (t : ℝ) : ‖q n t‖ ≤ M := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    have h1 := hΓ.dist_le_mul (t + ((n : ℝ) + 1)⁻¹) t
    rw [dist_eq_norm, Real.dist_eq, add_sub_cancel_left, abs_of_pos (inv_pos.mpr hn)] at h1
    rw [norm_smul, Real.norm_of_nonneg hn.le]
    calc _ ≤ ((n : ℝ) + 1) * (M * ((n : ℝ) + 1)⁻¹) := mul_le_mul_of_nonneg_left h1 hn.le
      _ = M := by field_simp
  have hK : WeaklyCompact (Metric.closedBall (0 : Z) M) :=
    weaklyCompact_of_reflexive h _ Metric.isClosed_closedBall Metric.isBounded_closedBall
      (convex_closedBall _ _)
  obtain ⟨w, hwK, hw⟩ := exists_pointwise_weak_ultrafilter_limit hK q
    (fun n t => by simpa using hq n t) (hyperfilter ℕ)
  have hdual (f : StrongDual ℝ Z) (t : ℝ) :
      Tendsto (fun n => f (q n t)) (hyperfilter ℕ : Filter ℕ) (𝓝 (f (w t))) :=
    weakTendsto_dual (hw t) f
  have hLf (f : StrongDual ℝ Z) : LipschitzWith (‖f‖₊ * M) fun s => f (Γ s) :=
    f.lipschitzWith.comp hΓ
  have hderiv (f : StrongDual ℝ Z) : ∀ᵐ t, f (w t) = deriv (fun s => f (Γ s)) t := by
    filter_upwards [(hLf f).ae_differentiableAt_real] with t ht
    have h3 : Tendsto (fun n : ℕ => t + ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h4 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t
        simpa only [one_div, add_zero] using h4
      · have h5 : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        exact (lt_add_of_pos_right t h5).ne'
    have h1 := (ht.hasDerivAt.tendsto_slope.comp h3).mono_left Nat.hyperfilter_le_atTop
    refine tendsto_nhds_unique (hdual f t) (h1.congr fun n => ?_)
    change slope (fun s => f (Γ s)) t (t + ((n : ℝ) + 1)⁻¹) =
      f (((n : ℝ) + 1) • (Γ (t + ((n : ℝ) + 1)⁻¹) - Γ t))
    rw [slope_def_module, add_sub_cancel_left, inv_inv, map_smul, map_sub]
  -- ośrodkowa domknięta podprzestrzeń zawierająca krzywą i jej słabą pochodną
  let E : Submodule ℝ Z := (Submodule.span ℝ (range Γ)).topologicalClosure
  have hEs : IsSeparable (E : Set Z) := by
    have h1 : IsSeparable (Submodule.span ℝ (range Γ) : Set Z) :=
      (isSeparable_range hΓ.continuous).span
    exact h1.closure
  have : SeparableSpace E := hEs.separableSpace
  have hqE (n : ℕ) (t : ℝ) : q n t ∈ E := by
    have h1 (s : ℝ) : Γ s ∈ E := subset_closure (Submodule.subset_span (mem_range_self s))
    exact E.smul_mem _ (E.sub_mem (h1 _) (h1 _))
  have hwE (t : ℝ) : w t ∈ E := by
    by_contra hn
    obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point E.convex
      (Submodule.isClosed_topologicalClosure _) hn
    exact hu.not_ge (le_of_tendsto (hdual f t) (Eventually.of_forall fun n => (hf _ (hqE n t)).le))
  obtain ⟨f, hf⟩ := exists_norming_sequence E
  have hae : ∀ᵐ t, ∀ k, f k (w t) = deriv (fun s => f k (Γ s)) t :=
    ae_all_iff.mpr fun k => hderiv (f k)
  obtain ⟨B, hB, hBm, hB0⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
  have hgood (t : ℝ) (ht : t ∉ B) (k : ℕ) : f k (w t) = deriv (fun s => f k (Γ s)) t := by
    by_contra hn
    exact ht (hB fun h1 => hn (h1 k))
  borelize ↥E
  let g : ℝ → E := fun t => if t ∈ B then 0 else ⟨w t, hwE t⟩
  have hg : Measurable g := by
    refine measurable_of_measurable_dist fun a => measurable_of_Iic fun r => ?_
    have he : (fun t => dist (g t) a) ⁻¹' Iic r = (B ∩ {_t | dist (0 : E) a ≤ r}) ∪
        (Bᶜ ∩ ⋂ k, {t | deriv (fun s => f k (Γ s)) t - f k a ≤ r}) := by
      ext t
      by_cases ht : t ∈ B
      · have h1 : g t = 0 := ite_eq_left ht
        simp only [mem_preimage, mem_Iic, h1, mem_union, mem_inter_iff, ht, true_and,
          mem_ofPred_eq, mem_compl_iff, not_true_eq_false, false_and, or_false]
      · have h1 : g t = ⟨w t, hwE t⟩ := ite_eq_right ht
        have h2 : dist (⟨w t, hwE t⟩ : E) a = ‖w t - a‖ := by
          rw [Subtype.dist_eq, dist_eq_norm]
        simp only [mem_preimage, mem_Iic, h1, mem_union, mem_inter_iff, ht, false_and,
          mem_compl_iff, not_false_eq_true, true_and, false_or, mem_iInter, mem_ofPred_eq, h2,
          hf _ (E.sub_mem (hwE t) a.2), map_sub, hgood t ht]
    rw [he]
    refine (hBm.inter (MeasurableSet.const _)).union (hBm.compl.inter
      (MeasurableSet.iInter fun k => ?_))
    exact measurableSet_le ((measurable_deriv _).sub_const _) measurable_const
  have hwm : AEStronglyMeasurable w volume := by
    refine ⟨fun t => (g t : Z), continuous_subtype_val.comp_stronglyMeasurable
      hg.stronglyMeasurable, ?_⟩
    have h1 : ∀ᵐ t, t ∉ B := measure_eq_zero_iff_ae_notMem.mp hB0
    filter_upwards [h1] with t ht
    exact (congrArg Subtype.val (ite_eq_right ht : g t = ⟨w t, hwE t⟩)).symm
  have hint : LocallyIntegrable w volume := by
    refine (locallyIntegrable_const (M : ℝ)).mono hwm (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg M.coe_nonneg]
    simpa using hwK t
  have hii (a b : ℝ) : IntervalIntegrable w volume a b :=
    intervalIntegrable_iff.mpr
      ((hint.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hFTC (y : ℝ) : Γ y = Γ 0 + ∫ s in (0 : ℝ)..y, w s := by
    rw [← sub_eq_iff_eq_add', SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
    intro φ
    rw [map_sub, ← ContinuousLinearMap.intervalIntegral_comp_comm φ (hii 0 y),
      ← (LipschitzOnWith.absolutelyContinuousOnInterval
        (hLf φ).lipschitzOnWith).integral_deriv_eq_sub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hderiv φ] with t ht _
    exact ht.symm
  refine ⟨w, ?_⟩
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hint] with t ht
  have h1 : Γ = fun y => Γ 0 + ∫ s in (0 : ℝ)..y, w s := funext hFTC
  rw [h1]
  exact (ht 0).const_add _

theorem differenceSpan_univ : differenceSpan (univ : Set Z) = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  have h := sub_mem_differenceSpan (B := (univ : Set Z)) (mem_univ z) (mem_univ 0)
  rwa [sub_zero] at h

/-- Refleksywna przestrzeń Banacha ma RNP. -/
theorem hasRNP_of_reflexive [CompleteSpace Z] (h : BanachReflexive Z) : HasRNP Z := by
  have h1 : HasRNP (differenceSpan (univ : Set Z)) := by
    refine ((curves_in_convex_set_tfae univ_nonempty isClosed_univ convex_univ).out 1 2).mpr ?_
    intro M γ hM _
    obtain ⟨w, hw⟩ := ae_hasDerivAt_of_reflexive h (lipschitzWith_extendUnitCurve hM)
    exact ae_restrict_of_ae (hw.mono fun t ht => ht.differentiableAt.differentiableWithinAt)
  have : CompleteSpace (differenceSpan (univ : Set Z)) :=
    (isClosed_differenceSpan _).completeSpace_coe
  refine hasRNP_of_bounded_below h1 ((ContinuousLinearMap.id ℝ Z).codRestrict _ fun z => by
    rw [differenceSpan_univ]
    exact Submodule.mem_top) (c := 1) one_pos fun y => ?_
  rw [one_mul]
  exact le_rfl

end Publication9.Revision20261222
