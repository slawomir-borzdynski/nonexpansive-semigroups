module

public import Publication9.Revision20261222.RNPPermanence
public import Publication9.Revision20261222.SubspaceSum
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! Stability of the RNP under sums with respect
to a uniformly convex absolute norm. -/

@[expose] public section
noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal
namespace Publication9.Revision20261222

/-! ### Convergence of consistent truncations -/

/-- Consistent truncations with bounded norms form a Cauchy sequence. -/
theorem ProjectionNorms.cauchySeq {κ X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [UniformConvexSpace G]
    {P : κ → X →L[ℝ] X} {v : X → G} {Q : κ → G →L[ℝ] G} (h : ProjectionNorms P v Q)
    {k : ℕ → κ} {y : ℕ → X} (hy : ∀ n m, n ≤ m → P (k n) (y m) = y n)
    (hb : BddAbove (range fun n => ‖y n‖)) : CauchySeq y := by
  have hu (n : ℕ) : ‖y n‖ ≤ ⨆ n, ‖y n‖ := le_ciSup hb n
  refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, ht⟩ := h.small_tails _ ((norm_nonneg _).trans (hu 0)) ε hε
  obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ n, ‖y n‖) hδ)
  refine ⟨n, fun m hm => ?_⟩
  have hl := ht (k n) (y m) (hu m) (by rwa [hy n m hm])
  rwa [hy n m hm, ← dist_eq_norm] at hl

/-! ### Integral of the norm of the density -/

/-- For the image of a measure under a contraction, the integral of the norm of the density is bounded by the variation of the original measure. -/
theorem lintegral_eNorm_le_variation {Ω X Y : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {μ : Measure Ω} {ν : VectorMeasure Ω X} {f : Ω → Y}
    (hf : Integrable f μ) (L : X →L[ℝ] Y) (hL : ∀ x, ‖L x‖ ≤ ‖x‖)
    (hv : ∀ A, MeasurableSet A → L (ν A) = ∫ ω in A, f ω ∂μ) :
    ∫⁻ ω, ‖f ω‖ₑ ∂μ ≤ ν.variation univ := by
  have hle : (μ.withDensityᵥ f).variation ≤ ν.variation := by
    apply VectorMeasure.variation_le_of_forall_eNorm_le
    intro A hA
    rw [withDensityᵥ_apply hf hA, ← hv A hA]
    exact (eNorm_le_iff_norm_le.mpr (hL _)).trans (VectorMeasure.eNorm_measure_le_variation ν A)
  have h := hle univ
  rwa [Measure.variation_withDensityᵥ hf, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h

variable {ι X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {E : ι → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {p : SumCoordinates X E} {g : SumCoordinates G (fun _ : ι => ℝ)} {v : X → G}

namespace SumCoordinates

variable (p)

theorem coord_sum_mem {t : Finset ι} {i : ι} (hi : i ∈ t) (x : ∀ i, E i) :
    p.coord i (∑ j ∈ t, p.put j (x j)) = x i := by
  rw [map_sum, Finset.sum_eq_single_of_mem i hi
    (fun j _ hj => p.other i j hj.symm _), p.same]

theorem coord_sum_notMem {t : Finset ι} {i : ι} (hi : i ∉ t) (x : ∀ i, E i) :
    p.coord i (∑ j ∈ t, p.put j (x j)) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero fun j hj => p.other i j (fun h => hi (h.symm ▸ hj)) _

theorem cut_sum {s t : Finset ι} (h : s ⊆ t) (x : ∀ i, E i) :
    p.cut s (∑ j ∈ t, p.put j (x j)) = ∑ j ∈ s, p.put j (x j) :=
  Finset.sum_congr rfl fun i hi => by rw [p.coord_sum_mem (h hi)]

/-- Every vector in the sum has countable support. -/
theorem countable_support (x : X) : {i | p.coord i x ≠ 0}.Countable := by
  apply (p.expansion x).summable.countable_support.mono
  intro i hi
  refine Function.mem_support.mpr fun h0 => hi (norm_eq_zero.mp ?_)
  rw [← p.norm_put, h0, norm_zero]

theorem isClosed_subspaceSum {V : ∀ i, Submodule ℝ (E i)}
    (hV : ∀ i, IsClosed (V i : Set (E i))) : IsClosed (p.subspaceSum V : Set X) := by
  have he : (p.subspaceSum V : Set X) = ⋂ i, p.coord i ⁻¹' (V i : Set (E i)) := by
    ext x
    exact (mem_iInter (s := fun i => p.coord i ⁻¹' (V i : Set (E i)))).symm
  rw [he]
  exact isClosed_iInter fun i => (hV i).preimage (p.coord i).continuous

end SumCoordinates

namespace AbsoluteSum

variable [UniformConvexSpace G] [CompleteSpace X]

/-- The countable case. The finite sets s n exhaust the nonzero coordinates. -/
theorem hasRNP_of_exhaustion (h : AbsoluteSum p g v) (hr : ∀ i, HasRNP (E i))
    [∀ i, CompleteSpace (E i)] {s : ℕ → Finset ι} (hs : Monotone s)
    (hex : ∀ i, (∃ n, i ∈ s n) ∨ ∀ x : X, p.coord i x = 0) : HasRNP X := by
  intro Ω m μ hμ ν hvar hnull
  have hd (i : ι) := hr i Ω m μ hμ (ν.mapRange (p.coord i : X →+ E i) (p.coord i).continuous)
    (variation_mapRangeL_lt_top hvar (p.coord i)) (fun A hA hz => by
      rw [VectorMeasure.mapRange_apply, hnull A hA hz, map_zero])
  choose f hf hfv using hd
  let F (n : ℕ) (ω : Ω) : X := ∑ i ∈ s n, p.put i (f i ω)
  have hF (n : ℕ) : Integrable (F n) μ :=
    integrable_finsetSum _ fun i _ => (p.put i).integrable_comp (hf i)
  have hFv (n : ℕ) (A : Set Ω) (hA : MeasurableSet A) :
      p.cut (s n) (ν A) = ∫ ω in A, F n ω ∂μ := by
    unfold F
    rw [integral_finsetSum _ fun i _ => ((p.put i).integrable_comp (hf i)).integrableOn]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(p.put i).integral_comp_comm (hf i).integrableOn, ← hfv i A hA]
    rfl
  have hcut (ω : Ω) (n m : ℕ) (hnm : n ≤ m) : p.cut (s n) (F m ω) = F n ω :=
    p.cut_sum (hs hnm) fun i => f i ω
  have hmono (ω : Ω) : Monotone fun n => ‖F n ω‖ₑ := fun n m hnm => by
    change ‖F n ω‖ₑ ≤ ‖F m ω‖ₑ
    rw [← hcut ω n m hnm]
    exact eNorm_le_iff_norm_le.mpr (h.projectionNorms.norm_le _ _)
  -- The variation of ν bounds the integrals of the norms of all truncations.
  have hsup : ∫⁻ ω, ⨆ n, ‖F n ω‖ₑ ∂μ < ∞ := by
    rw [lintegral_iSup' (fun n => (hF n).aestronglyMeasurable.eNorm)
      (Eventually.of_forall hmono)]
    exact (iSup_le fun n => lintegral_eNorm_le_variation (hF n) (p.cut (s n))
      (h.projectionNorms.norm_le (s n)) (hFv n)).trans_lt hvar
  have hlim : ∀ᵐ ω ∂μ, ∃ x, Tendsto (fun n => F n ω) atTop (𝓝 x) := by
    filter_upwards [ae_lt_top' (AEMeasurable.iSup fun n =>
      (hF n).aestronglyMeasurable.eNorm) hsup.ne] with ω hω
    refine cauchySeq_tendsto_of_complete (h.projectionNorms.cauchySeq (hcut ω) ?_)
    refine ⟨(⨆ n, ‖F n ω‖ₑ).toReal, ?_⟩
    rintro _ ⟨n, rfl⟩
    change ‖F n ω‖ ≤ _
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono hω.ne (le_iSup (fun n => ‖F n ω‖ₑ) n)
  obtain ⟨H, hHm, hH⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun n => (hF n).aestronglyMeasurable) hlim
  have hHi : Integrable H μ := by
    refine ⟨hHm.aestronglyMeasurable, (lintegral_mono_ae ?_).trans_lt hsup⟩
    filter_upwards [hH] with ω hω
    exact le_of_tendsto' hω.eNorm fun n => le_iSup (fun n => ‖F n ω‖ₑ) n
  refine ⟨H, hHi, fun A hA => p.eq_of_coord fun i => ?_⟩
  rcases hex i with ⟨n, hn⟩ | h0
  · rw [← (p.coord i).integral_comp_comm hHi.integrableOn]
    refine (hfv i A hA).trans (integral_congr_ae (ae_restrict_of_ae ?_))
    filter_upwards [hH] with ω hω
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
      (((p.coord i).continuous.tendsto _).comp hω)
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (p.coord_sum_mem (hs hm hn) fun i => f i ω).symm
  · rw [h0, h0]

theorem hasRNP_of_countable (h : AbsoluteSum p g v) (hr : ∀ i, HasRNP (E i))
    [∀ i, CompleteSpace (E i)] {J : Set ι} (hJ : J.Countable)
    (h0 : ∀ i ∉ J, ∀ x : X, p.coord i x = 0) : HasRNP X := by
  classical
  rcases J.eq_empty_or_nonempty with rfl | hn
  · exact h.hasRNP_of_exhaustion hr (s := fun _ => ∅) monotone_const
      fun i => Or.inr (h0 i (notMem_empty i))
  obtain ⟨e, rfl⟩ := hJ.exists_eq_range hn
  refine h.hasRNP_of_exhaustion hr (s := fun n => (Finset.range n).image e)
    (fun n m hnm => Finset.image_subset_image (Finset.range_mono hnm)) fun i => ?_
  by_cases hi : i ∈ range e
  · obtain ⟨n, rfl⟩ := hi
    exact Or.inl ⟨n + 1, Finset.mem_image_of_mem e (Finset.self_mem_range_succ n)⟩
  · exact Or.inr (h0 i hi)

/-- A sum of spaces with the RNP under a uniformly convex absolute norm has the RNP. -/
theorem hasRNP (h : AbsoluteSum p g v) (hr : ∀ i, HasRNP (E i))
    [∀ i, CompleteSpace (E i)] : HasRNP X := by
  by_contra hX
  obtain ⟨S, hS, hfail⟩ := exists_countable_not_hasRNP hX
  -- The subspace of the sum containing S uses only countably many coordinates.
  let V (i : ι) := (Submodule.span ℝ (p.coord i '' S)).topologicalClosure
  have hVc (i : ι) : IsClosed (V i : Set (E i)) := Submodule.isClosed_topologicalClosure _
  have (i : ι) : CompleteSpace (V i) := (hVc i).completeSpace_coe
  have hc : IsClosed (p.subspaceSum V : Set X) := p.isClosed_subspaceSum hVc
  have : CompleteSpace (p.subspaceSum V) := hc.completeSpace_coe
  refine hfail (p.subspaceSum V) hc (fun x hx i => subset_closure
    (Submodule.subset_span (mem_image_of_mem _ hx))) ?_
  refine (h.restrictSum V).hasRNP_of_countable (fun i => hasRNP_submodule (hr i) (V i))
    (hS.biUnion fun x _ => p.countable_support x) fun i hi x => ?_
  have hz : V i ≤ ⊥ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) isClosed_singleton
    rintro _ ⟨y, hy, rfl⟩
    by_contra hne
    exact hi (mem_iUnion₂.mpr ⟨y, hy, hne⟩)
  exact Subsingleton.elim (h := Submodule.subsingleton_iff_eq_bot.mpr (le_bot_iff.mp hz)) _ _

end AbsoluteSum

end Publication9.Revision20261222
