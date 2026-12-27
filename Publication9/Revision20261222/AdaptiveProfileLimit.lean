module

public import Publication9.Revision20261222.AdaptiveProfile

/-! The limit in the adaptive construction of Lemma 4.2. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B K : Set X} {r : ℝ} {u : X}
    {P : Submodule ℝ X → Prop}

theorem mem_closedSubmodule_of_weakTendsto {x : ℕ → X} {Y : Submodule ℝ X}
    (hc : IsClosed (Y : Set X)) (hw : WeakTendsto x atTop u) (hx : ∀ n, x n ∈ Y) :
    u ∈ Y := by
  have hclosed := OAI.ReflexiveFixedPoints.isClosed_toWeakSpace_image_of_closed_convex
    hc Y.convex
  obtain ⟨z, hz, heq⟩ := hclosed.mem_of_tendsto hw
    (Eventually.of_forall fun n => mem_image_of_mem (toWeakSpace ℝ X) (hx n))
  exact (toWeakSpace ℝ X).injective heq ▸ hz

namespace AdaptiveProfile

variable (p : AdaptiveProfile P B K r u)

theorem mono_Y : Monotone p.Y := by
  apply monotone_nat_of_le_succ
  intro n
  rw [p.succ]
  exact le_sup_left

theorem antitone_t : Antitone p.t := by
  intro i j hij
  rw [p.dist_eq j]
  exact (Metric.infDist_le_infDist_of_subset (show (p.Y i : Set X) ⊆ p.Y j from p.mono_Y hij)
    ⟨0, (p.Y i).zero_mem⟩).trans (p.maximal i _ (p.qmem j))

include p in
theorem compact : IsCompact K := by
  rw [← p.start]
  exact (p.chain.good 0).compact

theorem u_mem : u ∈ iSup p.Y := by
  apply le_iSup p.Y 0
  rw [p.initial]
  exact Submodule.subset_span (mem_singleton u)

theorem x_mem (n : ℕ) : p.x n ∈ iSup p.Y := by
  apply le_iSup p.Y (n+1)
  rw [p.succ]
  exact Submodule.mem_sup_right (Submodule.subset_span (mem_singleton _))

/-- Along any subsequence on which q converges in norm, the limit
of tq belongs to the closure of the union of the subspaces. -/
theorem smul_mem {t : ℝ} (ht : Tendsto p.t atTop (𝓝 t))
    {b : ℕ → ℕ} (hb : StrictMono b) {q : X} (hq : Tendsto (p.q ∘ b) atTop (𝓝 q)) :
    t • q ∈ (iSup p.Y).topologicalClosure := by
  have hw : WeakTendsto (fun n => (1 + p.t (b n)) • p.x (b n) - u) atTop (t • q) := by
    have ha := Tendsto.comp p.weak hb.tendsto_atTop
    have hq' := (toWeakSpaceCLM ℝ X).continuous.continuousAt.tendsto.comp
      ((ht.comp hb.tendsto_atTop).smul hq)
    have hlim := (ha.add hq').sub (tendsto_const_nhds (x := toWeakSpace ℝ X u))
    rw [add_sub_cancel_left] at hlim
    apply hlim.congr'
    filter_upwards with n
    have hd : 1 + p.t (b n) ≠ 0 := (add_pos zero_lt_one (p.positive _)).ne'
    simp only [Function.comp_apply]
    rw [p.point, profilePoint, smul_inv_smul₀ hd, map_sub, map_add]
    rfl
  apply mem_closedSubmodule_of_weakTendsto (Submodule.isClosed_topologicalClosure _) hw
  exact fun n => (iSup p.Y).le_topologicalClosure
    ((iSup p.Y).sub_mem ((iSup p.Y).smul_mem _ (p.x_mem (b n))) p.u_mem)

theorem tendsto_zero : Tendsto p.t atTop (𝓝 0) := by
  let t := ⨅ n, p.t n
  have ht : Tendsto p.t atTop (𝓝 t) :=
    tendsto_atTop_ciInf p.antitone_t ⟨0, forall_mem_range.mpr fun n => (p.positive n).le⟩
  have hnonneg : 0 ≤ t := ge_of_tendsto ht (Eventually.of_forall fun n => (p.positive n).le)
  suffices t = 0 by rwa [this] at ht
  by_contra hn
  obtain ⟨q, _, b, hb, hq⟩ := p.compact.tendsto_subseq p.qmem
  have hm : q ∈ (iSup p.Y).topologicalClosure := by
    simpa only [inv_smul_smul₀ hn] using
      (iSup p.Y).topologicalClosure.smul_mem t⁻¹ (p.smul_mem ht hb hq)
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp
    (show q ∈ closure (↑(iSup p.Y) : Set X) from hm) t (lt_of_le_of_ne hnonneg (Ne.symm hn))
  obtain ⟨j, hj⟩ := (Submodule.mem_iSup_of_directed p.Y p.mono_Y.directed_le).mp hy
  apply hd.not_ge
  apply le_of_tendsto_of_tendsto (ht.comp hb.tendsto_atTop) (hq.dist tendsto_const_nhds)
  filter_upwards [hb.tendsto_atTop.eventually (eventually_ge_atTop j)] with n hge
  change p.t (b n) ≤ dist (p.q (b n)) y
  rw [p.dist_eq]
  exact Metric.infDist_le_dist_of_mem (show y ∈ p.Y (b n) from p.mono_Y hge hj)

theorem subset_limit : K ⊆ ((iSup p.Y).topologicalClosure : Set X) := by
  intro y hy
  change y ∈ closure (↑(iSup p.Y) : Set X)
  by_contra hn
  have hpos := (Metric.infDist_pos_iff_notMem_closure
    (show (↑(iSup p.Y) : Set X).Nonempty from ⟨0, (iSup p.Y).zero_mem⟩)).mp hn
  apply hpos.not_ge
  apply ge_of_tendsto p.tendsto_zero
  exact Eventually.of_forall fun n =>
    (Metric.infDist_le_infDist_of_subset (show (p.Y n : Set X) ⊆ ↑(iSup p.Y) from le_iSup p.Y n)
      ⟨0, (p.Y n).zero_mem⟩).trans (p.maximal n y hy)

theorem weak_x : WeakTendsto p.x atTop u := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp p.compact.isBounded
  have hq : Tendsto (fun n => p.t n • p.q n) atTop (𝓝 (0 : X)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (show Tendsto (fun n => p.t n * M) atTop (𝓝 0) by
        simpa using p.tendsto_zero.mul_const M)
    rw [norm_smul, Real.norm_of_nonneg (p.positive n).le]
    exact mul_le_mul_of_nonneg_left (hM _ (p.qmem n)) (p.positive n).le
  have hs : Tendsto (fun n => (1 + p.t n)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa using (p.tendsto_zero.const_add 1).inv₀ (by norm_num)
  have hz : WeakTendsto (fun n => p.t n • p.q n) atTop 0 :=
    ((toWeakSpaceCLM ℝ X).continuous.tendsto 0).comp hq
  have ha := p.weak
  unfold WeakTendsto at ha hz ⊢
  simp only [p.point, profilePoint, map_smul, map_add]
  simpa only [map_smul, map_zero, add_zero, one_smul] using hs.smul (ha.add hz)

theorem subset_span : K ⊆ ((Submodule.span ℝ (range p.x)).topologicalClosure : Set X) := by
  let V := (Submodule.span ℝ (range p.x)).topologicalClosure
  have hx (n : ℕ) : p.x n ∈ V :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))
  have hc : IsClosed (V : Set X) := Submodule.isClosed_topologicalClosure _
  have hu := mem_closedSubmodule_of_weakTendsto hc p.weak_x hx
  have hs : iSup p.Y ≤ V := by
    apply iSup_le
    intro n
    induction n with
    | zero => rw [p.initial]; exact (Submodule.span_singleton_le_iff_mem _ _).mpr hu
    | succ n ih =>
      rw [p.succ]
      exact sup_le ih ((Submodule.span_singleton_le_iff_mem _ _).mpr (hx n))
  exact p.subset_limit.trans (Submodule.topologicalClosure_minimal _ hs hc)

theorem fails (hP : IsSubspaceProperty P) :
    ¬ P (Submodule.span ℝ (range p.x)).topologicalClosure := by
  have hK : FlatProfileSeed P B r K := p.start ▸ p.chain.good 0
  intro h
  apply hK.fails
  apply (hP.closedSpan_iff hK.nonempty).mp
  exact hP.mono (Submodule.isClosed_topologicalClosure _) (Submodule.isClosed_topologicalClosure _)
    (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr p.subset_span)
      (Submodule.isClosed_topologicalClosure _)) h

end AdaptiveProfile

end Publication9.Revision20261222
