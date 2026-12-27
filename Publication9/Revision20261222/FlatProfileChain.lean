module

public import Publication9.Revision20261222.FlatProfileStep
public import Publication9.Revision20261222.DiametralSequences

/-! Lemat 4.2, wiersze 390–393 w Main-2026-12-22.tex.
Wnioski o diametralności stosują się również do wyboru adaptacyjnego. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A B K : Set X} {ω : Ultrafilter B} {r : ℝ} {H : ℕ → Set X} {x : ℕ → X} {t : ℕ → ℝ}
    {P : Submodule ℝ X → Prop}

/-- Punkt x n dołączamy do H n, zaczynając od n = 0. -/
structure FlatProfileChain (P : Submodule ℝ X → Prop) (B : Set X) (r : ℝ) (H : ℕ → Set X) (x : ℕ → X)
    (t : ℕ → ℝ) : Prop where
  good : ∀ n, FlatProfileSeed P B r (H n)
  mono : Monotone H
  mem : ∀ n, x n ∈ H (n+1)
  lower : ∀ n, ∀ y ∈ H n, (1-t n)*r < dist (x n) y

namespace FlatProfileChain
variable (h : FlatProfileChain P B r H x t)
include h

theorem diam_le : Metric.diam (closure (⋃ n, H n)) ≤ r := by
  rw [Metric.diam_closure]
  apply Metric.diam_le_of_forall_dist_le_of_nonempty
    ((h.good 0).nonempty.mono (subset_iUnion H 0))
  intro y hy z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy
  obtain ⟨j, hj⟩ := mem_iUnion.mp hz
  exact (Metric.dist_le_diam_of_mem (h.good (max i j)).compact.isBounded
    (h.mono (le_max_left _ _) hi) (h.mono (le_max_right _ _) hj)).trans
      (h.good _).small.le

theorem limits (hb : Bornology.IsBounded B) (ht : Tendsto t atTop (𝓝 0)) :
    Metric.diam (range x) = r ∧ Metric.diam (closure (⋃ n, H n)) = r := by
  have hs : range x ⊆ closure (⋃ n, H n) := by
    rintro _ ⟨n, rfl⟩
    exact subset_closure (mem_iUnion.mpr ⟨n+1, h.mem n⟩)
  have hk := (hb.subset (iUnion_subset fun n => (h.good n).subset)).closure
  have h₁ := Metric.diam_mono hs hk
  have h₂ : r ≤ Metric.diam (range x) := by
    have hl : Tendsto (fun n => (1-t n)*r) atTop (𝓝 r) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const r
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (h.lower n _ (h.mono hn (h.mem 0))).le.trans
      (Metric.dist_le_diam_of_mem (hk.subset hs) (mem_range_self n) (mem_range_self 0))
  exact ⟨le_antisymm (h₁.trans h.diam_le) h₂, le_antisymm h.diam_le (h₂.trans h₁)⟩

theorem diametral (hb : Bornology.IsBounded B) (ht : Tendsto t atTop (𝓝 0))
    {y : X} (hy : y ∈ closure (⋃ n, H n)) : IsDiametral (closure (⋃ n, H n)) y := by
  have hk := (hb.subset (iUnion_subset fun n => (h.good n).subset)).closure
  refine ⟨hy, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact Metric.dist_le_diam_of_mem hk hy hz
  · intro c hbound
    rw [(h.limits hb ht).2]
    by_contra! hlt
    obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp hy (r-c) (sub_pos.mpr hlt)
    obtain ⟨m, hm⟩ := mem_iUnion.mp hz
    have hl : Tendsto (fun n => (1-t n)*r) atTop (𝓝 r) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const r
    have he : r ≤ c + dist y z := by
      apply le_of_tendsto hl
      filter_upwards [eventually_ge_atTop m] with n hn
      have hd' : dist y (x n) ≤ c :=
        hbound ⟨x n, subset_closure (mem_iUnion.mpr ⟨n+1, h.mem n⟩), rfl⟩
      rw [dist_comm] at hd'
      exact ((h.lower n z (h.mono hn hm)).le.trans (dist_triangle _ y _)).trans
        (add_le_add hd' le_rfl)
    linarith

theorem sequence (hb : Bornology.IsBounded B) (ht : Tendsto t atTop (𝓝 0)) :
    DiametralSequence x := by
  have hs : range x ⊆ B := range_subset_iff.mpr fun i => (h.good _).subset (h.mem i)
  have he := (h.limits hb ht).1
  refine ⟨hb.subset hs, ?_, ?_⟩
  · have hr := Metric.diam_nonneg.trans_lt (h.good 0).small
    have hl : Tendsto (fun n => (1-t n)*r) atTop (𝓝 r) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const r
    obtain ⟨n, hn, hp⟩ := ((eventually_ge_atTop 1).and (hl.eventually (lt_mem_nhds hr))).exists
    exact ⟨n, 0, dist_pos.mp (hp.trans (h.lower n _ (h.mono hn (h.mem 0))))⟩
  · rw [he]
    have hl : Tendsto (fun n => (1-t n)*r) atTop (𝓝 r) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const r
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hsub : prefixHull x n ⊆ H n := by
        refine convexHull_min ?_ (h.good n).convex
        rintro _ ⟨i, hi, rfl⟩
        exact h.mono (Nat.succ_le_of_lt hi) (h.mem i)
      have hn' : x 0 ∈ prefixHull x n := subset_convexHull ℝ _ ⟨0, hn, rfl⟩
      exact (Metric.le_infDist ⟨_, hn'⟩).mpr fun y hy => (h.lower n y (hsub hy)).le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : x 0 ∈ prefixHull x n := subset_convexHull ℝ _ ⟨0, hn, rfl⟩
      exact (Metric.infDist_le_dist_of_mem hn').trans ((Metric.dist_le_diam_of_mem
        (hb.subset hs) (mem_range_self n) (mem_range_self 0)).trans_eq he)

end FlatProfileChain

theorem FlatProfileSeed.chain (hP : IsSubspaceProperty P)
    (hK : FlatProfileSeed P B r K) (hp : FlatDistanceProfile B ω r)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (ht : ∀ n, 0 < t n) :
    ∃ H x, FlatProfileChain P B r H x t := by
  obtain ⟨q, hq⟩ := hK.nonempty
  let S := {U : Set X // FlatProfileSeed P B r U ∧ K ⊆ U}
  have step (n : ℕ) (p : S) : ∃ (z : X) (v : S), p.val ⊆ v.val ∧ z ∈ v.val ∧
      ∀ y ∈ p.val, (1-t n)*r < dist z y := by
    obtain ⟨a, ha, hk⟩ := (p.property.1.step hP hp hb hc (p.property.2 hq) (ht n)).exists
    let z := profilePoint q (t n) a
    have hu : p.val ⊆ convexHull ℝ (insert z p.val) :=
      (subset_insert _ _).trans (subset_convexHull ℝ _)
    exact ⟨z, ⟨_, hk, p.property.2.trans hu⟩, hu, subset_convexHull ℝ _ (mem_insert _ _), ha⟩
  choose z v hs hm hl using step
  let p : ℕ → S := Nat.rec ⟨K, hK, Subset.rfl⟩ v
  exact ⟨fun n => (p n).val, fun n => z n (p n), fun n => (p n).property.1,
    monotone_nat_of_le_succ (fun n => hs n (p n)), fun n => hm n (p n), fun n => hl n (p n)⟩

theorem HasNormalStructureRel.flatProfileCriterion [CompleteSpace X]
    (hP : IsSubspaceProperty P) (h : HasNormalStructureRel P A) (hb : Bornology.IsBounded A) :
    FlatProfileCriterionRel P A := by
  intro B hB hn hcl hc ω r hp
  by_contra hf
  have hB' := hb.subset hB
  obtain ⟨_, K, hK⟩ := hp.exists_seed hP hn hB' hcl hc hf
  let t (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨H, x, hh⟩ := hK.chain hP hp hB' hc (t := t) (fun n => by unfold t; positivity)
  have hs : H 0 ⊆ closure (⋃ n, H n) := (subset_iUnion H 0).trans subset_closure
  have hu : closure (⋃ n, H n) ⊆ B :=
    closure_minimal (iUnion_subset fun n => (hh.good n).subset) hcl
  have hc' := (hh.mono.directed_le.convex_iUnion fun n => (hh.good n).convex).closure
  have hstar := h _ (hu.trans hB) ((hh.good 0).nonempty.mono hs) isClosed_closure hc'
    (fun _ hy => hh.diametral hB' ht hy)
  exact (hh.good 0).fails (hP.differenceSpan_mono hs hstar)

theorem HasNormalStructureStar.flatProfileCriterion [CompleteSpace X]
    (h : HasNormalStructureStar A) (hb : Bornology.IsBounded A) : FlatProfileCriterion A :=
  HasNormalStructureRel.flatProfileCriterion isSubspaceProperty_star h hb

theorem normalStructureRel_iff_flatProfile [CompleteSpace X] (hP : IsSubspaceProperty P)
    (hb : Bornology.IsBounded A) :
    HasNormalStructureRel P A ↔ FlatProfileCriterionRel P A :=
  ⟨fun h => h.flatProfileCriterion hP hb, fun h => h.normalStructure hb⟩

/-- Pierwsza równoważność lematu 4.2. -/
theorem normalStructureStar_iff_flatProfile [CompleteSpace X] (hb : Bornology.IsBounded A) :
    HasNormalStructureStar A ↔ FlatProfileCriterion A := by
  exact ⟨fun h => h.flatProfileCriterion hb, fun h => h.normalStructureStar hb⟩

end Publication9.Revision20261222
