module

public import Publication9.Revision20261222.NormalStructure
import Mathlib.Analysis.Convex.TotallyBounded

/-! The initial set for the flat profile construction in Lemma 4.2. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {B H : Set X} {ω : Ultrafilter B} {r : ℝ}
  {P : Submodule ℝ X → Prop}

omit [NormedSpace ℝ X] in
theorem FlatDistanceProfile.half_diam_le (h : FlatDistanceProfile B ω r)
    (hn : B.Nonempty) : Metric.diam B / 2 ≤ r := by
  have hd : Metric.diam B ≤ r + r := by
    refine Metric.diam_le_of_forall_dist_le_of_nonempty hn ?_
    intro x hx y hy
    exact ge_of_tendsto ((h.2 x hx).add (h.2 y hy))
      (Eventually.of_forall fun b => dist_triangle_right x y (b : X))
  linarith

theorem IsSubspaceProperty.diam_pos (hP : IsSubspaceProperty P) (hb : Bornology.IsBounded B)
    (h : ¬ P (differenceSpan B)) : 0 < Metric.diam B := by
  apply Metric.diam_pos _ hb
  by_contra hn
  have hs : B.Subsingleton := fun x hx y hy =>
    Classical.byContradiction fun hne => hn ⟨x, hx, y, hy, hne⟩
  have hz : differenceSpan B ≤ (⊥ : Submodule ℝ X) := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, y, hy, rfl⟩
      change x - y ∈ (⊥ : Submodule ℝ X)
      rw [hs hx hy, sub_self]
      exact Submodule.zero_mem _
    · change IsClosed ({0} : Set X)
      exact isClosed_singleton
  exact h (hP.mono (isClosed_differenceSpan B)
    (Submodule.isClosed_of_finiteDimensional _) hz (hP.finiteDimensional ⊥))

theorem diam_pos_of_not_hasStar (hb : Bornology.IsBounded B)
    (h : ¬ HasStar (differenceSpan B)) : 0 < Metric.diam B :=
  isSubspaceProperty_star.diam_pos hb h

/-- Properties of H₀ shared by both constructions in Lemma 4.2. -/
structure FlatProfileSeed (P : Submodule ℝ X → Prop) (B : Set X) (r : ℝ) (H : Set X) : Prop where
  subset : H ⊆ B
  nonempty : H.Nonempty
  compact : IsCompact H
  convex : Convex ℝ H
  small : Metric.diam H < r
  fails : ¬ P (differenceSpan H)

theorem FlatDistanceProfile.exists_seed [CompleteSpace X] (h : FlatDistanceProfile B ω r)
    (hP : IsSubspaceProperty P)
    (hn : B.Nonempty) (hb : Bornology.IsBounded B) (hcl : IsClosed B) (hc : Convex ℝ B)
    (hf : ¬ P (differenceSpan B)) :
    0 < r ∧ ∃ H, FlatProfileSeed P B r H := by
  have hr := (half_pos (hP.diam_pos hb hf)).trans_le (h.half_diam_le hn)
  obtain ⟨y, hy, ht, hd, hfail⟩ := hP.localize hn hc hf hr
  have hk : IsCompact (range y) := by
    simpa only [insert_eq_of_mem (mem_range_self 0)] using ht.isCompact_insert_range
  have hs : range y ⊆ closure (convexHull ℝ (range y)) :=
    (subset_convexHull ℝ _).trans subset_closure
  refine ⟨hr, closure (convexHull ℝ (range y)), closure_minimal (convexHull_min hy hc) hcl,
    (range_nonempty y).mono hs, hk.totallyBounded.convexHull.closure.isCompact_of_isClosed
      isClosed_closure, (convex_convexHull ℝ _).closure, ?_, ?_⟩
  · rwa [Metric.diam_closure, convexHull_diam]
  · exact fun h => hfail (hP.differenceSpan_mono hs h)

end Publication9.Revision20261222
