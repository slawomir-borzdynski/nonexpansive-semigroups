module

public import Publication9.Revision20261222.NormalStructure

/-! Lemat 4.2, wiersze 358–361 i 372–374 w Main-2026-12-22.tex.
Definicja ciągu diametralnego jak w artykule za Landesem (NS3). -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : Set X} {x : ℕ → X}
    {P : Submodule ℝ X → Prop}

/-- Otoczka punktów o indeksach mniejszych od n. -/
def prefixHull (x : ℕ → X) (n : ℕ) : Set X := convexHull ℝ (x '' Set.Iio n)

/-- Indeks początkowy 0 nie wpływa na granicę. -/
structure DiametralSequence (x : ℕ → X) : Prop where
  bounded : Bornology.IsBounded (range x)
  nonconstant : ∃ i j, x i ≠ x j
  limit : Tendsto (fun n => Metric.infDist (x n) (prefixHull x n)) atTop
    (𝓝 (Metric.diam (range x)))

def DiametralSequenceCriterionRel (P : Submodule ℝ X → Prop) (A : Set X) : Prop :=
  ∀ x : ℕ → X, range x ⊆ A → DiametralSequence x →
    P (Submodule.span ℝ (range x)).topologicalClosure

def WeakDiametralSequenceCriterionRel (P : Submodule ℝ X → Prop) (A : Set X) : Prop :=
  ∀ x : ℕ → X, range x ⊆ A → DiametralSequence x → ∀ u, WeakTendsto x atTop u →
    P (Submodule.span ℝ (range x)).topologicalClosure

def DiametralSequenceCriterion (A : Set X) : Prop :=
  DiametralSequenceCriterionRel starProperty A

def WeakDiametralSequenceCriterion (A : Set X) : Prop :=
  WeakDiametralSequenceCriterionRel starProperty A

/-- Każda kombinacja wypukła należy do otoczki pewnego prefiksu. -/
theorem eventually_mem_prefixHull {z : X} (hz : z ∈ convexHull ℝ (range x)) :
    ∀ᶠ n in atTop, z ∈ prefixHull x n := by
  have hm : Monotone (prefixHull x) := fun _ _ h =>
    convexHull_mono (image_mono (Iio_subset_Iio h))
  have hs : convexHull ℝ (range x) ⊆ ⋃ n, prefixHull x n := by
    refine convexHull_min ?_ (hm.directed_le.convex_iUnion fun _ => convex_convexHull ℝ _)
    rintro _ ⟨i, rfl⟩
    exact mem_iUnion.mpr ⟨i+1, subset_convexHull ℝ _ ⟨i, i.lt_succ_self, rfl⟩⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hs hz)
  exact (eventually_ge_atTop n).mono fun _ h => hm h hn

theorem DiametralSequence.tendsto_dist (h : DiametralSequence x)
    {y : X} (hy : y ∈ closure (convexHull ℝ (range x))) :
    Tendsto (fun n => dist (x n) y) atTop (𝓝 (Metric.diam (closure (convexHull ℝ (range x))))) := by
  let K := closure (convexHull ℝ (range x))
  have hk : Bornology.IsBounded K := (isBounded_convexHull.mpr h.bounded).closure
  have hd : Metric.diam K = Metric.diam (range x) := by
    unfold K
    rw [Metric.diam_closure, convexHull_diam]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨z, hz, hzy⟩ := Metric.mem_closure_iff.mp hy (ε / 2) (half_pos he)
  have hl := h.limit.eventually (lt_mem_nhds (sub_lt_self _ (half_pos he)))
  filter_upwards [eventually_mem_prefixHull hz, hl] with n hn hlow
  have hxn : x n ∈ K := subset_closure (subset_convexHull ℝ _ (mem_range_self n))
  have hu := Metric.dist_le_diam_of_mem hk hxn hy
  have h₁ := hlow.trans_le (Metric.infDist_le_dist_of_mem hn)
  have h₂ := dist_triangle (x n) y z
  change dist (dist (x n) y) (Metric.diam K) < ε
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith

theorem DiametralSequence.diametral (h : DiametralSequence x)
    {y : X} (hy : y ∈ closure (convexHull ℝ (range x))) :
    IsDiametral (closure (convexHull ℝ (range x))) y := by
  refine ⟨hy, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact Metric.dist_le_diam_of_mem (isBounded_convexHull.mpr h.bounded).closure hy hz
  · intro r hr
    apply le_of_tendsto (h.tendsto_dist hy)
    refine Eventually.of_forall fun n => ?_
    rw [dist_comm]
    exact hr ⟨_, subset_closure (subset_convexHull ℝ _ (mem_range_self n)), rfl⟩

theorem HasNormalStructureRel.sequenceCriterion (hP : IsSubspaceProperty P)
    (h : HasNormalStructureRel P A) (hcl : IsClosed A) (hc : Convex ℝ A) :
    DiametralSequenceCriterionRel P A := by
  intro x hx hd
  let K := closure (convexHull ℝ (range x))
  have hs : range x ⊆ K := (subset_convexHull ℝ _).trans subset_closure
  have hn := (range_nonempty x).mono hs
  have hh := h K (closure_minimal (convexHull_min hx hc) hcl) hn isClosed_closure
    (convex_convexHull ℝ _).closure (fun _ hy => hd.diametral hy)
  exact hP.mono (Submodule.isClosed_topologicalClosure _) (Submodule.isClosed_topologicalClosure _)
    (Submodule.topologicalClosure_mono (Submodule.span_mono hs)) ((hP.closedSpan_iff hn).mpr hh)

theorem HasNormalStructureStar.sequenceCriterion (h : HasNormalStructureStar A)
    (hcl : IsClosed A) (hc : Convex ℝ A) : DiametralSequenceCriterion A :=
  HasNormalStructureRel.sequenceCriterion isSubspaceProperty_star h hcl hc

theorem DiametralSequenceCriterionRel.weak (h : DiametralSequenceCriterionRel P A) :
    WeakDiametralSequenceCriterionRel P A := by
  exact fun x hx hd _ _ => h x hx hd

theorem DiametralSequenceCriterion.weak (h : DiametralSequenceCriterion A) :
    WeakDiametralSequenceCriterion A := by
  exact fun x hx hd _ _ => h x hx hd

end Publication9.Revision20261222
