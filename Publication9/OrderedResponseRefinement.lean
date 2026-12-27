module

public import Publication9.OrderedPartitionCuts
public import Publication9.FiniteResponseRefinement
public import Publication9.IntervalCellOrder

/-! Arbitrarily fine ordered presentations of finite response curves. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
namespace Publication9
namespace OrderedColourPartition

/-- A represented endpoint below the next cut is no greater than the current cut. -/
theorem cut_le_of_lt_next (O : OrderedColourPartition) (i : Fin O.partition.size)
    (k : ℕ) (hk : k ≤ O.partition.size) (hlt : O.cut k < O.cut (i.val + 1)) :
    O.cut k ≤ O.cut i.val := by
  by_contra h
  have hik : i.val + 1 ≤ k := by
    by_contra hn
    have hki : k ≤ i.val := by omega
    exact h (O.strict.monotoneOn hk i.isLt.le hki)
  exact (not_lt_of_ge (O.strict.monotoneOn i.isLt hk hik)) hlt

/-- Including the original left endpoints suffices to refine every old cell. -/
theorem refinement_of_left_endpoints (O : OrderedColourPartition) (P : ColourPartition)
    (D : P.WeightedSubdivision)
    (hleft : ∀ i, ∃ k ≤ O.partition.size, O.cut k = D.left i) :
    Nonempty (ColourPartition.Refinement O.partition P) := by
  have hcell (i : Fin O.partition.size) :
      O.partition.cell i ∩ Ioc (0 : ℝ) 1 ⊆
        P.cell (P.index (O.cut (i.val + 1))) := by
    have hlt := O.strict i.isLt.le i.isLt (Nat.lt_succ_self i.val)
    have hb := O.partition.interval_bounds i hlt (O.interval i)
    have hend : O.cut (i.val + 1) ∈ Ioc (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt hb.1 hlt, hb.2⟩
    let j := P.index (O.cut (i.val + 1))
    have hj : O.cut (i.val + 1) ∈ Ioc (D.left j) (D.right j) := by
      rw [← D.interval j]
      exact ⟨rfl, hend⟩
    obtain ⟨k, hk, heq⟩ := hleft j
    have hleftle : D.left j ≤ O.cut i.val := by
      rw [← heq]
      exact O.cut_le_of_lt_next i k hk (heq ▸ hj.1)
    intro t ht
    have ht' := ht
    rw [O.interval i] at ht'
    have hmem : t ∈ Ioc (D.left j) (D.right j) :=
      ⟨lt_of_le_of_lt hleftle ht'.1, ht'.2.trans hj.2⟩
    rw [← D.interval j] at hmem
    exact hmem.1
  refine ⟨⟨fun i => P.index (O.cut (i.val + 1)), ?_⟩⟩
  intro t ht
  exact (hcell (O.partition.index t) ⟨rfl, ht⟩).symm

/-- A partition containing the cuts of a fine partition is itself fine. -/
theorem mesh_lt_of_cuts (O U : OrderedColourPartition) (δ : ℝ)
    (hwidth : ∀ i : Fin U.partition.size, U.cut (i.val + 1) - U.cut i.val < δ)
    (hcuts : ∀ k ≤ U.partition.size, ∃ j ≤ O.partition.size, O.cut j = U.cut k) :
    ∀ i : Fin O.partition.size, O.cut (i.val + 1) - O.cut i.val < δ := by
  intro i
  have hlt := O.strict i.isLt.le i.isLt (Nat.lt_succ_self i.val)
  have hb := O.partition.interval_bounds i hlt (O.interval i)
  have hend : O.cut (i.val + 1) ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_of_le_of_lt hb.1 hlt, hb.2⟩
  let j := U.partition.index (O.cut (i.val + 1))
  have hj : O.cut (i.val + 1) ∈ Ioc (U.cut j.val) (U.cut (j.val + 1)) := by
    rw [← U.interval j]
    exact ⟨rfl, hend⟩
  obtain ⟨k, hk, heq⟩ := hcuts j.val j.isLt.le
  have hleftle : U.cut j.val ≤ O.cut i.val := by
    rw [← heq]
    exact O.cut_le_of_lt_next i k hk (heq ▸ hj.1)
  linarith [hwidth j, hj.2]

/-- Every finite interval partition has an arbitrarily fine ordered refinement. -/
theorem exists_fine_refinement (P : ColourPartition) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (O : OrderedColourPartition) (R : ColourPartition.Refinement O.partition P),
      ∀ i : Fin O.partition.size, O.cut (i.val + 1) - O.cut i.val < δ := by
  classical
  obtain ⟨U, hU⟩ := exists_fine δ hδ
  let D := P.blockSubdivision ColourPartition.trivial
  let B : Finset ℝ := Finset.univ.image D.left ∪
    Finset.univ.image (fun k : Fin (U.partition.size + 1) => U.cut k.val)
  have hcuts : ∀ k ≤ U.partition.size, U.cut k ∈ B := by
    intro k hk
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨k, by omega⟩,
      Finset.mem_univ _, rfl⟩)
  have h0 : 0 ∈ B := by simpa only [U.first] using hcuts 0 (Nat.zero_le _)
  have h1 : 1 ∈ B := by simpa only [U.last] using hcuts U.partition.size le_rfl
  have hB : ∀ t ∈ B, t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      have hb := P.interval_bounds i (D.lt i) (D.interval i)
      exact ⟨hb.1, (D.lt i).le.trans hb.2⟩
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
      have hk : k.val ≤ U.partition.size := by omega
      constructor
      · simpa only [U.first] using
          U.strict.monotoneOn (Nat.zero_le _) hk (Nat.zero_le k.val)
      · simpa only [U.last] using U.strict.monotoneOn hk (le_refl U.partition.size) hk
  obtain ⟨O, _, hO⟩ := exists_with_endpoints B h0 h1 hB
  obtain ⟨R⟩ := O.refinement_of_left_endpoints P D (fun i =>
    hO _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
  exact ⟨O, R, O.mesh_lt_of_cuts U δ hU (fun k hk => hO _ (hcuts k hk))⟩
end OrderedColourPartition

variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Semigroup S] {K : Set X}

/-- The selected curve retains an ordered representation of any prescribed mesh. -/
theorem FiniteActionResponseData.exists_fine_representation
    {T : NonexpansiveAction S K} {L : Set (Ultrafilter S)} (D : FiniteActionResponseData T L)
    (hc : Convex ℝ K) (y x : K) (Γ : ℝ → X) (hΓ : (D.asData hc).IsCurveFrom y x Γ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (O : OrderedColourPartition) (R : ColourPartition.Refinement O.partition D.partition),
      (∀ i : Fin O.partition.size, O.cut (i.val + 1) - O.cut i.val < δ) ∧
      ((D.refine hc O.partition R).asData hc).IsCurveFrom y x Γ := by
  obtain ⟨O, R, hmesh⟩ := OrderedColourPartition.exists_fine_refinement D.partition δ hδ
  exact ⟨O, R, hmesh, (D.refine_isCurveFrom_iff hc O.partition R y x Γ).mpr hΓ⟩

end Publication9
