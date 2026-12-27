module

public import Publication9.Revision20261222.CZeroSum
public import Publication9.Revision20261222.CZeroTrees
public import Publication9.Revision20261222.StarEmbeddings

/-! The space X and its tails fail (*) in
the construction preceding Example 4.10. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace Publication9.Revision20261222

/-- Property (*) fails if every slice of the unit ball contains trees of every
sufficiently large height with all leaves at distance one from the root. -/
theorem not_hasStar_of_ball_trees {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (h : ∀ A, IsSlice {x : Y | ‖x‖ ≤ 1} A →
      ∃ N : ℕ, ∀ n ≥ N, ∃ x, HasTree A {y | ‖y - x‖ = 1} (1 / (n : ℝ)) n x) : ¬ HasStar Y := by
  intro hs
  have hn : {x : Y | ‖x‖ ≤ 1}.Nonempty := ⟨0, by simp⟩
  have hb : Bornology.IsBounded {x : Y | ‖x‖ ≤ 1} :=
    isBounded_iff_forall_norm_le.mpr ⟨1, fun _ hx => hx⟩
  obtain ⟨A, hA, N, _, hfar⟩ := hasStarOn_iff_no_far_tree.mp (hs _ hn hb 1 zero_lt_one)
  obtain ⟨M, hM⟩ := h A hA
  obtain ⟨x, hx⟩ := hM (max N M) (le_max_right _ _)
  exact hfar _ (le_max_left _ _) x (hx.mono Subset.rfl (fun _ hy => Eq.ge hy) le_rfl)

/-- The c₀-sum of rows ℓ₁^{n(m)}(c₀) indexed by m ∈ ℕ. -/
abbrev RowSum (n : ℕ → ℕ) := CZeroSum fun m => LoneRow (n m)

/-- The space X. Rows start at zero, so row m contains m + 1 copies of c₀. -/
abbrev ExampleX := RowSum fun m => m + 1

/-- The norm in X is the supremum over rows of the sum of the c₀ norms in each row. -/
theorem exampleX_norm_le_iff {x : ExampleX} {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ ∀ m, ∑ i, ‖x.1 m i‖ ≤ r := by
  simp only [cZeroSum_norm_le_iff hr, PiLp.norm_eq_of_L1]

/-- The tail of X consisting of rows indexed by m ≥ j. -/
def exampleTail (j : ℕ) : Submodule ℝ ExampleX := cZeroVanish _ (Iio j)

theorem isOpen_weak_halfSpace {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : StrongDual ℝ Y) (a : ℝ) : IsOpen (toWeakSpace ℝ Y '' {y | a < f y}) := by
  let U := {w : WeakSpace ℝ Y | a < f ((toWeakSpace ℝ Y).symm w)}
  change IsOpen (toWeakSpace ℝ Y '' ((toWeakSpace ℝ Y) ⁻¹' U))
  rw [image_preimage_eq _ (toWeakSpace ℝ Y).surjective]
  exact isOpen_lt continuous_const (WeakBilin.eval_continuous (topDualPairing ℝ Y).flip f)

theorem isClosed_exampleTail (j : ℕ) : IsClosed (exampleTail j : Set ExampleX) :=
  isClosed_cZeroVanish _

/-- Every slice of the unit ball of a tail contains trees of every
sufficiently large height with all leaves at distance one from the root. -/
theorem exampleTail_far_tree (j : ℕ) {A : Set (exampleTail j)}
    (hA : IsSlice {x | ‖x‖ ≤ 1} A) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ x, HasTree A {y | ‖y - x‖ = 1} (1 / (n : ℝ)) n x := by
  obtain ⟨⟨z₀, hz₀⟩, f, a, rfl⟩ := hA
  obtain ⟨hzD, hfz⟩ := hz₀
  let p := cZeroCoordinates fun m => LoneRow (m + 1)
  let c (s : Finset ℕ) : exampleTail j := ⟨p.cut s z₀.1, cut_mem_cZeroVanish z₀.2 s⟩
  have hc : Tendsto c atTop (𝓝 z₀) := tendsto_subtype_rng.mpr (p.expansion z₀.1)
  obtain ⟨s, hs⟩ := (((f.continuous.tendsto z₀).comp hc).eventually (lt_mem_nhds hfz)).exists
  have hz : ‖z₀.1‖ ≤ 1 := hzD
  refine ⟨s.sup id + j + 2, fun n hn => ⟨c s, ?_⟩⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hms : m ∉ s := fun h => by
    have hle : m ≤ s.sup id := Finset.le_sup (f := id) h
    omega
  have hmj : m ∉ Iio j := fun h => by
    have hlt : m < j := h
    omega
  let R : LoneRow (m + 1) →L[ℝ] exampleTail j :=
    (cZeroPut (E := fun m => LoneRow (m + 1)) m).codRestrict (exampleTail j)
      (cZeroPut_mem_cZeroVanish (E := fun m => LoneRow (m + 1)) hmj)
  have ht : HasTree {x : exampleTail j | ‖x‖ ≤ 1} {y | ‖y - c s‖ = 1} (1 / ((m + 1 : ℕ) : ℝ))
      (m + 1) (c s) := by
    refine hasTree_of_row (Nat.succ_pos m) R
      (norm_cZeroPut (E := fun m => LoneRow (m + 1)) m) fun w hw => ?_
    exact cZeroSum_norm_add_put_le (p.coord_cut_notMem hms z₀.1) w
      ((norm_cZero_cut_le s z₀.1).trans hz) hw
  exact ht.prune (isOpen_weak_halfSpace f a) hs

theorem not_hasStar_exampleTail (j : ℕ) : ¬ HasStar (exampleTail j) :=
  not_hasStar_of_ball_trees fun _ => exampleTail_far_tree j

theorem not_hasStar_exampleX : ¬ HasStar ExampleX :=
  fun h => not_hasStar_exampleTail 0 (h.submodule _)

end Publication9.Revision20261222
