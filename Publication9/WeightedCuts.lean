module

public import Publication9.Basic

/-! Cut points and the disjoint covering for a weighted subdivision of one interval. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace Publication9

/-- Sum of weights strictly before the natural-number position k. -/
def weightedCut {n : ℕ} (α β : ℝ) (w : Fin n → ℝ) (k : ℕ) : ℝ :=
  α + (β - α) * ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), w j

theorem weighted_size_pos {n : ℕ} (w : Fin n → ℝ) (hw : ∑ i, w i = 1) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := by omega
  subst n
  simp at hw

theorem weightedCut_zero {n : ℕ} (α β : ℝ) (w : Fin n → ℝ) :
    weightedCut α β w 0 = α := by
  simp [weightedCut]

theorem weightedCut_last {n : ℕ} (α β : ℝ) (w : Fin n → ℝ) (hw : ∑ i, w i = 1) :
    weightedCut α β w n = β := by
  have hf : Finset.univ.filter (fun j : Fin n => j.val < n) = Finset.univ := by
    ext j
    simp
  simp only [weightedCut, hf, hw]
  ring

theorem weightedCut_succ_sub {n : ℕ} (α β : ℝ) (w : Fin n → ℝ) (i : Fin n) :
    weightedCut α β w (i.val + 1) - weightedCut α β w i.val = (β - α) * w i := by
  have hs : Finset.univ.filter (fun j : Fin n => j.val < i.val + 1) =
      insert i (Finset.univ.filter (fun j : Fin n => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hi : i ∉ Finset.univ.filter (fun j : Fin n => j.val < i.val) := by simp
  unfold weightedCut
  rw [hs, Finset.sum_insert hi]
  ring

theorem weightedCut_lt_succ {n : ℕ} {α β : ℝ} (hab : α < β)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (i : Fin n) :
    weightedCut α β w i.val < weightedCut α β w (i.val + 1) := by
  apply sub_pos.mp
  rw [weightedCut_succ_sub]
  exact mul_pos (sub_pos.mpr hab) (hw i)

theorem weightedCut_volume {n : ℕ} (α β : ℝ) (w : Fin n → ℝ) (i : Fin n) :
    volume (Ioc (weightedCut α β w i.val) (weightedCut α β w (i.val + 1))) =
      ENNReal.ofReal ((β - α) * w i) := by
  rw [Real.volume_Ioc, weightedCut_succ_sub]

/-- Nonnegative weights give a monotone cut function, constant after n. -/
theorem weightedCut_monotone {n : ℕ} {α β : ℝ} (hab : α ≤ β)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) : Monotone (weightedCut α β w) := by
  intro i j hij
  unfold weightedCut
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hab)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨hkU, hki⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hkU, hki.trans_le hij⟩
  · intro k _ _
    exact hw k

/-- The cuts are strictly increasing on exactly the relevant range 0..n. -/
theorem weightedCut_strictMonoOn {n : ℕ} {α β : ℝ} (hab : α < β)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    StrictMonoOn (weightedCut α β w) (Iic n) := by
  intro i _hi j hj hij
  have hin : i < n := hij.trans_le hj
  exact (weightedCut_lt_succ hab w hw ⟨i, hin⟩).trans_le
    (weightedCut_monotone hab.le w (fun k => (hw k).le) (Nat.succ_le_of_lt hij))

/-- Half-open weighted cells are pairwise disjoint, including their boundaries. -/
theorem weightedCut_cells_disjoint {n : ℕ} {α β : ℝ} (hab : α ≤ β)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Pairwise (fun i j : Fin n => Disjoint
      (Ioc (weightedCut α β w i.val) (weightedCut α β w (i.val + 1)))
      (Ioc (weightedCut α β w j.val) (weightedCut α β w (j.val + 1)))) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact Ioc_disjoint_Ioc_of_le
      (weightedCut_monotone hab w hw (show i.val + 1 ≤ j.val by omega))
  · exact (Ioc_disjoint_Ioc_of_le
      (weightedCut_monotone hab w hw (show j.val + 1 ≤ i.val by omega))).symm

/-- The finite weighted cells cover the original interval exactly. -/
theorem weightedCut_cells_cover {n : ℕ} {α β : ℝ} (hab : α ≤ β)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    (⋃ i : Fin n, Ioc (weightedCut α β w i.val) (weightedCut α β w (i.val + 1))) =
      Ioc α β := by
  have hmono := weightedCut_monotone hab w hw
  apply Set.Subset.antisymm
  · intro t ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    have hlo := hmono (Nat.zero_le i.val)
    have hhi := hmono (show i.val + 1 ≤ n by omega)
    rw [weightedCut_zero] at hlo
    rw [weightedCut_last α β w hsum] at hhi
    exact ⟨hlo.trans_lt hi.1, hi.2.trans hhi⟩
  · intro t ht
    have ht' : t ∈ Ioc (weightedCut α β w 0) (weightedCut α β w n) := by
      simpa only [weightedCut_zero, weightedCut_last α β w hsum] using ht
    obtain ⟨k, hk, hcell⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc n (weightedCut α β w) ht')
    exact mem_iUnion.mpr ⟨⟨k, Finset.mem_range.mp hk⟩, hcell⟩

end Publication9
