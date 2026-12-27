module

public import Publication9.OrderedPartitions

/-! Ordered interval partitions with prescribed finitely many endpoints. -/
@[expose] public section
noncomputable section
open Set
open scoped BigOperators
namespace Publication9
namespace OrderedColourPartition

/-- The widths of successive cuts telescope. -/
theorem sum_cut_widths (c : ℕ → ℝ) (n : ℕ) :
    (∑ i : Fin n, (c (i.val + 1) - c i.val)) = c n - c 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

/-- The weighted construction recovers any prescribed cut sequence. -/
theorem weightedCut_differences (c : ℕ → ℝ) (n : ℕ) (h0 : c 0 = 0) (k : ℕ) (hk : k ≤ n) :
    weightedCut 0 1 (fun i : Fin n => c (i.val + 1) - c i.val) k = c k := by
  induction k with
  | zero => simpa only [weightedCut_zero] using h0.symm
  | succ k ih =>
    have hkn : k < n := by omega
    have hp := ih hkn.le
    have hw := weightedCut_succ_sub (0 : ℝ) 1
      (fun i : Fin n => c (i.val + 1) - c i.val) (⟨k, hkn⟩ : Fin n)
    simp only [Fin.val_mk, sub_zero, one_mul] at hw
    linarith

/-- Build an ordered partition directly from a strictly increasing cut sequence. -/
def ofCuts (n : ℕ) (c : ℕ → ℝ) (h0 : c 0 = 0) (hn : c n = 1)
    (hc : StrictMonoOn c (Iic n)) : OrderedColourPartition :=
  let w : Fin n → ℝ := fun i => c (i.val + 1) - c i.val
  let hw : ∀ i, 0 < w i := fun i => sub_pos.mpr
    (hc (show i.val ∈ Iic n from i.isLt.le) (show i.val + 1 ∈ Iic n from i.isLt)
      (Nat.lt_succ_self _))
  let hs : ∑ i, w i = 1 := by rw [sum_cut_widths, hn, h0, sub_zero]
  let O := ofWeights n w hw hs
  { partition := O.partition
    cut := c
    first := h0
    last := hn
    strict := hc
    interval := by
      intro i
      have h := O.interval i
      change O.partition.cell i ∩ Ioc (0 : ℝ) 1 =
        Ioc (weightedCut 0 1 w i.val) (weightedCut 0 1 w (i.val + 1)) at h
      rw [weightedCut_differences c n h0 i.val i.isLt.le,
        weightedCut_differences c n h0 (i.val + 1) i.isLt] at h
      exact h }

@[simp] theorem ofCuts_size (n : ℕ) (c : ℕ → ℝ) (h0 : c 0 = 0) (hn : c n = 1)
    (hc : StrictMonoOn c (Iic n)) : (ofCuts n c h0 hn hc).partition.size = n := rfl

@[simp] theorem ofCuts_cut (n : ℕ) (c : ℕ → ℝ) (h0 : c 0 = 0) (hn : c n = 1)
    (hc : StrictMonoOn c (Iic n)) (k : ℕ) : (ofCuts n c h0 hn hc).cut k = c k := rfl

/-- Sort a finite set of endpoints containing 0 and 1, with no added endpoints. -/
theorem exists_sorted_cuts (B : Finset ℝ) (h0 : 0 ∈ B) (h1 : 1 ∈ B)
    (hB : ∀ t ∈ B, t ∈ Icc (0 : ℝ) 1) :
    ∃ (n : ℕ) (c : ℕ → ℝ), 0 < n ∧ c 0 = 0 ∧ c n = 1 ∧ StrictMonoOn c (Iic n) ∧
      (∀ k ≤ n, c k ∈ B) ∧ ∀ t ∈ B, ∃ k ≤ n, c k = t := by
  classical
  have hsub : ({0, 1} : Finset ℝ) ⊆ B := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact h0
    · exact h1
  have hcard : 2 ≤ B.card := by
    simpa using Finset.card_le_card hsub
  let n := B.card - 1
  have hBn : B.card = n + 1 := by dsimp [n]; omega
  let e : Fin (n + 1) ≃o B := B.orderIsoOfFin hBn
  let c : ℕ → ℝ := fun k => (e ⟨min k n, by omega⟩).val
  have hc (k : ℕ) (hk : k ≤ n) : c k = (e ⟨k, by omega⟩).val := by
    apply congrArg (fun j : Fin (n + 1) => (e j).val)
    apply Fin.ext
    exact Nat.min_eq_left hk
  have hmem (k : ℕ) (hk : k ≤ n) : c k ∈ B := by
    rw [hc k hk]
    exact (e ⟨k, by omega⟩).property
  have hstrict : StrictMonoOn c (Iic n) := by
    intro a ha b hb hab
    rw [hc a ha, hc b hb]
    exact e.strictMono hab
  have hsurj : ∀ t ∈ B, ∃ k ≤ n, c k = t := by
    intro t ht
    let j := e.symm ⟨t, ht⟩
    refine ⟨j.val, by omega, ?_⟩
    rw [hc j.val (by omega)]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)
  have hfirst : c 0 = 0 := by
    obtain ⟨k, hk, hzero⟩ := hsurj 0 h0
    have hle := hstrict.monotoneOn (show 0 ∈ Iic n by exact Nat.zero_le _)
      hk (Nat.zero_le k)
    rw [hzero] at hle
    exact le_antisymm hle (hB _ (hmem 0 (Nat.zero_le _))).1
  have hlast : c n = 1 := by
    obtain ⟨k, hk, hone⟩ := hsurj 1 h1
    have hle := hstrict.monotoneOn hk (show n ∈ Iic n from le_refl n) hk
    rw [hone] at hle
    exact le_antisymm (hB _ (hmem n (le_refl n))).2 hle
  exact ⟨n, c, by dsimp [n]; omega, hfirst, hlast, hstrict, hmem, hsurj⟩

/-- Every finite endpoint set gives an actual ordered interval partition. -/
theorem exists_with_endpoints (B : Finset ℝ) (h0 : 0 ∈ B) (h1 : 1 ∈ B)
    (hB : ∀ t ∈ B, t ∈ Icc (0 : ℝ) 1) :
    ∃ O : OrderedColourPartition,
      (∀ k ≤ O.partition.size, O.cut k ∈ B) ∧
      ∀ t ∈ B, ∃ k ≤ O.partition.size, O.cut k = t := by
  obtain ⟨n, c, _, hc0, hcn, hc, hmem, hsurj⟩ := exists_sorted_cuts B h0 h1 hB
  exact ⟨ofCuts n c hc0 hcn hc, hmem, hsurj⟩

end OrderedColourPartition
end Publication9
