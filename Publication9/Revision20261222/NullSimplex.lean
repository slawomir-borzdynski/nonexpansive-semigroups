module

public import Publication9.Revision20261222.CZeroTrees
public import Publication9.Revision20261222.WeakProducts

/-! Zbiór H z przykładów 4.10 i 4.11 (Main-2026-12-22.tex, wiersze 558–559).
Domknięta otoczka wypukła zera i ciągu słabo zbieżnego do zera w dowolnej
przestrzeni Banacha jest słabo zwarta. Jej punkty to sumy szeregów
o nieujemnych współczynnikach z sumą co najwyżej jeden. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

/-- Nieujemne ciągi o sumie co najwyżej jeden. -/
def subWeights : Set (ℕ → ℝ) :=
  {a | (∀ n, 0 ≤ a n) ∧ ∀ s : Finset ℕ, ∑ n ∈ s, a n ≤ 1}

theorem subWeights_le_one {a : ℕ → ℝ} (ha : a ∈ subWeights) (n : ℕ) : a n ≤ 1 := by
  simpa using ha.2 {n}

theorem subWeights_summable {a : ℕ → ℝ} (ha : a ∈ subWeights) : Summable a :=
  summable_of_sum_le ha.1 ha.2

theorem subWeights_tsum_le {a : ℕ → ℝ} (ha : a ∈ subWeights) : ∑' n, a n ≤ 1 :=
  Real.tsum_le_of_sum_le ha.1 ha.2

theorem isCompact_subWeights : IsCompact subWeights := by
  refine (isCompact_univ_pi fun _ : ℕ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun a ha n _ => ⟨ha.1 n, subWeights_le_one ha n⟩
  have h : subWeights = (⋂ n, {a : ℕ → ℝ | 0 ≤ a n}) ∩
      ⋂ s : Finset ℕ, {a : ℕ → ℝ | ∑ n ∈ s, a n ≤ 1} := by
    ext a
    simp [subWeights]
  rw [h]
  exact (isClosed_iInter fun n => isClosed_le continuous_const (continuous_apply n)).inter
    (isClosed_iInter fun s => isClosed_le
      (continuous_finsetSum _ fun n _ => continuous_apply n) continuous_const)

theorem convex_subWeights : Convex ℝ subWeights := by
  intro a ha b hb s t hs ht hst
  refine ⟨fun n => add_nonneg (mul_nonneg hs (ha.1 n)) (mul_nonneg ht (hb.1 n)), fun F => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith [ha.2 F, hb.2 F]

theorem zero_mem_subWeights : (0 : ℕ → ℝ) ∈ subWeights := ⟨fun _ => le_rfl, fun s => by simp⟩

theorem single_mem_subWeights (n : ℕ) : (Pi.single n 1 : ℕ → ℝ) ∈ subWeights := by
  refine ⟨fun k => ?_, fun s => ?_⟩
  · by_cases h : k = n <;> simp [h]
  · rw [Finset.sum_pi_single']
    split_ifs <;> norm_num

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Domknięta otoczka wypukła zera i wektorów uₙ. -/
def nullSimplex (u : ℕ → E) : Set E := closedConvexHull ℝ (insert 0 (range u))

theorem zero_mem_nullSimplex (u : ℕ → E) : (0 : E) ∈ nullSimplex u :=
  subset_closedConvexHull (mem_insert _ _)

theorem mem_nullSimplex_self (u : ℕ → E) (n : ℕ) : u n ∈ nullSimplex u :=
  subset_closedConvexHull (mem_insert_of_mem _ (mem_range_self n))

theorem convex_nullSimplex (u : ℕ → E) : Convex ℝ (nullSimplex u) := convex_closedConvexHull

theorem isClosed_nullSimplex (u : ℕ → E) : IsClosed (nullSimplex u) := isClosed_closedConvexHull

theorem weakTendsto_dual {ι : Type} {l : Filter ι} {u : ι → E} {x : E} (h : WeakTendsto u l x)
    (f : StrongDual ℝ E) : Tendsto (fun i => f (u i)) l (𝓝 (f x)) :=
  ((WeakBilin.eval_continuous (topDualPairing ℝ E).flip f).tendsto _).comp h

/-- Ciąg słabo zbieżny do zera jest ograniczony. -/
theorem exists_norm_le_of_weakNull {u : ℕ → E} (hu : WeakTendsto u atTop 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖u n‖ ≤ M := by
  have hpt (f : StrongDual ℝ E) :
      ∃ C, ∀ n, ‖NormedSpace.inclusionInDoubleDual ℝ E (u n) f‖ ≤ C := by
    obtain ⟨C, hC⟩ := (weakTendsto_dual hu f).norm.bddAbove_range
    exact ⟨C, fun n => hC (mem_range_self n)⟩
  obtain ⟨M, hM⟩ := banach_steinhaus hpt
  have h (n : ℕ) : ‖u n‖ ≤ M := by
    rw [← (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := E)).norm_map (u n)]
    exact hM n
  exact ⟨M, (norm_nonneg _).trans (h 0), h⟩

theorem summable_subWeights_smul [CompleteSpace E] {u : ℕ → E} (hu : WeakTendsto u atTop 0)
    {a : ℕ → ℝ} (ha : a ∈ subWeights) : Summable fun n => a n • u n := by
  obtain ⟨M, _, hM⟩ := exists_norm_le_of_weakNull hu
  refine Summable.of_norm_bounded ((subWeights_summable ha).mul_right M) fun n => ?_
  rw [norm_smul, Real.norm_of_nonneg (ha.1 n)]
  exact mul_le_mul_of_nonneg_left (hM n) (ha.1 n)

/-- Ogon szeregu ∑ aₙcₙ szacuje się jednostajnie po wagach a. -/
theorem continuous_weighted_tsum {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    Continuous fun a : subWeights => ∑' n, a.1 n * c n := by
  have hu : TendstoUniformly (fun N (a : subWeights) => ∑ n ∈ Finset.range N, a.1 n * c n)
      (fun a => ∑' n, a.1 n * c n) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with K hK a
    obtain ⟨C, hC⟩ := hc.norm.bddAbove_range
    have hs : Summable fun n => a.1 n * c n := by
      refine Summable.of_norm_bounded ((subWeights_summable a.2).mul_right C) fun n => ?_
      rw [norm_mul, Real.norm_of_nonneg (a.2.1 n)]
      exact mul_le_mul_of_nonneg_left (hC (mem_range_self n)) (a.2.1 n)
    have hak : Summable fun n => a.1 (n + K) :=
      (summable_nat_add_iff K).mpr (subWeights_summable a.2)
    rw [dist_eq_norm, ← hs.sum_add_tsum_nat_add K, add_sub_cancel_left]
    have ht : ∑' n, a.1 (n + K) ≤ 1 := by
      have h1 := (subWeights_summable a.2).sum_add_tsum_nat_add K
      have h2 := Finset.sum_nonneg fun n (_ : n ∈ Finset.range K) => a.2.1 n
      linarith [subWeights_tsum_le a.2]
    have hb : ‖∑' n, a.1 (n + K) * c (n + K)‖ ≤ (∑' n, a.1 (n + K)) * (ε / 2) := by
      refine tsum_of_norm_bounded (hak.hasSum.mul_right (ε / 2)) fun n => ?_
      rw [norm_mul, Real.norm_of_nonneg (a.2.1 _)]
      have h := hN (n + K) (by omega)
      rw [dist_zero_right] at h
      exact mul_le_mul_of_nonneg_left h.le (a.2.1 _)
    nlinarith
  refine hu.continuous (Frequently.of_forall fun N => ?_)
  exact continuous_finsetSum _ fun n _ =>
    ((continuous_apply n).comp continuous_subtype_val).mul continuous_const

theorem weaklyCompact_weighted_sums [CompleteSpace E] {u : ℕ → E}
    (hu : WeakTendsto u atTop 0) :
    WeaklyCompact ((fun a : ℕ → ℝ => ∑' n, a n • u n) '' subWeights) := by
  have hΦ : Continuous fun a : subWeights => toWeakSpace ℝ E (∑' n, a.1 n • u n) := by
    refine WeakBilin.continuous_of_continuous_eval _ fun f => ?_
    have h := continuous_weighted_tsum (c := fun n => f (u n)) (by simpa using weakTendsto_dual hu f)
    refine h.congr fun a => ?_
    have hs := f.map_tsum (summable_subWeights_smul hu a.2)
    simp only [map_smul, smul_eq_mul] at hs
    exact hs.symm
  have : CompactSpace subWeights := isCompact_iff_compactSpace.mp isCompact_subWeights
  have h := isCompact_range hΦ
  unfold WeaklyCompact
  rwa [image_image, image_eq_range]

/-- Opis zbioru H przez współczynniki. -/
theorem nullSimplex_eq_image [CompleteSpace E] {u : ℕ → E} (hu : WeakTendsto u atTop 0) :
    nullSimplex u = (fun a : ℕ → ℝ => ∑' n, a n • u n) '' subWeights := by
  apply Subset.antisymm
  · refine closedConvexHull_min ?_ ?_ (weaklyCompact_weighted_sums hu).isClosed
    · rintro _ (rfl | ⟨n, rfl⟩)
      · exact ⟨0, zero_mem_subWeights, by simp⟩
      · refine ⟨_, single_mem_subWeights n, ?_⟩
        change ∑' k, (Pi.single n 1 : ℕ → ℝ) k • u k = u n
        rw [tsum_eq_single n fun k hk => by simp [Pi.single_eq_of_ne hk]]
        simp
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ s t hs ht hst
      refine ⟨_, convex_subWeights ha hb hs ht hst, ?_⟩
      have h1 := (summable_subWeights_smul hu ha).hasSum.const_smul s
      have h2 := (summable_subWeights_smul hu hb).hasSum.const_smul t
      refine Eq.trans ?_ (h1.add h2).tsum_eq
      exact tsum_congr fun n => by simp [add_smul, mul_smul]
  · rintro _ ⟨a, ha, rfl⟩
    refine (isClosed_nullSimplex u).mem_of_tendsto
      (summable_subWeights_smul hu ha).hasSum (Eventually.of_forall fun s => ?_)
    have h := (convex_nullSimplex u).sum_mem (t := Finset.insertNone s)
      (w := fun o : Option ℕ => o.elim (1 - ∑ n ∈ s, a n) a)
      (z := fun o : Option ℕ => o.elim 0 u) ?_ ?_ ?_
    · simpa using h
    · rintro (_ | n) _
      · exact sub_nonneg.mpr (ha.2 s)
      · exact ha.1 n
    · simp
    · rintro (_ | n) _
      · exact zero_mem_nullSimplex u
      · exact mem_nullSimplex_self u n

/-- Słaba zwartość H (wiersz 558). -/
theorem weaklyCompact_nullSimplex [CompleteSpace E] {u : ℕ → E}
    (hu : WeakTendsto u atTop 0) : WeaklyCompact (nullSimplex u) := by
  rw [nullSimplex_eq_image hu]
  exact weaklyCompact_weighted_sums hu

end Publication9.Revision20261222
