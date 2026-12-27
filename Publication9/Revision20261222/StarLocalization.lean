module

public import Publication9.Revision20261222.StarDifferenceSpan
public import Publication9.Revision20261222.StarSeparable

/-! Lokalizacja porażki (*) na ciągu z B, Main-2026-12-22.tex, wiersze 149–151. -/

@[expose] public section
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Pointwise
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {A B : Set X}

/-- Dla ośrodkowego zbioru w domkniętej otoczce liniowej wystarcza
przeliczalny podzbiór pierwotnych generatorów. -/
theorem exists_countable_closedSpan (ha : IsSeparable A)
    (h : A ⊆ (Submodule.span ℝ B).topologicalClosure) :
    ∃ C ⊆ B, C.Countable ∧ A ⊆ (Submodule.span ℝ C).topologicalClosure := by
  classical
  obtain ⟨T, ht, htc, hd⟩ := ha.exists_countable_dense_subset
  let _ : Countable T := htc.to_subtype
  choose v hv hlim using fun t : T =>
    mem_closure_iff_seq_limit.mp (show t.val ∈ closure (↑(Submodule.span ℝ B) : Set X)
      from h (ht t.property))
  choose F hF hm using fun (t : T) (n : ℕ) =>
    Submodule.mem_span_finite_of_mem_span (hv t n)
  let C := ⋃ t : T, ⋃ n : ℕ, (F t n : Set X)
  refine ⟨C, iUnion_subset fun t => iUnion_subset (hF t),
    countable_iUnion fun t => countable_iUnion fun n => (F t n).finite_toSet.countable, ?_⟩
  apply hd.trans
  apply closure_minimal _ (Submodule.isClosed_topologicalClosure _)
  intro x hx
  let t : T := ⟨x, hx⟩
  apply (Submodule.isClosed_topologicalClosure (Submodule.span ℝ C)).mem_of_tendsto (hlim t)
  apply Eventually.of_forall
  intro n
  have hs : (F t n : Set X) ⊆ C := fun _ hy => mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨n, hy⟩⟩
  exact Submodule.le_topologicalClosure _ (Submodule.span_mono hs (hm t n))

theorem exists_sequence_differenceSpan (hn : B.Nonempty) (ha : IsSeparable A)
    (h : A ⊆ differenceSpan B) :
    ∃ x : ℕ → X, range x ⊆ B ∧ A ⊆ differenceSpan (range x) := by
  obtain ⟨b, hb⟩ := hn
  obtain ⟨S, hs, hsc, hA⟩ := exists_countable_closedSpan (B := B - B) ha h
  let _ : Countable S := hsc.to_subtype
  choose u hu v hv he using fun s : S => Set.mem_sub.mp (hs s.property)
  let C := insert b (range u ∪ range v)
  have hc : C.Countable := ((countable_range u).union (countable_range v)).insert b
  have hC : C ⊆ B := insert_subset hb (union_subset (range_subset_iff.mpr hu)
    (range_subset_iff.mpr hv))
  obtain ⟨x, hx⟩ := hc.exists_eq_range ⟨b, mem_insert b _⟩
  refine ⟨x, hx ▸ hC, ?_⟩
  rw [← hx]
  have hS : S ⊆ C - C := by
    intro s hmem
    let i : S := ⟨s, hmem⟩
    exact ⟨u i, mem_insert_of_mem _ (Or.inl (mem_range_self i)), v i,
      mem_insert_of_mem _ (Or.inr (mem_range_self i)), he i⟩
  exact fun _ hy => Submodule.topologicalClosure_mono (Submodule.span_mono hS) (hA hy)

theorem exists_sequence_not_hasStar (hn : B.Nonempty) (h : ¬ HasStar (differenceSpan B)) :
    ∃ x : ℕ → X, range x ⊆ B ∧ ¬ HasStar (differenceSpan (range x)) := by
  by_contra! hgood
  apply h
  apply hasStar_iff_separable.mpr
  intro E _ hsep
  let J := (differenceSpan B).subtypeL.comp E.subtypeL
  obtain ⟨x, hx, hsub⟩ := exists_sequence_differenceSpan hn
    (isSeparable_range J.continuous) (range_subset_iff.mpr fun y => y.val.property)
  let K := J.codRestrict (differenceSpan (range x)) (fun y => hsub (mem_range_self y))
  apply hasStar_of_bounded_below (hgood x hx) K (c := 1) zero_lt_one
  intro y
  rw [one_mul]
  exact le_rfl

/-- Wystarczy sprawdzić różnice względem jednego punktu. -/
theorem differenceSpan_range_le {x : ℕ → X} {E : Submodule ℝ X}
    (hc : IsClosed (E : Set X)) (hx : ∀ n, x n - x 0 ∈ E) :
    differenceSpan (range x) ≤ E := by
  apply Submodule.topologicalClosure_minimal _ _ hc
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  change x i - x j ∈ E
  rw [← sub_sub_sub_cancel_right (x i) (x j) (x 0)]
  exact E.sub_mem (hx i) (hx j)

/-- Niezależne skalowanie różnic przez niezerowe liczby nie zmienia V. -/
theorem differenceSpan_range_rescale (x : ℕ → X) {θ : ℕ → ℝ} (hθ : ∀ n, θ n ≠ 0) :
    differenceSpan (range (fun n => x 0 + θ n • (x n - x 0))) = differenceSpan (range x) := by
  let y := fun n => x 0 + θ n • (x n - x 0)
  have he (n : ℕ) : y n - y 0 = θ n • (x n - x 0) := by
    simp only [y, sub_self, smul_zero, add_zero, add_sub_cancel_left]
  change differenceSpan (range y) = differenceSpan (range x)
  apply le_antisymm
  · apply differenceSpan_range_le (Submodule.isClosed_topologicalClosure _)
    intro n
    rw [he]
    exact (differenceSpan (range x)).smul_mem _ (sub_mem_differenceSpan
      (mem_range_self n) (mem_range_self 0))
  · apply differenceSpan_range_le (Submodule.isClosed_topologicalClosure _)
    intro n
    apply ((differenceSpan (range y)).smul_mem_iff (hθ n)).mp
    rw [← he]
    exact sub_mem_differenceSpan (mem_range_self n) (mem_range_self 0)

/-- W zbiorze wypukłym można zmniejszyć średnicę i wymusić zbieżność do
pierwszego wyrazu, zachowując dokładnie tę samą przestrzeń różnic. -/
theorem exists_small_sequence_same_differenceSpan (hc : Convex ℝ B)
    {x : ℕ → X} (hx : range x ⊆ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : ℕ → X, range y ⊆ B ∧ y 0 = x 0 ∧ Tendsto y atTop (𝓝 (y 0)) ∧
      Metric.diam (range y) < δ ∧ differenceSpan (range y) = differenceSpan (range x) := by
  let r (n : ℕ) := δ / 4 * (1 / 2 : ℝ) ^ n
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have hlim : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (δ / 4)
  let θ (n : ℕ) := r n / (r n + ‖x n - x 0‖)
  have hp (n : ℕ) : 0 < r n + ‖x n - x 0‖ := add_pos_of_pos_of_nonneg (hr n) (norm_nonneg _)
  have ht (n : ℕ) : 0 < θ n := div_pos (hr n) (hp n)
  have ht' (n : ℕ) : θ n ≤ 1 :=
    (div_le_one (hp n)).mpr (le_add_of_nonneg_right (norm_nonneg _))
  let y := fun n => x 0 + θ n • (x n - x 0)
  have hzero : y 0 = x 0 := by simp only [y, sub_self, smul_zero, add_zero]
  have hbound (n : ℕ) : ‖y n - x 0‖ ≤ r n := by
    change ‖x 0 + θ n • (x n - x 0) - x 0‖ ≤ r n
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht n).le]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hr n).le) (ht n).le).trans_eq
      (div_mul_cancel₀ _ (hp n).ne')
  refine ⟨y, ?_, hzero, ?_, ?_, differenceSpan_range_rescale x (fun n => (ht n).ne')⟩
  · rintro _ ⟨n, rfl⟩
    have hm := hc (hx (mem_range_self 0)) (hx (mem_range_self n))
      (sub_nonneg.mpr (ht' n)) (ht n).le (sub_add_cancel 1 (θ n))
    rw [sub_smul, one_smul] at hm
    unfold y
    rw [smul_sub, ← add_sub_assoc, add_sub_right_comm]
    exact hm
  · rw [hzero, tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hbound hlim
  · refine lt_of_le_of_lt (Metric.diam_le_of_subset_closedBall (x := x 0)
      (by positivity : 0 ≤ δ / 4) ?_) (by linarith)
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hbound n).trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)))

theorem exists_small_sequence_not_hasStar (hn : B.Nonempty) (hc : Convex ℝ B)
    (h : ¬ HasStar (differenceSpan B)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : ℕ → X, range y ⊆ B ∧ Tendsto y atTop (𝓝 (y 0)) ∧
      Metric.diam (range y) < δ ∧ ¬ HasStar (differenceSpan (range y)) := by
  obtain ⟨x, hx, hf⟩ := exists_sequence_not_hasStar hn h
  obtain ⟨y, hy, _, ht, hd, he⟩ := exists_small_sequence_same_differenceSpan hc hx hδ
  exact ⟨y, hy, ht, hd, by rw [he]; exact hf⟩

end Publication9.Revision20261222
