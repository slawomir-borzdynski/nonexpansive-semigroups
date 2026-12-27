module

public import Publication9.Revision20261222.RNPPermanence

/-! Krok 2 dowodu propozycji 5.2 (Main-2026-12-27.tex, wiersze 740–757) i zbiór, w którym
leżą pętle kroku 3. Zamiast C₊ (sum ∑aₙxₙ z aₙ > 0) bierzemy większy zbiór punktów y ∈ C,
które można przesunąć w C o mały odcinek w każdym kierunku z Z. Ma on własności C₊
używane w dowodzie. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Punkty y, dla których y + θz ∈ C przy każdym z ∈ Z i małych θ ≥ 0. -/
def movableCore (C : Set X) (Z : Submodule ℝ X) : Set X :=
  {y | ∀ z ∈ Z, ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ ∈ Icc (0 : ℝ) θ₀, y + θ • z ∈ C}

variable {C : Set X} {Z : Submodule ℝ X}

theorem movableCore_subset : movableCore C Z ⊆ C := fun y hy => by
  obtain ⟨θ₀, h0, h⟩ := hy 0 Z.zero_mem
  simpa using h 0 ⟨le_rfl, h0.le⟩

theorem convex_movableCore (hC : Convex ℝ C) : Convex ℝ (movableCore C Z) := by
  intro x hx y hy s t hs ht hst z hz
  obtain ⟨θ₁, h1, hx⟩ := hx z hz
  obtain ⟨θ₂, h2, hy⟩ := hy z hz
  refine ⟨min θ₁ θ₂, lt_min h1 h2, fun θ hθ => ?_⟩
  have h3 := hC (hx θ ⟨hθ.1, hθ.2.trans (min_le_left _ _)⟩)
    (hy θ ⟨hθ.1, hθ.2.trans (min_le_right _ _)⟩) hs ht hst
  have h4 : s • (x + θ • z) + t • (y + θ • z) = s • x + t • y + θ • z := by
    calc _ = s • x + t • y + (s + t) • θ • z := by module
      _ = _ := by rw [hst, one_smul]
  rwa [h4] at h3

/-- Małe przesunięcia w kierunkach z Z nie wyprowadzają poza ten zbiór (wiersz 762). -/
theorem exists_move_mem (hC : Convex ℝ C) {y z : X} (hy : y ∈ movableCore C Z) (hz : z ∈ Z) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ ∈ Icc (0 : ℝ) θ₀, y + θ • z ∈ movableCore C Z := by
  obtain ⟨θ₁, h1, hy1⟩ := hy z hz
  refine ⟨θ₁ / 2, half_pos h1, fun θ hθ z' hz' => ?_⟩
  obtain ⟨θ₂, h2, hy2⟩ := hy z' hz'
  refine ⟨θ₂ / 2, half_pos h2, fun θ' hθ' => ?_⟩
  have h3 := hC (hy1 (2 * θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    (hy2 (2 * θ') ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h4 : (1 / 2 : ℝ) • (y + (2 * θ) • z) + (1 / 2 : ℝ) • (y + (2 * θ') • z') =
      y + θ • z + θ' • z' := by module
  rwa [h4] at h3

/-- Suma ∑aₙxₙ z wagami nieujemnymi o sumie 1 leży w zbiorze domkniętym wypukłym. -/
theorem mem_of_hasSum_weights (hcl : IsClosed C) (hC : Convex ℝ C) {x : ℕ → X}
    (hx : ∀ n, x n ∈ C) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (h1 : HasSum a 1) {y : X}
    (hy : HasSum (fun n => a n • x n) y) : y ∈ C := by
  have ht : Tendsto (fun s : Finset ℕ => (1 - ∑ n ∈ s, a n) • x 0 + ∑ n ∈ s, a n • x n)
      atTop (𝓝 ((1 - 1 : ℝ) • x 0 + y)) :=
    ((tendsto_const_nhds.sub h1).smul_const _).add hy
  rw [sub_self, zero_smul, zero_add] at ht
  refine hcl.mem_of_tendsto ht (Eventually.of_forall fun s => ?_)
  have h2 : ∑ n ∈ s, a n ≤ 1 := sum_le_hasSum s (fun n _ => ha n) h1
  have h3 := hC.sum_mem (t := Finset.insertNone s)
    (w := fun o : Option ℕ => o.elim (1 - ∑ n ∈ s, a n) a) (z := fun o => o.elim (x 0) x)
    (by
      rintro (_ | n) _
      · exact sub_nonneg.mpr h2
      · exact ha n)
    (by rw [Finset.sum_insertNone]; exact sub_add_cancel _ _)
    (by
      rintro (_ | n) _
      · exact hx 0
      · exact hx n)
  rwa [Finset.sum_insertNone] at h3

/-- Punkt y = ∑2^{-(n+1)}xₙ można przesuwać w C w kierunkach z span{xₙ − x₀} (wiersze 760–762). -/
theorem movableCore_nonempty [CompleteSpace X] (hcl : IsClosed C) (hC : Convex ℝ C) {x : ℕ → X}
    (hx : ∀ n, x n ∈ C) (hb : ∃ M, ∀ n, ‖x n‖ ≤ M) :
    (movableCore C (Submodule.span ℝ (range fun n => x n - x 0))).Nonempty := by
  obtain ⟨M, hM⟩ := hb
  let a : ℕ → ℝ := fun n => (1 / 2) ^ (n + 1)
  have ha (n : ℕ) : 0 < a n := by positivity
  have h1 : HasSum a 1 := by
    have h := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 2 : ℝ)
    have h2 : (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 := by norm_num
    rw [h2] at h
    refine h.congr_fun fun n => ?_
    exact pow_succ' _ _
  have hs : Summable fun n => a n • x n := by
    refine Summable.of_norm_bounded (h1.summable.mul_right M) fun n => ?_
    rw [norm_smul, Real.norm_of_nonneg (ha n).le]
    exact mul_le_mul_of_nonneg_left (hM n) (ha n).le
  obtain ⟨y, hy⟩ := hs
  -- przesunięcie wagi θ z punktu x_k do punktu x_n
  have hswap (n k : ℕ) (θ : ℝ) (hθ : θ ∈ Icc 0 (a k)) : y + θ • (x n - x k) ∈ C := by
    have h2 : HasSum (fun i => a i + ((if i = n then θ else 0) - if i = k then θ else 0))
        (1 + (θ - θ)) :=
      h1.add ((hasSum_ite_eq n θ).sub (hasSum_ite_eq k θ))
    have h3 : HasSum (fun i => a i • x i + ((if i = n then θ • x n else 0) -
        if i = k then θ • x k else 0)) (y + (θ • x n - θ • x k)) :=
      hy.add ((hasSum_ite_eq n _).sub (hasSum_ite_eq k _))
    rw [sub_self, add_zero] at h2
    rw [smul_sub]
    refine mem_of_hasSum_weights hcl hC hx (fun i => ?_) h2 (h3.congr_fun fun i => ?_)
    · have h4 : (0 : ℝ) ≤ if i = n then θ else 0 := by split_ifs <;> [exact hθ.1; exact le_rfl]
      by_cases hk : i = k
      · subst hk
        rw [ite_eq_left (c := i = i) rfl]
        linarith [hθ.2]
      · rw [ite_eq_right (c := i = k) hk]
        linarith [(ha i).le]
    · have h5 (j : ℕ) : (if i = j then θ else 0) • x i = if i = j then θ • x j else 0 := by
        by_cases hj : i = j
        · subst hj
          rw [ite_eq_left (c := i = i) rfl, ite_eq_left (c := i = i) rfl]
        · rw [ite_eq_right (c := i = j) hj, ite_eq_right (c := i = j) hj, zero_smul]
      rw [add_smul, sub_smul, h5, h5]
  let W : Set X := {z | ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ ∈ Icc (0 : ℝ) θ₀, y + θ • z ∈ C}
  have hyC : y ∈ C := mem_of_hasSum_weights hcl hC hx (fun n => (ha n).le) h1 hy
  have hW0 : (0 : X) ∈ W := ⟨1, one_pos, fun θ _ => by rwa [smul_zero, add_zero]⟩
  have hWadd {z z' : X} (hz : z ∈ W) (hz' : z' ∈ W) : z + z' ∈ W := by
    obtain ⟨θ₁, h1, hz⟩ := hz
    obtain ⟨θ₂, h2, hz'⟩ := hz'
    refine ⟨min θ₁ θ₂ / 2, half_pos (lt_min h1 h2), fun θ hθ => ?_⟩
    have h3 := min_le_left θ₁ θ₂
    have h4 := min_le_right θ₁ θ₂
    have h5 := hC (hz (2 * θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      (hz' (2 * θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h6 : (1 / 2 : ℝ) • (y + (2 * θ) • z) + (1 / 2 : ℝ) • (y + (2 * θ) • z') =
        y + θ • (z + z') := by module
    rwa [h6] at h5
  have hWsmul {z : X} (hz : z ∈ W) {c : ℝ} (hc : 0 ≤ c) : c • z ∈ W := by
    obtain ⟨θ₁, h1, hz⟩ := hz
    refine ⟨θ₁ / (c + 1), by positivity, fun θ hθ => ?_⟩
    rw [smul_smul]
    refine hz _ ⟨mul_nonneg hθ.1 hc, ?_⟩
    have h2 : θ * (c + 1) ≤ θ₁ := (le_div_iff₀ (by positivity)).mp hθ.2
    nlinarith [hθ.1]
  refine ⟨y, fun z hz => ?_⟩
  suffices h : z ∈ W ∧ -z ∈ W from h.1
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨n, rfl⟩ := hz
    refine ⟨⟨a 0, ha 0, hswap n 0⟩, ⟨a n, ha n, fun θ hθ => ?_⟩⟩
    change y + θ • -(x n - x 0) ∈ C
    rw [neg_sub]
    exact hswap 0 n θ hθ
  | zero => rw [neg_zero]; exact ⟨hW0, hW0⟩
  | add z z' _ _ hz hz' =>
    rw [neg_add]
    exact ⟨hWadd hz.1 hz'.1, hWadd hz.2 hz'.2⟩
  | smul c z _ hz =>
    rcases le_total 0 c with hc | hc
    · rw [← smul_neg]
      exact ⟨hWsmul hz.1 hc, hWsmul hz.2 hc⟩
    · have h1 : c • z = (-c) • -z := by rw [neg_smul, smul_neg, neg_neg]
      refine ⟨h1 ▸ hWsmul hz.2 (neg_nonneg.mpr hc), ?_⟩
      rw [← neg_smul]
      exact hWsmul hz.1 (neg_nonneg.mpr hc)

end Publication9.Revision20261222
