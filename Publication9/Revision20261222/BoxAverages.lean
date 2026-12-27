module

public import Publication9.Revision20261222.AffineLinearPart

/-! Średnie po skończonej siatce w pudełku i ich przyrosty
(Main-2026-12-22.tex, wiersze 590–594 w przykładzie 4.11). -/

@[expose] public section
noncomputable section
open Set Function
open scoped Classical
namespace Publication9.Revision20261222

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {κ : Type} [Fintype κ] {N : ℕ}

/-- Średnia po siatce {0, …, N − 1}^κ. -/
def gridMean (κ : Type) [Fintype κ] (N : ℕ) : ((κ → Fin N) → Z) →ₗ[ℝ] Z :=
  (Fintype.card (κ → Fin N) : ℝ)⁻¹ • ∑ j, LinearMap.proj j

theorem gridMean_apply (f : (κ → Fin N) → Z) :
    gridMean κ N f = (Fintype.card (κ → Fin N) : ℝ)⁻¹ • ∑ j, f j := by
  simp [gridMean]

theorem gridMean_mem [NeZero N] {Q : Set Z} (hc : Convex ℝ Q) {f : (κ → Fin N) → Z}
    (hf : ∀ j, f j ∈ Q) : gridMean κ N f ∈ Q := by
  rw [gridMean_apply, Finset.smul_sum]
  refine hc.sum_mem (fun _ _ => by positivity) ?_ fun j _ => hf j
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀]
  exact_mod_cast Fintype.card_ne_zero

theorem norm_gridMean_le [NeZero N] {f : (κ → Fin N) → Z} {r : ℝ} (hf : ∀ j, ‖f j‖ ≤ r) :
    ‖gridMean κ N f‖ ≤ r :=
  mem_closedBall_zero_iff.mp (gridMean_mem (convex_closedBall 0 r) fun j =>
    mem_closedBall_zero_iff.mpr (hf j))

theorem gridMean_map {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (φ : Z →L[ℝ] Y)
    (f : (κ → Fin N) → Z) : φ (gridMean κ N f) = gridMean κ N fun j => φ (f j) := by
  rw [gridMean_apply, gridMean_apply, map_smul, map_sum]

/-- Uśrednienie najpierw po jednej współrzędnej nie zmienia średniej. -/
theorem gridMean_update [NeZero N] (k : κ) (f : (κ → Fin N) → Z) :
    gridMean κ N (fun j => (N : ℝ)⁻¹ • ∑ i, f (update j k i)) = gridMean κ N f := by
  have h : ∑ j : κ → Fin N, ∑ i, f (update j k i) = N • ∑ j, f j := by
    rw [← Fintype.sum_prod_type']
    have h1 : ∑ p : (κ → Fin N) × Fin N, f (update p.1 k p.2) =
        ∑ p : (κ → Fin N) × Fin N, f p.1 := by
      refine Fintype.sum_equiv
        (Involutive.toPerm (fun p : (κ → Fin N) × Fin N => (update p.1 k p.2, p.1 k)) ?_) _ _ ?_
      · intro p
        simp
      · intro p
        rfl
    rw [h1, Fintype.sum_prod_type, Finset.smul_sum]
    simp
  rw [gridMean_apply, gridMean_apply, ← Finset.smul_sum, h, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (NeZero.ne _)]

/-- Punkt siatki w pudełku [0, 1]^κ. -/
def gridPoint (j : κ → Fin N) : κ → ℝ := fun k => (j k : ℕ) / (N : ℝ)

omit [Fintype κ] in
theorem gridPoint_mem (j : κ → Fin N) (k : κ) : 0 ≤ gridPoint j k ∧ gridPoint j k ≤ 1 := by
  refine ⟨by unfold gridPoint; positivity, div_le_one_of_le₀ ?_ (Nat.cast_nonneg N)⟩
  exact_mod_cast (j k).2.le

/-- Punkt siatki, w którym współrzędna k ma wartość r. -/
def facePoint (j : κ → Fin N) (k : κ) (r : ℝ) : κ → ℝ := update (gridPoint j) k r

omit [Fintype κ] in
theorem facePoint_self (j : κ → Fin N) (k : κ) (r : ℝ) : facePoint j k r k = r :=
  update_self ..

omit [Fintype κ] in
theorem facePoint_ne (j : κ → Fin N) {k l : κ} (h : l ≠ k) (r : ℝ) :
    facePoint j k r l = gridPoint j l := update_of_ne h ..

/-- Średni przyrost V między dwiema przeciwległymi ścianami pudełka. -/
def gridIncrement (V : (κ → ℝ) → Z) (N : ℕ) (k : κ) : Z :=
  gridMean κ N fun j => V (facePoint j k 1) - V (facePoint j k 0)

omit [NormedSpace ℝ Z] in
/-- Przesunięcie średniej jednowymiarowej zmienia tylko końce (wiersz 592). -/
theorem sum_fin_shift (g : ℕ → Z) (N m : ℕ) :
    ∑ i : Fin N, (g (i + m) - g i) = ∑ i ∈ Finset.range m, (g (N + i) - g i) := by
  have h1 := Finset.sum_range_add g N m
  have h2 := Finset.sum_range_add g m N
  rw [add_comm m N, h1] at h2
  simp only [add_comm m] at h2
  rw [Fin.sum_univ_eq_sum_range (fun i => g (i + m) - g i), Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add, add_comm, ← h2, add_comm]

variable {V : (κ → ℝ) → Z} {b : κ → ℝ}

/-- Przesunięcie o τ = m/N w jednym kierunku: przyrost średniej różni się od
τ razy średni przyrost między ścianami o wielkość drugiego rzędu. -/
theorem gridMean_shift_single [NeZero N] (hb : ∀ k, 0 ≤ b k)
    (hV : ∀ t u : κ → ℝ, (∀ k, 0 ≤ t k ∧ t k ≤ 2) → (∀ k, 0 ≤ u k ∧ u k ≤ 2) →
      ‖V t - V u‖ ≤ ∑ k, |t k - u k| * b k)
    {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k ∧ w k ≤ 1) {k : κ} (hk : w k = 0) {m : ℕ} (hm : m ≤ N) :
    ‖gridMean κ N (fun j => V (gridPoint j + (w + Pi.single k ((m : ℝ) / N))) -
        V (gridPoint j + w)) - ((m : ℝ) / N) • gridIncrement V N k‖ ≤
      ((m : ℝ) / N) * (2 * ∑ l, (w + Pi.single k ((m : ℝ) / N) : κ → ℝ) l * b l) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hmN : (m : ℝ) / N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm) hN.le
  set R := ∑ l, (w + Pi.single k ((m : ℝ) / N) : κ → ℝ) l * b l with hR
  let f (j : κ → Fin N) : Z :=
    V (gridPoint j + (w + Pi.single k ((m : ℝ) / N))) - V (gridPoint j + w)
  let G (j : κ → Fin N) (n : ℕ) : Z := V (update (gridPoint j + w) k ((n : ℝ) / N))
  let D (j : κ → Fin N) : Z := V (update (gridPoint j) k 1) - V (update (gridPoint j) k 0)
  have hf (j : κ → Fin N) (i : Fin N) : f (update j k i) = G j (i + m) - G j i := by
    simp only [f, G]
    congr 2
    · funext l
      by_cases hl : l = k
      · subst hl
        simp [gridPoint, hk, add_div]
      · simp [gridPoint, hl]
    · funext l
      by_cases hl : l = k
      · subst hl
        simp [gridPoint, hk]
      · simp [gridPoint, hl]
  have hmean : gridMean κ N f = gridMean κ N fun j =>
      (N : ℝ)⁻¹ • ∑ i ∈ Finset.range m, (G j (N + i) - G j i) := by
    rw [← gridMean_update k f]
    congr 1
    funext j
    simp only [hf]
    rw [sum_fin_shift]
  have hD : ((m : ℝ) / N) • gridIncrement V N k = gridMean κ N fun j =>
      (N : ℝ)⁻¹ • ∑ _i ∈ Finset.range m, D j := by
    rw [gridIncrement, ← map_smul]
    congr 1
    funext j
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      ← div_eq_inv_mul]
    rfl
  have hstep (j : κ → Fin N) (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) (i : ℕ) (hi : i < m) :
      ‖V (update (gridPoint j + w) k (r + (i : ℝ) / N)) - V (update (gridPoint j) k r)‖ ≤ R := by
    have hi0 : 0 ≤ (i : ℝ) / N := by positivity
    have hi1 : (i : ℝ) / N ≤ (m : ℝ) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast hi.le) hN.le
    refine (hV _ _ (fun l => ?_) fun l => ?_).trans
      (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right ?_ (hb l))
    · have h1 := gridPoint_mem j l
      by_cases hl : l = k
      · subst hl
        rw [update_self]
        exact ⟨by linarith, by linarith⟩
      · rw [update_of_ne hl, Pi.add_apply]
        exact ⟨by linarith [hw l], by linarith [hw l]⟩
    · have h1 := gridPoint_mem j l
      by_cases hl : l = k
      · subst hl
        rw [update_self]
        exact ⟨by linarith, by linarith⟩
      · rw [update_of_ne hl]
        exact ⟨by linarith, by linarith⟩
    · by_cases hl : l = k
      · subst hl
        rw [update_self, update_self, Pi.add_apply, Pi.single_eq_same, hk, zero_add,
          add_sub_cancel_left, abs_of_nonneg hi0]
        exact hi1
      · rw [update_of_ne hl, update_of_ne hl, Pi.add_apply, Pi.add_apply,
          Pi.single_eq_of_ne hl, add_zero, add_sub_cancel_left, abs_of_nonneg (hw l).1]
  change ‖gridMean κ N f - _‖ ≤ _
  rw [hmean, hD, ← map_sub]
  refine norm_gridMean_le fun j => ?_
  rw [Pi.sub_apply, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hN.le), div_eq_inv_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN.le)
  refine (norm_sum_le_of_le (Finset.range m) (n := fun _ => 2 * R) (fun i hi => ?_)).trans_eq ?_
  · have hi := Finset.mem_range.mp hi
    have h1 := hstep j 1 ⟨zero_le_one, le_rfl⟩ i hi
    have h2 := hstep j 0 ⟨le_rfl, zero_le_one⟩ i hi
    have h3 : G j (N + i) = V (update (gridPoint j + w) k (1 + (i : ℝ) / N)) := by
      simp only [G]
      rw [Nat.cast_add, add_div, div_self hN.ne']
    have h4 : G j i = V (update (gridPoint j + w) k (0 + (i : ℝ) / N)) := by
      rw [zero_add]
    rw [h3, h4]
    simp only [D]
    rw [sub_sub_sub_comm, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Przesunięcie średniej o wektor τ siatki (wiersze 591–594). -/
theorem gridMean_shift [NeZero N] (hb : ∀ k, 0 ≤ b k)
    (hV : ∀ t u : κ → ℝ, (∀ k, 0 ≤ t k ∧ t k ≤ 2) → (∀ k, 0 ≤ u k ∧ u k ≤ 2) →
      ‖V t - V u‖ ≤ ∑ k, |t k - u k| * b k)
    {m : κ → ℕ} (hm : ∀ k, m k ≤ N) {τ : κ → ℝ} (hτ : ∀ k, τ k = (m k : ℝ) / N) :
    ‖gridMean κ N (fun j => V (gridPoint j + τ) - V (gridPoint j)) -
        ∑ k, τ k • gridIncrement V N k‖ ≤ (∑ k, τ k) * (2 * ∑ l, τ l * b l) := by
  have h0 (k) : 0 ≤ τ k := by rw [hτ]; positivity
  have h1 (k) : τ k ≤ 1 := by
    rw [hτ]
    exact div_le_one_of_le₀ (by exact_mod_cast hm k) (Nat.cast_nonneg N)
  let w (s : Finset κ) : κ → ℝ := ∑ k ∈ s, Pi.single k (τ k)
  have hws (s) (l) : w s l = if l ∈ s then τ l else 0 := by
    simp only [w, Finset.sum_apply]
    exact Finset.sum_pi_single l τ s
  have hw0 (s) (l) : 0 ≤ w s l ∧ w s l ≤ τ l := by
    rw [hws]
    split_ifs
    · exact ⟨h0 l, le_rfl⟩
    · exact ⟨le_rfl, h0 l⟩
  have key (s : Finset κ) : ‖gridMean κ N (fun j => V (gridPoint j + w s) - V (gridPoint j)) -
      ∑ k ∈ s, τ k • gridIncrement V N k‖ ≤ (∑ k ∈ s, τ k) * (2 * ∑ l, τ l * b l) := by
    induction s using Finset.induction_on with
    | empty =>
      have : w ∅ = 0 := Finset.sum_empty
      simp only [this, add_zero, sub_self, Finset.sum_empty, zero_mul]
      have : (fun _ : κ → Fin N => (0 : Z)) = 0 := rfl
      rw [this, map_zero, sub_zero, norm_zero]
    | insert k s hks ih =>
      have hwi : w (insert k s) = w s + Pi.single k (τ k) := by
        simp only [w]
        rw [Finset.sum_insert hks, add_comm]
      have h2 := gridMean_shift_single hb hV (w := w s)
        (fun l => ⟨(hw0 s l).1, (hw0 s l).2.trans (h1 l)⟩) (k := k)
        ((hws s k).trans (ite_eq_right hks)) (hm k)
      rw [← hτ k, ← hwi] at h2
      have h3 : ∑ l, w (insert k s) l * b l ≤ ∑ l, τ l * b l :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hw0 _ l).2 (hb l)
      have h4 := h2.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h3 zero_le_two) (h0 k))
      rw [Finset.sum_insert hks, Finset.sum_insert hks, add_mul]
      refine (le_of_eq ?_).trans ((norm_add_le _ _).trans (add_le_add h4 ih))
      congr 1
      have h5 : (fun j : κ → Fin N => V (gridPoint j + w (insert k s)) - V (gridPoint j)) =
          (fun j => V (gridPoint j + w (insert k s)) - V (gridPoint j + w s)) +
          fun j => V (gridPoint j + w s) - V (gridPoint j) := by
        funext j
        simp
      rw [h5, map_add]
      abel
  have hu : w Finset.univ = τ := funext fun l => (hws _ l).trans (ite_eq_left (Finset.mem_univ l))
  have := key Finset.univ
  rwa [hu] at this

/-- Oszacowanie kombinacji średnich przyrostów, w której nierozszerzalność V daje wyraz
pierwszego rzędu p. -/
theorem norm_sum_gridIncrement_le [NeZero N] (hb : ∀ k, 0 ≤ b k)
    (hV : ∀ t u : κ → ℝ, (∀ k, 0 ≤ t k ∧ t k ≤ 2) → (∀ k, 0 ≤ u k ∧ u k ≤ 2) →
      ‖V t - V u‖ ≤ ∑ k, |t k - u k| * b k)
    {m m' : κ → ℕ} (hm : ∀ k, m k ≤ N) (hm' : ∀ k, m' k ≤ N) {τ τ' : κ → ℝ}
    (hτ : ∀ k, τ k = (m k : ℝ) / N) (hτ' : ∀ k, τ' k = (m' k : ℝ) / N) {p : ℝ}
    (hp : ∀ j : κ → Fin N, ‖V (gridPoint j + τ) - V (gridPoint j + τ')‖ ≤ p) :
    ‖∑ k, (τ k - τ' k) • gridIncrement V N k‖ ≤
      p + (∑ k, τ k) * (2 * ∑ l, τ l * b l) + (∑ k, τ' k) * (2 * ∑ l, τ' l * b l) := by
  have h1 := gridMean_shift hb hV hm hτ
  have h2 := gridMean_shift hb hV hm' hτ'
  have h3 := norm_gridMean_le hp
  have h4 : ∑ k, (τ k - τ' k) • gridIncrement V N k =
      gridMean κ N (fun j => V (gridPoint j + τ) - V (gridPoint j + τ')) -
      (gridMean κ N (fun j => V (gridPoint j + τ) - V (gridPoint j)) -
        ∑ k, τ k • gridIncrement V N k) +
      (gridMean κ N (fun j => V (gridPoint j + τ') - V (gridPoint j)) -
        ∑ k, τ' k • gridIncrement V N k) := by
    have h5 : (fun j : κ → Fin N => V (gridPoint j + τ) - V (gridPoint j + τ')) =
        (fun j => V (gridPoint j + τ) - V (gridPoint j)) -
        fun j => V (gridPoint j + τ') - V (gridPoint j) := by
      funext j
      simp
    rw [h5, map_sub]
    simp only [sub_smul, Finset.sum_sub_distrib]
    abel
  rw [h4]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h3 h1)) h2)

end Publication9.Revision20261222
