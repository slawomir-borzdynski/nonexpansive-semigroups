module

public import Publication9.Revision20261222.BoxAverages
public import Publication9.Revision20261222.NullSimplex
public import Publication9.Revision20261222.StarEmbeddings
public import Publication9.WeakCurveLimits

/-! Linearyzacja odwzorowania nierozszerzającego na pudełku przez słabe granice
średnich przyrostów (Main-2026-12-22.tex, wiersze 588–594 w przykładzie 4.11, część ogólna). -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace Publication9.Revision20261222

variable {X Z κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : κ → X} {a : κ → ℝ} {S : Set X} {U : X → Z} {Q : Set Z}

/-- Punkt pudełka o współrzędnych t_k a_k. -/
def boxPoint (e : κ → X) (a : κ → ℝ) (F : Finset κ) (t : F → ℝ) : X :=
  ∑ k : F, (t k * a k) • e k

theorem boxPoint_sub (F : Finset κ) (t u : F → ℝ) :
    boxPoint e a F t - boxPoint e a F u = ∑ k : F, ((t k - u k) * a k) • e k := by
  simp only [boxPoint, ← Finset.sum_sub_distrib, sub_mul, sub_smul]

/-- Ułamek ⌊uN⌋/N. -/
def gridFloor (N : ℕ) (u : ℝ) : ℝ := (⌊u * N⌋₊ : ℝ) / N

theorem tendsto_gridFloor {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun N : ℕ => gridFloor N u) atTop (𝓝 u) :=
  (tendsto_nat_floor_mul_div_atTop hu).comp tendsto_natCast_atTop_atTop

theorem gridFloor_zero (N : ℕ) : gridFloor N 0 = 0 := by simp [gridFloor]

theorem floor_mul_le {N : ℕ} {u : ℝ} (hu : u ≤ 1) : ⌊u * N⌋₊ ≤ N :=
  Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg N) hu)

/-- Średnie przyrosty na pudełku o skończenie wielu współrzędnych (wiersze 590–594). -/
theorem exists_grid_differences (ha : ∀ k, 0 < a k)
    (hS : ∀ (F : Finset κ) (t : F → ℝ), (∀ k, 0 ≤ t k ∧ t k ≤ 2) → boxPoint e a F t ∈ S)
    (hU : ∀ x ∈ S, ∀ y ∈ S, ‖U x - U y‖ ≤ ‖x - y‖) (hc : Convex ℝ Q) (hm : MapsTo U S Q)
    (F : Finset κ) (N : ℕ) [NeZero N] :
    ∃ p q : κ → Z, (∀ k, p k ∈ Q) ∧ (∀ k, q k ∈ Q) ∧
      (∀ (φ : StrongDual ℝ Z) (ψ : StrongDual ℝ X),
        (∀ x ∈ S, ∀ y ∈ S, φ (U x - U y) = ψ (x - y)) →
        ∀ k ∈ F, φ (p k - q k) = a k * ψ (e k)) ∧
      ∀ (F₀ : Finset κ), F₀ ⊆ F → ∀ u u' : κ → ℝ, (∀ k, u k ≤ 1) → (∀ k, u' k ≤ 1) →
        (∀ k ∉ F₀, u k = 0) → (∀ k ∉ F₀, u' k = 0) →
        ‖∑ k ∈ F₀, (gridFloor N (u k) - gridFloor N (u' k)) • (p k - q k)‖ ≤
          ‖∑ k ∈ F₀, ((gridFloor N (u k) - gridFloor N (u' k)) * a k) • e k‖ +
          (∑ k ∈ F₀, gridFloor N (u k)) * (2 * ∑ k ∈ F₀, gridFloor N (u k) * (a k * ‖e k‖)) +
          (∑ k ∈ F₀, gridFloor N (u' k)) *
            (2 * ∑ k ∈ F₀, gridFloor N (u' k) * (a k * ‖e k‖)) := by
  let V (t : F → ℝ) : Z := U (boxPoint e a F t)
  have hb (k : F) : 0 ≤ a k * ‖e k‖ := mul_nonneg (ha k).le (norm_nonneg _)
  have hV1 (t u : F → ℝ) (ht : ∀ k, 0 ≤ t k ∧ t k ≤ 2) (hu : ∀ k, 0 ≤ u k ∧ u k ≤ 2) :
      ‖V t - V u‖ ≤ ‖∑ k : F, ((t k - u k) * a k) • e k‖ :=
    (hU _ (hS F t ht) _ (hS F u hu)).trans_eq (by rw [boxPoint_sub])
  have hV (t u : F → ℝ) (ht : ∀ k, 0 ≤ t k ∧ t k ≤ 2) (hu : ∀ k, 0 ≤ u k ∧ u k ≤ 2) :
      ‖V t - V u‖ ≤ ∑ k : F, |t k - u k| * (a k * ‖e k‖) := by
    refine (hV1 t u ht hu).trans (norm_sum_le_of_le _ fun k _ => ?_)
    rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (ha k).le, mul_assoc]
  have hup (j : F → Fin N) (k : F) (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) (l : F) :
      0 ≤ facePoint j k r l ∧ facePoint j k r l ≤ 2 := by
    by_cases hl : l = k
    · subst hl
      rw [facePoint_self]
      exact ⟨hr.1, hr.2.trans one_le_two⟩
    · rw [facePoint_ne j hl]
      exact ⟨(gridPoint_mem j l).1, (gridPoint_mem j l).2.trans one_le_two⟩
  have hU0 : U (boxPoint e a F 0) ∈ Q := hm (hS F 0 fun k => ⟨le_rfl, zero_le_two⟩)
  let m (r : ℝ) (k : κ) : Z := if h : k ∈ F then
    gridMean F N (fun j => V (facePoint j ⟨k, h⟩ r)) else U (boxPoint e a F 0)
  have hmQ (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) (k : κ) : m r k ∈ Q := by
    simp only [m]
    split_ifs with h
    · exact gridMean_mem hc fun j => hm (hS F _ (hup j _ r hr))
    · exact hU0
  have hpq (k : F) : m 1 k - m 0 k = gridIncrement V N k := by
    simp only [m, dite_eq_left k.2, gridIncrement]
    rw [← map_sub]
    rfl
  refine ⟨m 1, m 0, hmQ 1 ⟨zero_le_one, le_rfl⟩, hmQ 0 ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · intro φ ψ h k hk
    rw [hpq ⟨k, hk⟩, gridIncrement, gridMean_map]
    have h1 (j : F → Fin N) : φ (V (facePoint j ⟨k, hk⟩ 1) -
        V (facePoint j ⟨k, hk⟩ 0)) = a k * ψ (e k) := by
      rw [h _ (hS F _ (hup j _ 1 ⟨zero_le_one, le_rfl⟩)) _
        (hS F _ (hup j _ 0 ⟨le_rfl, zero_le_one⟩)), boxPoint_sub,
        Finset.sum_eq_single (⟨k, hk⟩ : F)]
      · rw [facePoint_self, facePoint_self, sub_zero, one_mul, map_smul, smul_eq_mul]
      · intro l _ hl
        rw [facePoint_ne j hl, facePoint_ne j hl, sub_self, zero_mul, zero_smul]
      · exact fun h => absurd (Finset.mem_univ _) h
    simp only [h1]
    exact mem_singleton_iff.mp (gridMean_mem (convex_singleton _) fun _ => mem_singleton _)
  · intro F₀ hF u u' hu hu' h0 h0'
    have hs {G : Type} [AddCommMonoid G] (f : κ → G) (hf : ∀ k ∉ F₀, f k = 0) :
        ∑ k ∈ F₀, f k = ∑ k : F, f k := by
      rw [Finset.sum_coe_sort F f]
      exact Finset.sum_subset hF fun k _ hk => hf k hk
    have hg (k) (hk : k ∉ F₀) : gridFloor N (u k) = 0 := by rw [h0 k hk, gridFloor_zero]
    have hg' (k) (hk : k ∉ F₀) : gridFloor N (u' k) = 0 := by rw [h0' k hk, gridFloor_zero]
    rw [hs _ fun k hk => by rw [hg k hk, hg' k hk, sub_self, zero_smul],
      hs _ fun k hk => by rw [hg k hk, hg' k hk, sub_self, zero_mul, zero_smul],
      hs _ hg, hs _ hg', hs _ fun k hk => by rw [hg k hk, zero_mul],
      hs _ fun k hk => by rw [hg' k hk, zero_mul]]
    simp only [hpq]
    have hr (v : κ → ℝ) (hv : ∀ k, v k ≤ 1) (j : F → Fin N) (k : F) :
        0 ≤ (gridPoint j + fun k : F => gridFloor N (v k)) k ∧
          (gridPoint j + fun k : F => gridFloor N (v k)) k ≤ 2 := by
      have h1 := gridPoint_mem j k
      have h2 : 0 ≤ gridFloor N (v k) := by unfold gridFloor; positivity
      have h3 : gridFloor N (v k) ≤ 1 := div_le_one_of_le₀
        (by exact_mod_cast floor_mul_le (hv k)) (Nat.cast_nonneg N)
      rw [Pi.add_apply]
      exact ⟨by linarith, by linarith⟩
    refine norm_sum_gridIncrement_le (V := V) hb hV (m := fun k => ⌊u k * N⌋₊)
      (m' := fun k => ⌊u' k * N⌋₊) (fun k => floor_mul_le (hu k)) (fun k => floor_mul_le (hu' k))
      (τ := fun k => gridFloor N (u k)) (τ' := fun k => gridFloor N (u' k))
      (fun _ => rfl) (fun _ => rfl) fun j => ?_
    refine (hV1 _ _ (hr u hu j) (hr u' hu' j)).trans_eq ?_
    simp only [Pi.add_apply, add_sub_add_left_eq_sub]

/-- Linearyzacja U na pudełku: wektory z_k są słabymi granicami średnich przyrostów,
a e_k ↦ z_k jest operatorem o normie co najwyżej jeden (wiersze 590–594). -/
theorem exists_box_linearization (ha : ∀ k, 0 < a k)
    (hS : ∀ (F : Finset κ) (t : F → ℝ), (∀ k, 0 ≤ t k ∧ t k ≤ 2) → boxPoint e a F t ∈ S)
    (hU : ∀ x ∈ S, ∀ y ∈ S, ‖U x - U y‖ ≤ ‖x - y‖) (hc : Convex ℝ Q) (hw : WeaklyCompact Q)
    (hm : MapsTo U S Q) :
    ∃ p q : κ → Z, (∀ k, p k ∈ Q) ∧ (∀ k, q k ∈ Q) ∧
      (∀ (φ : StrongDual ℝ Z) (ψ : StrongDual ℝ X),
        (∀ x ∈ S, ∀ y ∈ S, φ (U x - U y) = ψ (x - y)) →
        ∀ k, φ ((a k)⁻¹ • (p k - q k)) = ψ (e k)) ∧
      ∀ (F₀ : Finset κ) (c : κ → ℝ),
        ‖∑ k ∈ F₀, c k • (a k)⁻¹ • (p k - q k)‖ ≤ ‖∑ k ∈ F₀, c k • e k‖ := by
  choose P R hP hR hφ hle using fun i : Finset κ × ℕ =>
    exists_grid_differences (e := e) ha hS hU hc hm i.1 (i.2 + 1)
  obtain ⟨ω, hω⟩ := Ultrafilter.exists_le (atTop : Filter (Finset κ × ℕ))
  choose p hp hpw using fun k => hw.exists_weak_ultrafilter_limit _ (fun i => hP i k) ω
  choose q hq hqw using fun k => hw.exists_weak_ultrafilter_limit _ (fun i => hR i k) ω
  have hpl (k) (φ : StrongDual ℝ Z) := weakTendsto_dual (hpw k) φ
  have hql (k) (φ : StrongDual ℝ Z) := weakTendsto_dual (hqw k) φ
  have hF (F₀ : Finset κ) : ∀ᶠ i : Finset κ × ℕ in ω, F₀ ⊆ i.1 := by
    refine hω ?_
    rw [← prod_atTop_atTop_eq]
    exact (eventually_ge_atTop F₀).prod_inl _
  have hN : Tendsto (fun i : Finset κ × ℕ => i.2 + 1) ω atTop := by
    refine Tendsto.mono_left ?_ hω
    rw [← prod_atTop_atTop_eq]
    exact (tendsto_add_atTop_nat 1).comp tendsto_snd
  refine ⟨p, q, hp, hq, fun φ ψ h k => ?_, fun F₀ c => ?_⟩
  · have h1 : Tendsto (fun i => φ (P i k - R i k)) ω (𝓝 (φ (p k - q k))) := by
      simp only [map_sub]
      exact (hpl k φ).sub (hql k φ)
    have h2 : φ (p k - q k) = a k * ψ (e k) := by
      refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
      filter_upwards [hF {k}] with i hi
      exact (hφ i φ ψ h k (hi (Finset.mem_singleton_self k))).symm
    rw [map_smul, h2, smul_eq_mul, inv_mul_cancel_left₀ (ha k).ne']
  · -- Krok dla małego s: oszacowanie z błędem rzędu s².
    let A := ∑ k ∈ F₀, |c k| / a k
    let B := ∑ k ∈ F₀, |c k| / a k * (a k * ‖e k‖)
    have hv (k) : 0 ≤ |c k| / a k := div_nonneg (abs_nonneg _) (ha k).le
    have hA : 0 ≤ A := Finset.sum_nonneg fun k _ => hv k
    have hB : 0 ≤ B := Finset.sum_nonneg fun k _ =>
      mul_nonneg (hv k) (mul_nonneg (ha k).le (norm_nonneg _))
    have key (s : ℝ) (hs : 0 < s) (hsA : s * A ≤ 1) :
        s * ‖∑ k ∈ F₀, c k • (a k)⁻¹ • (p k - q k)‖ ≤
          s * ‖∑ k ∈ F₀, c k • e k‖ + s * (s * (4 * A * B)) := by
      let u (c : κ → ℝ) (k : κ) : ℝ := if k ∈ F₀ then s * max (c k) 0 / a k else 0
      have hvA (k) (hk : k ∈ F₀) : |c k| / a k ≤ A :=
        Finset.single_le_sum (f := fun k => |c k| / a k) (fun k _ => hv k) hk
      have hu (d : κ → ℝ) (hd : ∀ k, |d k| = |c k|) (k) : 0 ≤ u d k ∧ u d k ≤ 1 ∧
          (k ∈ F₀ → u d k ≤ s * (|c k| / a k)) := by
        simp only [u]
        split_ifs with hk
        · have h1 : max (d k) 0 ≤ |c k| := by
            rw [← hd k]
            exact max_le (le_abs_self _) (abs_nonneg _)
          have h2 : s * max (d k) 0 / a k ≤ s * (|c k| / a k) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (ha k).le) hs.le
          refine ⟨div_nonneg (mul_nonneg hs.le (le_max_right _ _)) (ha k).le, h2.trans ?_,
            fun _ => h2⟩
          exact (mul_le_mul_of_nonneg_left (hvA k hk) hs.le).trans hsA
        · exact ⟨le_rfl, zero_le_one, fun h => absurd h hk⟩
      let d (k : κ) : ℝ := -c k
      have h1 := hu c fun _ => rfl
      have h2 := hu d fun k => abs_neg (c k)
      have h3 (k) (hk : k ∈ F₀) : u c k - u d k = s * (c k * (a k)⁻¹) := by
        simp only [u, d, ite_eq_left hk]
        rw [← sub_div, ← mul_sub, max_zero_sub_max_neg_zero_eq_self, div_eq_mul_inv, mul_assoc]
      have hg (d : κ → ℝ) (hd : ∀ k, 0 ≤ d k) (k) :
          Tendsto (fun i : Finset κ × ℕ => gridFloor (i.2 + 1) (d k)) ω (𝓝 (d k)) :=
        (tendsto_gridFloor (hd k)).comp hN
      have g1 := hg (u c) fun k => (h1 k).1
      have g2 := hg (u d) fun k => (h2 k).1
      let E (x y : κ → ℝ) : ℝ := ‖∑ k ∈ F₀, ((x k - y k) * a k) • e k‖ +
        (∑ k ∈ F₀, x k) * (2 * ∑ k ∈ F₀, x k * (a k * ‖e k‖)) +
        (∑ k ∈ F₀, y k) * (2 * ∑ k ∈ F₀, y k * (a k * ‖e k‖))
      have hE : Tendsto (fun i : Finset κ × ℕ => E (fun k => gridFloor (i.2 + 1) (u c k))
          fun k => gridFloor (i.2 + 1) (u d k)) ω (𝓝 (E (u c) (u d))) := by
        have hsum (x : κ → ℝ) (hx : ∀ k, Tendsto
            (fun i : Finset κ × ℕ => gridFloor (i.2 + 1) (x k)) ω (𝓝 (x k))) :=
          (tendsto_finsetSum F₀ fun k _ => hx k).mul
            ((tendsto_finsetSum F₀ fun k _ => (hx k).mul_const (a k * ‖e k‖)).const_mul 2)
        exact ((tendsto_finsetSum F₀ fun k _ =>
          (((g1 k).sub (g2 k)).mul_const (a k)).smul_const (e k)).norm.add
            (hsum _ g1)).add (hsum _ g2)
      have hE0 : 0 ≤ E (u c) (u d) := by
        have hsum (x : κ → ℝ) (hx : ∀ k, 0 ≤ x k) :
            0 ≤ (∑ k ∈ F₀, x k) * (2 * ∑ k ∈ F₀, x k * (a k * ‖e k‖)) :=
          mul_nonneg (Finset.sum_nonneg fun k _ => hx k) (mul_nonneg zero_le_two
            (Finset.sum_nonneg fun k _ => mul_nonneg (hx k)
              (mul_nonneg (ha k).le (norm_nonneg _))))
        exact add_nonneg (add_nonneg (norm_nonneg _) (hsum _ fun k => (h1 k).1))
          (hsum _ fun k => (h2 k).1)
      have hx : ‖∑ k ∈ F₀, (u c k - u d k) • (p k - q k)‖ ≤ E (u c) (u d) := by
        refine NormedSpace.norm_le_dual_bound ℝ _ hE0 fun φ => ?_
        have h4 : Tendsto (fun i => φ (∑ k ∈ F₀, (gridFloor (i.2 + 1) (u c k) -
            gridFloor (i.2 + 1) (u d k)) • (P i k - R i k))) ω
            (𝓝 (φ (∑ k ∈ F₀, (u c k - u d k) • (p k - q k)))) := by
          simp only [map_sum, map_smul, map_sub, smul_eq_mul]
          exact tendsto_finsetSum F₀ fun k _ =>
            ((g1 k).sub (g2 k)).mul ((hpl k φ).sub (hql k φ))
        refine le_of_tendsto_of_tendsto h4.norm (hE.mul_const ‖φ‖) ?_
        filter_upwards [hF F₀] with i hi
        refine (φ.le_opNorm _).trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hle i F₀ hi (u c) (u d) (fun k => (h1 k).2.1)
          (fun k => (h2 k).2.1) (fun k hk => ite_eq_right hk) fun k hk => ite_eq_right hk)
          (norm_nonneg φ)
      have h5 : ∑ k ∈ F₀, (u c k - u d k) • (p k - q k) =
          s • ∑ k ∈ F₀, c k • (a k)⁻¹ • (p k - q k) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun k hk => by rw [h3 k hk, mul_smul, mul_smul]
      have h6 : ∑ k ∈ F₀, ((u c k - u d k) * a k) • e k = s • ∑ k ∈ F₀, c k • e k := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun k hk => by
          rw [h3 k hk, mul_assoc, mul_assoc, inv_mul_cancel₀ (ha k).ne', mul_one, mul_smul]
      have h7 (x : κ → ℝ) (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1 ∧
          (k ∈ F₀ → x k ≤ s * (|c k| / a k))) :
          (∑ k ∈ F₀, x k) * (2 * ∑ k ∈ F₀, x k * (a k * ‖e k‖)) ≤ s * A * (2 * (s * B)) := by
        have hb (k) : 0 ≤ a k * ‖e k‖ := mul_nonneg (ha k).le (norm_nonneg _)
        have h8 : ∑ k ∈ F₀, x k ≤ s * A := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun k hk => (hx k).2.2 hk
        have h9 : ∑ k ∈ F₀, x k * (a k * ‖e k‖) ≤ s * B := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk => ?_
          rw [← mul_assoc s]
          exact mul_le_mul_of_nonneg_right ((hx k).2.2 hk) (hb k)
        exact mul_le_mul h8 (mul_le_mul_of_nonneg_left h9 zero_le_two)
          (mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ => mul_nonneg (hx k).1 (hb k)))
          (mul_nonneg hs.le hA)
      have h8 := h7 _ h1
      have h9 := h7 _ h2
      simp only [E] at hx
      rw [h5, h6, norm_smul, norm_smul, Real.norm_of_nonneg hs.le] at hx
      linarith
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let s := min (1 / (A + 1)) (ε / (4 * A * B + 1))
    have hAB : 0 ≤ 4 * A * B := by positivity
    have hs : 0 < s := lt_min (by positivity) (by positivity)
    have h1 : s * A ≤ 1 := by
      have := (le_div_iff₀ (by positivity)).mp (min_le_left _ _ : s ≤ 1 / (A + 1))
      nlinarith
    have h2 : s * (4 * A * B) ≤ ε := by
      have := (le_div_iff₀ (by positivity)).mp (min_le_right _ _ : s ≤ ε / (4 * A * B + 1))
      nlinarith
    have h3 := key s hs h1
    rw [← mul_add] at h3
    exact (le_of_mul_le_mul_left h3 hs).trans (by linarith)

theorem HasStar.of_le {E F : Submodule ℝ X} (hF : HasStar F) (h : E ≤ F) : HasStar E :=
  hasStar_of_embedding hF (E.subtypeL.codRestrict F fun v => h v.2)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => (one_mul _).ge)
    zero_lt_one fun _ => (one_mul _).ge

/-- Jeżeli Λ odwraca U na pudełku, to przestrzeń rozpięta przez e_k zanurza się izomorficznie
w dziedzinę Λ i dziedziczy z niej (*) (wiersze 593–594). -/
theorem hasStar_of_box_lift [CompleteSpace X] [CompleteSpace Z] (ha : ∀ k, 0 < a k)
    (hS : ∀ (F : Finset κ) (t : F → ℝ), (∀ k, 0 ≤ t k ∧ t k ≤ 2) → boxPoint e a F t ∈ S)
    (hU : ∀ x ∈ S, ∀ y ∈ S, ‖U x - U y‖ ≤ ‖x - y‖) (hc : Convex ℝ Q) (hw : WeaklyCompact Q)
    (hm : MapsTo U S Q) {G : Submodule ℝ Z} (hGc : IsClosed (G : Set Z)) (hG : HasStar G)
    (hQG : ∀ x ∈ Q, ∀ y ∈ Q, x - y ∈ G) (L : G →L[ℝ] X)
    (hL : ∀ x (hx : x ∈ S) y (hy : y ∈ S), L ⟨U x - U y, hQG _ (hm hx) _ (hm hy)⟩ = x - y) :
    HasStar (Submodule.span ℝ (range e)).topologicalClosure := by
  obtain ⟨p, q, hp, hq, hφ, hle⟩ := exists_box_linearization ha hS hU hc hw hm
  let z (k : κ) : G := ⟨(a k)⁻¹ • (p k - q k), G.smul_mem _ (hQG _ (hp k) _ (hq k))⟩
  have hz (k : κ) : L (z k) = e k := by
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun ψ => ?_
    obtain ⟨φ, hext, -⟩ := exists_extension_norm_eq G (ψ.comp L)
    have h1 := hφ φ ψ (fun x hx y hy => ?_) k
    · exact (hext (z k)).symm.trans h1
    · exact (hext ⟨U x - U y, hQG _ (hm hx) _ (hm hy)⟩).trans (congrArg ψ (hL x hx y hy))
  let M : Submodule ℝ G := (Submodule.span ℝ (range z)).topologicalClosure
  have hM (v : G) (hv : v ∈ M) : ‖v‖ ≤ ‖L v‖ := by
    refine closure_minimal (s := (Submodule.span ℝ (range z) : Set G))
      (t := {v | ‖v‖ ≤ ‖L v‖}) (fun w hw => ?_)
      (isClosed_le continuous_norm L.continuous.norm) hv
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
    have h1 : L (c.sum fun k r => r • z k) = ∑ k ∈ c.support, c k • e k := by
      rw [Finsupp.sum, map_sum]
      simp only [map_smul, hz]
    have h2 : ((c.sum fun k r => r • z k : G) : Z) =
        ∑ k ∈ c.support, c k • (a k)⁻¹ • (p k - q k) := by
      rw [Finsupp.sum, Submodule.coe_sum]
      rfl
    change ‖((c.sum fun k r => r • z k : G) : Z)‖ ≤ _
    rw [h1, h2]
    exact hle _ _
  have : CompleteSpace G := hGc.completeSpace_coe
  have : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let J : M →L[ℝ] X := L.comp M.subtypeL
  have hJ : AntilipschitzWith 1 J :=
    J.antilipschitz_of_bound fun v => by
      rw [NNReal.coe_one, one_mul]
      exact hM v v.2
  have hr : IsClosed (range J) := hJ.isClosed_range J.uniformContinuous
  have h1 : HasStar J.range := (hG.submodule M).of_equiv (J.equivRange hJ.injective hr).symm
  have h2 : (Submodule.span ℝ (range e)).topologicalClosure ≤ J.range := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hr
    rintro _ ⟨k, rfl⟩
    exact ⟨⟨z k, subset_closure (Submodule.subset_span (mem_range_self k))⟩, hz k⟩
  exact h1.of_le h2

end Publication9.Revision20261222
