module

public import Publication9.Revision20261222.AbsoluteNorms

/-! Odcinek na sferze normy absolutnej, która nie jest ściśle wypukła
(Main-2026-12-27.tex, wiersze 622–627). Zamiast odbijać współrzędne bierzemy moduły
końców odcinka i korzystamy z monotoniczności normy. -/

@[expose] public section
noncomputable section
open Set
namespace Publication9.Revision20261222

variable {m : ℕ} {N : AbsNorm m}

/-- Odcinek [p, q] w dodatnim ortancie zawarty w sferze. -/
theorem AbsNorm.exists_flat_pair (h : ¬ StrictConvexSpace ℝ (NormSum.Plane N)) :
    ∃ p q : Fin m → ℝ, p ≠ q ∧ (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, N (fun i => p i + s * (q i - p i)) = 1 := by
  have hx : ∃ x y : NormSum.Plane N, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ x ≠ y ∧
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → ‖a • x + b • y‖ = 1 := by
    by_contra hc
    push Not at hc
    refine h (.of_norm_combo_ne_one fun x y hx hy hxy => ?_)
    obtain ⟨a, b, ha, hb, hab, hn⟩ := hc x y hx hy hxy
    exact ⟨a, b, ha, hb, hab, hn⟩
  obtain ⟨x, y, hx1, hy1, hxy, hs⟩ := hx
  rw [NormSum.norm_plane] at hx1 hy1
  have hc (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : N (fun i => (1 - s) * x i + s * y i) = 1 := by
    have h2 := hs (1 - s) s (by linarith) h0 (by ring)
    rwa [NormSum.norm_plane] at h2
  by_cases hm : ∀ i, |x i| = |y i|
  · refine ⟨fun i => |(x i + y i) / 2|, fun i => |x i|, fun he => hxy ?_,
      fun i => abs_nonneg _, fun i => abs_nonneg _, fun s hs => ?_⟩
    · funext i
      have h1 : |(x i + y i) / 2| = |x i| := congrFun he i
      rcases abs_eq_abs.mp (hm i) with h2 | h2
      · exact h2
      · rw [h2, neg_add_cancel, zero_div, abs_zero, eq_comm, abs_neg, abs_eq_zero] at h1
        rw [h2, h1, neg_zero]
    · have hle (i : Fin m) : |(x i + y i) / 2| ≤ |x i| := by
        rw [abs_div, abs_two, div_le_iff₀ two_pos]
        linarith [abs_add_le (x i) (y i), hm i]
      apply le_antisymm
      · rw [← hx1]
        refine N.mono fun i => ?_
        rw [abs_of_nonneg (by nlinarith [abs_nonneg ((x i + y i) / 2), hs.1, hle i])]
        nlinarith [hs.2, hle i]
      · rw [← hc (1 / 2) (by norm_num) (by norm_num)]
        refine N.mono fun i => ?_
        have h3 : (1 - 1 / 2) * x i + 1 / 2 * y i = (x i + y i) / 2 := by ring
        rw [h3]
        refine le_trans ?_ (le_abs_self _)
        nlinarith [hs.1, hle i]
  · push Not at hm
    obtain ⟨j, hj⟩ := hm
    refine ⟨fun i => |x i|, fun i => |y i|, fun he => hj (congrFun he j),
      fun i => abs_nonneg _, fun i => abs_nonneg _, fun s hs => ?_⟩
    apply le_antisymm
    · have he : (fun i => |x i| + s * (|y i| - |x i|)) =
          (1 - s) • (fun i => |x i|) + s • fun i => |y i| := by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [he]
      refine (N.add_le _ _).trans ?_
      rw [N.smul, N.smul, N.congr_abs (y := x) fun i => abs_abs _,
        N.congr_abs (x := fun i => |y i|) (y := y) fun i => abs_abs _, hx1, hy1,
        abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
      linarith
    · rw [← hc s hs.1 hs.2]
      refine N.mono fun i => ?_
      refine le_trans ?_ (le_abs_self _)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hs.2] : 0 ≤ 1 - s), abs_of_nonneg hs.1]
      linarith

/-- Punkty a + sb, 0 ≤ s ≤ 1, leżą w dodatnim ortancie i na sferze, a b_j > 0 dla
pewnego j (wiersze 622–627). -/
theorem AbsNorm.exists_flat_segment (h : ¬ StrictConvexSpace ℝ (NormSum.Plane N)) :
    ∃ a b : Fin m → ℝ, (∀ s ∈ Icc (0 : ℝ) 1, (∀ i, 0 ≤ a i + s * b i) ∧
      N (fun i => a i + s * b i) = 1) ∧ ∃ j, 0 < b j := by
  obtain ⟨p, q, hne, hp, hq, hs⟩ := AbsNorm.exists_flat_pair h
  have hpos (p q : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (s : ℝ)
      (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin m) : 0 ≤ p i + s * (q i - p i) := by
    nlinarith [hp i, hq i, hs.1, hs.2]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  rcases hj.lt_or_gt with hj | hj
  · exact ⟨p, fun i => q i - p i, fun s h => ⟨hpos p q hp hq s h, hs s h⟩, j, sub_pos.mpr hj⟩
  · refine ⟨q, fun i => p i - q i, fun s h => ⟨hpos q p hq hp s h, ?_⟩, j, sub_pos.mpr hj⟩
    rw [← hs (1 - s) ⟨by linarith [h.2], by linarith [h.1]⟩]
    congr 1
    funext i
    ring

end Publication9.Revision20261222
