module

public import Publication9.Revision20261222.SzlenkStep
public import Publication9.Revision20261222.NormalRetraction

/-! Propozycja 4.7 (Main-2026-12-22.tex, wiersze 471–492) bezpośrednio
od indeksu Szlenka co najwyżej ω, bez renormowania KOS–Raja.
Dowód matematyczny w codex/R97-szlenk-star-2026-12-22.md. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {n r : ℕ} {v : List ℕ → X} {δ : ℝ}

/-- Wybór gałęzi: po przeskalowaniu przez n każdy krok zwiększa
ograniczenie o co najwyżej 2δ. -/
theorem IsTree.szlenk_branch (ht : IsTree D (1 / (n : ℝ)) n v) (hn : 0 < n)
    (hr : szlenkIter X δ r = ∅) (hδ : 0 < δ) (m : ℕ) (hm : m ≤ n) :
    ∃ τ : List ℕ, τ.length = m ∧
      SzlenkBound X δ ((n : ℝ) • (v τ - v [])) ((r : ℝ) + (m : ℝ) * (2 * δ)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  induction m with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    simpa only [sub_self, smul_zero, Nat.cast_zero, zero_mul, add_zero] using szlenkBound_zero hr
  | succ m ih =>
    obtain ⟨τ, hτ, hbound⟩ := ih (Nat.le_of_succ_le hm)
    have hlt : τ.length < n := hτ.symm ▸ (show m < n from hm)
    let u (j : ℕ) := (n : ℝ) • (v (τ ++ [j]) - v τ)
    have hw : WeakTendsto u atTop 0 := by
      have hw' := ((ht.weak τ hlt).sub_const (toWeakSpace ℝ X (v τ))).const_smul (n : ℝ)
      unfold WeakTendsto
      simpa only [u, map_smul, map_sub, sub_self, smul_zero, map_zero] using hw'
    have hb (j : ℕ) : ‖u j‖ ≤ 1 := by
      unfold u
      rw [norm_smul, Real.norm_of_nonneg hn'.le]
      exact (mul_le_mul_of_nonneg_left (ht.step τ hlt j) hn'.le).trans_eq
        (mul_one_div_cancel hn'.ne')
    obtain ⟨j, hj⟩ := (hbound.eventually_add hr hδ.le hδ hw hb).exists
    refine ⟨τ ++ [j], by simp [hτ], ?_⟩
    unfold u at hj
    rw [← smul_add, show v τ - v [] + (v (τ ++ [j]) - v τ) = v (τ ++ [j]) - v [] by abel] at hj
    convert hj using 1
    rw [Nat.cast_succ]
    ring

/-- Propozycja 4.7, pierwsza teza: Sz(X) ≤ ω daje własność (*). Przekrojem
jest cały zbiór D, a próg wysokości zależy tylko od X i ε. -/
theorem SzlenkLEOmega.hasStar (h : SzlenkLEOmega X) : HasStar X := by
  intro D hn _ ε hε
  obtain ⟨r, hr⟩ := h (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((r : ℝ) / (ε / 2))
  have hpos : 0 < (N : ℝ) := lt_of_le_of_lt (by positivity) hN
  have hnN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hpos.ne')
  refine ⟨D, ⟨hn, 0, -1, ?_⟩, N, hnN, ?_⟩
  · ext x
    simp
  intro n hn' v ht
  have hnn : 0 < n := hnN.trans hn'
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnn
  have hbig := (div_lt_iff₀ (half_pos hε)).mp
    (hN.trans_le (show (N : ℝ) ≤ n by exact_mod_cast hn'))
  obtain ⟨τ, hτ, hbound⟩ := ht.szlenk_branch hnn hr (by positivity) n le_rfl
  refine ⟨τ, hτ, ?_⟩
  have hb := hbound.norm_le
  rw [norm_smul, Real.norm_of_nonneg hnR.le] at hb
  apply (mul_lt_mul_iff_right₀ hnR).mp
  linarith

/-- Propozycja 4.7, druga teza, przez wniosek 4.4. -/
theorem SzlenkLEOmega.rf0InvLR [CompleteSpace X] (h : SzlenkLEOmega X)
    (hn : D.Nonempty) (hw : WeaklyCompact D) (hc : Convex ℝ D) : HasRF0InvLR D :=
  rf0InvLR_of_hasStar hn hw hc h.hasStar

end Publication9.Revision20261222
