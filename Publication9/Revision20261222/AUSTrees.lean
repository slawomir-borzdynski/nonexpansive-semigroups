module

public import Publication9.Revision20261222.AUSStep
public import Publication9.Revision20261222.NormalRetraction

/-! Propozycja 4.7 w Main-2026-12-22.tex, wiersze 481 i 487–491.
Przesłanką jest istnienie równoważnej normy AUS. Charakteryzacja
KOS–Raja z wiersza 472 pozostaje wynikiem zewnętrznym. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {n : ℕ} {v : List ℕ → X} {η R : ℝ}

theorem IsTree.aus_branch (ht : IsTree D (1 / (n : ℝ)) n v) (hn : 0 < n)
    (h : AUSRadius X η R) (hr : 0 < R) (hη : 0 < η) (m : ℕ) (hm : m ≤ n) :
    ∃ τ : List ℕ, τ.length = m ∧
      ‖(n : ℝ) • (v τ - v [])‖ ≤ R + 1 + (m : ℝ) * (2 * η) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  induction m with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    simp only [sub_self, smul_zero, norm_zero, Nat.cast_zero, zero_mul, add_zero]
    positivity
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
    obtain ⟨j, hj⟩ := h.step hr hη ((n : ℝ) • (v τ - v [])) hw hb
    refine ⟨τ ++ [j], by simp [hτ], ?_⟩
    unfold u at hj
    rw [← smul_add, show v τ - v [] + (v (τ ++ [j]) - v τ) = v (τ ++ [j]) - v [] by abel] at hj
    apply hj.trans
    rw [Nat.cast_succ, add_mul, one_mul]
    exact max_le (le_add_of_nonneg_right (by positivity)) (by linarith)

theorem hasStar_of_ausRadius (h : ∀ η : ℝ, 0 < η → ∃ R : ℝ, 0 < R ∧ AUSRadius X η R) :
    HasStar X := by
  intro D hn _ ε hε
  obtain ⟨R, hr, hR⟩ := h (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((R + 1) / (ε / 2))
  have hpos : 0 < (N : ℝ) := lt_trans (by positivity) hN
  have hnN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hpos.ne')
  refine ⟨D, ⟨hn, 0, -1, ?_⟩, N, hnN, ?_⟩
  · ext x
    simp
  intro n hn' v ht
  have hnn : 0 < n := hnN.trans hn'
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnn
  have hbig := (div_lt_iff₀ (half_pos hε)).mp
    (hN.trans_le (show (N : ℝ) ≤ n by exact_mod_cast hn'))
  obtain ⟨τ, hτ, hb⟩ := ht.aus_branch hnn hR hr (by positivity) n le_rfl
  refine ⟨τ, hτ, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg hnR.le] at hb
  apply (mul_lt_mul_iff_right₀ hnR).mp
  linarith

theorem IsAUS.hasStar (h : IsAUS X) : HasStar X := by
  exact hasStar_of_ausRadius fun _ hη => h.radius hη

/-- Przestrzeń z równoważną normą AUS zapisana za pomocą izomorfizmu. -/
def AdmitsAUSRenorming (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y),
    Nonempty (X ≃L[ℝ] Y) ∧ IsAUS Y

theorem AdmitsAUSRenorming.hasStar (h : AdmitsAUSRenorming X) : HasStar X := by
  obtain ⟨Y, _, _, ⟨e⟩, ha⟩ := h
  exact ha.hasStar.of_equiv e

theorem AdmitsAUSRenorming.rf0InvLR [CompleteSpace X] (h : AdmitsAUSRenorming X)
    (hn : D.Nonempty) (hw : WeaklyCompact D) (hc : Convex ℝ D) : HasRF0InvLR D := by
  exact rf0InvLR_of_hasStar hn hw hc h.hasStar

end Publication9.Revision20261222
