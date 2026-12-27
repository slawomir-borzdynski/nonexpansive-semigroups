module

public import Publication9.Revision20261222.Trees

/-! Początek lematu 2.3 z Main-2026-12-22.tex.
Dziedziczenie przez podprzestrzenie i niezmienniczość przy izomorfizmach. -/

@[expose] public section
noncomputable section
open Set
namespace Publication9.Revision20261222

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Przekrój obrazu wyznacza przekrój dziedziny przez złożenie funkcjonału z J. -/
theorem IsSlice.pullback {D : Set Y} {A : Set X} {J : Y →L[ℝ] X}
    (hs : IsSlice (J '' D) A) : IsSlice D (D ∩ J ⁻¹' A) := by
  obtain ⟨hne, f, a, rfl⟩ := hs
  obtain ⟨_, ⟨y, hy, rfl⟩, hgt⟩ := hne
  refine ⟨⟨y, hy, mem_image_of_mem J hy, hgt⟩, f.comp J, a, ?_⟩
  ext z
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, mem_image_of_mem J h.1, h.2⟩⟩

/-- Operator nie zwiększa kroków drzewa. Dolne oszacowanie normy pozwala
wrócić od bliskiego liścia w obrazie do tego samego liścia w dziedzinie. -/
theorem hasStar_of_embedding (hX : HasStar X) (J : Y →L[ℝ] X) (hJ : ‖J‖ ≤ 1)
    {c : ℝ} (hc : 0 < c) (hlower : ∀ y, ‖y‖ ≤ c * ‖J y‖) : HasStar Y := by
  intro D hn hb ε hε
  obtain ⟨A, hs, N, hN, hnear⟩ := hX (J '' D) (hn.image J) (J.lipschitzWith.isBounded_image hb)
    (ε / c) (div_pos hε hc)
  refine ⟨D ∩ J ⁻¹' A, hs.pullback, N, hN, ?_⟩
  intro n hn' v ht
  have hm := ht.map J
  have hstep : ‖J‖ * (1 / (n : ℝ)) ≤ 1 / (n : ℝ) :=
    mul_le_of_le_one_left (by positivity) hJ
  have hi : IsTree A (1 / (n : ℝ)) n (J ∘ v) :=
    ⟨fun τ hτ => (ht.mem τ hτ).2, hm.weak, fun τ hτ k => (hm.step τ hτ k).trans hstep⟩
  obtain ⟨τ, hτ, hlt⟩ := hnear n hn' _ hi
  refine ⟨τ, hτ, lt_of_le_of_lt (hlower _) ?_⟩
  rw [map_sub]
  exact (lt_div_iff₀' hc).mp hlt

/-- Usunięcie ograniczenia na normę operatora przez dodatnie przeskalowanie. -/
theorem hasStar_of_bounded_below (hX : HasStar X) (J : Y →L[ℝ] X)
    {c : ℝ} (hc : 0 < c) (hlower : ∀ y, ‖y‖ ≤ c * ‖J y‖) : HasStar Y := by
  -- Wybór b działa również dla przestrzeni zerowej.
  let b := 1 + ‖J‖
  have hb : 0 < b := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
  have hn : ‖b⁻¹ • J‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hb).le, inv_mul_le_iff₀ hb, mul_one]
    exact le_add_of_nonneg_left zero_le_one
  apply hasStar_of_embedding hX (b⁻¹ • J) hn (mul_pos hc hb)
  intro y
  rw [smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hb).le,
    mul_assoc, mul_inv_cancel_left₀ hb.ne']
  exact hlower y

/-- Wersja dla przestrzeni unormowanych obejmuje także podprzestrzenie niedomknięte. -/
theorem HasStar.submodule (hX : HasStar X) (E : Submodule ℝ X) : HasStar E := by
  apply hasStar_of_embedding hX E.subtypeL E.norm_subtypeL_le (c := 1) zero_lt_one
  intro y
  rw [one_mul]
  exact le_rfl

theorem HasStar.of_equiv (hX : HasStar X) (e : Y ≃L[ℝ] X) : HasStar Y := by
  let P := e.symm.toContinuousLinearMap
  apply hasStar_of_bounded_below hX e.toContinuousLinearMap (show 0 < 1 + ‖P‖ by positivity)
  intro y
  have h := P.le_opNorm (e y)
  have he : P (e y) = y := e.symm_apply_apply y
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))

theorem hasStar_iff_of_equiv (e : X ≃L[ℝ] Y) : HasStar X ↔ HasStar Y := by
  exact ⟨fun h => h.of_equiv e.symm, fun h => h.of_equiv e⟩

end Publication9.Revision20261222
