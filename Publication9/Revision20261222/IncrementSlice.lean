module

public import Publication9.Revision20261222.StarEmbeddings

/-! Lemat 3.5, wiersze 317–319 w Main-2026-12-22.tex.
Przeskalowanie (*) i normalizacja przekroju bez osiągania supremum. -/

@[expose] public section
noncomputable section
open Set
namespace Publication9.Revision20261222

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D A : Set E} {d ε : ℝ}

/-- Przy skali d próg wysokości N dostarcza w szczególności drzewa testowane
przy n = N. Wniosek zapisujemy jako zakaz oddalenia wszystkich liści. -/
theorem HasStar.exists_scaled_slice (h : HasStar E)
    (hn : D.Nonempty) (hb : Bornology.IsBounded D) (hd : 0 < d) (he : 0 < ε) :
    ∃ A, IsSlice D A ∧ ∃ n : ℕ, 1 ≤ n ∧
      ∀ x : E, ¬ HasTree A {y | ε ≤ ‖y - x‖} (d / n) n x := by
  let J : E →L[ℝ] E := d⁻¹ • ContinuousLinearMap.id ℝ E
  obtain ⟨B, hs, n, hn', hf⟩ := hasStarOn_iff_no_far_tree.mp
    (h (J '' D) (hn.image J) (J.lipschitzWith.isBounded_image hb) (ε / d) (div_pos he hd))
  refine ⟨_, hs.pullback, n, hn', ?_⟩
  intro x ht
  apply hf n le_rfl (J x)
  refine (ht.map J).mono ?_ ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact hy.2
  · rintro _ ⟨y, hy, rfl⟩
    change ε / d ≤ ‖J y - J x‖
    rw [← map_sub, show J (y - x) = d⁻¹ • (y - x) from rfl, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hd).le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hy (inv_pos.mpr hd).le
  · have hj : ‖J‖ ≤ d⁻¹ := by
      unfold J
      rw [norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hd).le]
      exact mul_le_of_le_one_right (inv_pos.mpr hd).le ContinuousLinearMap.norm_id_le
    refine (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ d / (n : ℝ))).trans ?_
    rw [← mul_div_assoc, inv_mul_cancel₀ hd.ne']

/-- Słabo ciągła funkcja afiniczna wyznaczająca przekrój. -/
structure SliceScore (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  lin : StrongDual ℝ E
  level : ℝ

instance : CoeFun (SliceScore E) (fun _ => E → ℝ) :=
  ⟨fun g x => g.lin x - g.level⟩

theorem SliceScore.weak (g : SliceScore E) :
    Continuous (fun x : WeakSpace ℝ E => g ((toWeakSpace ℝ E).symm x)) := by
  exact (WeakBilin.eval_continuous (topDualPairing ℝ E).flip g.lin).sub continuous_const

theorem IsSlice.normalize (h : IsSlice D A) (hb : Bornology.IsBounded D) :
    ∃ g : SliceScore E, A = D ∩ {y | 0 < g y} ∧ IsLUB (g '' D) 1 := by
  obtain ⟨hne, f, a, rfl⟩ := h
  obtain ⟨x, hx, hgt⟩ := hne
  let b := sSup (f '' D)
  have hl : IsLUB (f '' D) b :=
    isLUB_csSup ⟨_, mem_image_of_mem f hx⟩ (f.lipschitzWith.isBounded_image hb).bddAbove
  have hc : 0 < b - a := sub_pos.mpr (hgt.trans_le (hl.1 (mem_image_of_mem f hx)))
  let g : SliceScore E := ⟨(b - a)⁻¹ • f, (b - a)⁻¹ * a⟩
  have he (y : E) : g y = (b - a)⁻¹ * (f y - a) := (mul_sub _ _ _).symm
  refine ⟨g, ?_, ?_, ?_⟩
  · ext y
    change (y ∈ D ∧ a < f y) ↔ y ∈ D ∧ 0 < g y
    rw [he, ← div_eq_inv_mul, lt_div_iff₀ hc, zero_mul, sub_pos]
  · rintro _ ⟨y, hy, rfl⟩
    rw [he, inv_mul_le_iff₀ hc, mul_one]
    exact sub_le_sub (hl.1 (mem_image_of_mem f hy)) le_rfl
  · intro c h
    have hu : b ≤ (b - a) * c + a := by
      apply hl.2
      rintro _ ⟨y, hy, rfl⟩
      have hy' : g y ≤ c := h (mem_image_of_mem g hy)
      rw [he, inv_mul_le_iff₀ hc] at hy'
      exact sub_le_iff_le_add.mp hy'
    apply le_of_mul_le_mul_left _ hc
    rw [mul_one]
    exact sub_le_iff_le_add.mpr hu

/-- Postać gotowa do przycinania w kroku 3. -/
structure TreeSlice (D : Set E) (d ε : ℝ) (g : SliceScore E) (n : ℕ) : Prop where
  normalized : IsLUB (g '' D) 1
  positive : 1 ≤ n
  no_far : ∀ x : E, ¬ HasTree (D ∩ {y | 0 < g y}) {y | ε ≤ ‖y - x‖} (d / n) n x

theorem HasStar.exists_treeSlice (h : HasStar E)
    (hn : D.Nonempty) (hb : Bornology.IsBounded D) (hd : 0 < d) (he : 0 < ε) :
    ∃ (g : SliceScore E) (n : ℕ), TreeSlice D d ε g n := by
  obtain ⟨A, hs, n, hn', hf⟩ := h.exists_scaled_slice hn hb hd he
  obtain ⟨g, rfl, hg⟩ := hs.normalize hb
  exact ⟨g, n, hg, hn', hf⟩

/-- Równoważne zastosowanie zakazu do drzewa z korzeniem w dodatniej
półprzestrzeni i wszystkimi wierzchołkami w D. -/
theorem TreeSlice.nonpos {g : SliceScore E} {n : ℕ} (h : TreeSlice D d ε g n)
    {x : E} (ht : HasTree D {y | ε ≤ ‖y - x‖} (d / n) n x) : g x ≤ 0 := by
  by_contra! hpos
  have ho : IsOpen (toWeakSpace ℝ E '' {y | 0 < g y}) := by
    rw [LinearEquiv.image_eq_preimage_symm]
    exact isOpen_lt continuous_const g.weak
  exact h.no_far x (ht.prune ho hpos)

end Publication9.Revision20261222
