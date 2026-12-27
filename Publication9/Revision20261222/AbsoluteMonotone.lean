module

public import Publication9.Revision20261222.AbsoluteSum

/-! Propozycja 4.9, porównanie norm z wiersza 524 w Main-2026-12-22.tex. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {ι X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {E : ι → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {g : SumCoordinates G (fun _ : ι => ℝ)}

theorem exists_sign_for_dual (f : StrongDual ℝ ℝ) {a b : ℝ} (h : ‖a‖ ≤ ‖b‖) :
    ∃ c : ℝ, ‖c‖ = ‖b‖ ∧ f a ≤ f c := by
  have he (t : ℝ) : f t = t * f 1 := by
    simpa only [smul_eq_mul, mul_one] using f.map_smul t (1 : ℝ)
  have hl : f a ≤ |f b| := by
    apply (le_abs_self _).trans
    rw [he a, he b, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  rcases le_total 0 (f b) with hb | hb
  · exact ⟨b, rfl, by rwa [abs_of_nonneg hb] at hl⟩
  · exact ⟨-b, norm_neg _, by rw [map_neg]; rwa [abs_of_nonpos hb] at hl⟩

theorem AbsoluteNorm.dual_cut_le (h : AbsoluteNorm g) {x y : G}
    (hxy : ∀ i, ‖g.coord i x‖ ≤ ‖g.coord i y‖)
    (f : StrongDual ℝ G) (hf : ‖f‖ ≤ 1) (s : Finset ι) : f (g.cut s x) ≤ ‖y‖ := by
  choose c hc hl using fun i => exists_sign_for_dual (f.comp (g.put i)) (hxy i)
  let z := ∑ i ∈ s, g.put i (c i)
  have hz : ‖z‖ = ‖g.cut s y‖ := by
    apply h
    intro i
    unfold z
    rw [map_sum]
    by_cases hi : i ∈ s
    · rw [g.coord_cut_mem hi, Finset.sum_eq_single_of_mem i hi
        (fun j _ hj => g.other i j hj.symm _), g.same]
      exact hc i
    · rw [g.coord_cut_notMem hi, Finset.sum_eq_zero
        (fun j hj => g.other i j (fun he => hi (he.symm ▸ hj)) _)]
  have he : f (g.cut s x) ≤ f z := by
    change f (∑ i ∈ s, g.put i (g.coord i x)) ≤ f (∑ i ∈ s, g.put i (c i))
    rw [map_sum, map_sum]
    exact Finset.sum_le_sum fun i _ => hl i
  have hn := (f.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hf)
  exact he.trans ((le_abs_self _).trans (hn.trans (hz.le.trans (h.cut_le s y))))

theorem AbsoluteNorm.mono (h : AbsoluteNorm g) {x y : G}
    (hxy : ∀ i, ‖g.coord i x‖ ≤ ‖g.coord i y‖) : ‖x‖ ≤ ‖y‖ := by
  obtain ⟨f, hf, he⟩ := exists_dual_vector'' ℝ x
  have ht : Tendsto (fun s => g.cut s x) atTop (𝓝 x) := g.expansion x
  change f x = ‖x‖ at he
  rw [← he]
  exact le_of_tendsto ((f.continuous.tendsto x).comp ht)
    (Eventually.of_forall (h.dual_cut_le hxy f hf))

theorem AbsoluteSum.norm_add_le {p : SumCoordinates X E} {v : X → G}
    (h : AbsoluteSum p g v) (x y : X) : ‖x + y‖ ≤ ‖v x + v y‖ := by
  rw [← h.norm (x + y)]
  apply h.absolute.mono
  intro i
  rw [map_add, h.coord, h.coord, h.coord, map_add, Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact _root_.norm_add_le _ _

end Publication9.Revision20261222
