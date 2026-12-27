module

public import Publication9.Revision20261222.SumCoordinates

/-! Lemat 4.8 dla sumy względem jednostajnie wypukłej normy absolutnej,
wiersze 497–511 w Main-2026-12-22.tex. -/

@[expose] public section
noncomputable section
namespace Publication9.Revision20261222

variable {ι X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {E : ι → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- G ma znormalizowane wektory bazowe i zbieżny rozkład z SumCoordinates.
Absolutność wyrażamy przez niezmienniczość normy przy zmianach znaków. -/
def AbsoluteNorm (g : SumCoordinates G (fun _ : ι => ℝ)) : Prop :=
  ∀ x y, (∀ i, ‖g.coord i x‖ = ‖g.coord i y‖) → ‖x‖ = ‖y‖

/-- Suma opisana przez rzuty i włożenia, z normą wyznaczoną przez G. -/
structure AbsoluteSum (p : SumCoordinates X E) (g : SumCoordinates G (fun _ : ι => ℝ))
    (v : X → G) : Prop where
  absolute : AbsoluteNorm g
  coord : ∀ i x, g.coord i (v x) = ‖p.coord i x‖
  norm : ∀ x, ‖v x‖ = ‖x‖

variable {p : SumCoordinates X E} {g : SumCoordinates G (fun _ : ι => ℝ)} {v : X → G}

theorem AbsoluteNorm.cut_le (h : AbsoluteNorm g) (s : Finset ι) (x : G) :
    ‖g.cut s x‖ ≤ ‖x‖ := by
  have he : ‖g.cut s x + g.cut s x - x‖ = ‖x‖ := by
    apply h
    intro i
    rw [map_sub, map_add]
    by_cases hi : i ∈ s
    · rw [g.coord_cut_mem hi, add_sub_cancel_right]
    · rw [g.coord_cut_notMem hi, zero_add, zero_sub, norm_neg]
  have hl := norm_add_le (g.cut s x + g.cut s x - x) x
  rw [sub_add_cancel, he, ← two_smul ℝ, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hl
  linarith

namespace AbsoluteSum

theorem project (h : AbsoluteSum p g v) (s : Finset ι) (x : X) :
    g.cut s (v x) = v (p.cut s x) := by
  apply g.eq_of_coord
  intro i
  by_cases hi : i ∈ s
  · rw [g.coord_cut_mem hi, h.coord, h.coord, p.coord_cut_mem hi]
  · rw [g.coord_cut_notMem hi, h.coord, p.coord_cut_notMem hi, norm_zero]

theorem tail (h : AbsoluteSum p g v) (s : Finset ι) (x : X) :
    v (x - p.cut s x) = v x - v (p.cut s x) := by
  apply g.eq_of_coord
  intro i
  rw [map_sub (g.coord i), h.coord, h.coord, h.coord, map_sub]
  by_cases hi : i ∈ s
  · rw [p.coord_cut_mem hi, sub_self, sub_self, norm_zero]
  · rw [p.coord_cut_notMem hi, sub_zero, norm_zero, sub_zero]

theorem projectionNorms (h : AbsoluteSum p g v) : ProjectionNorms p.cut v g.cut := by
  exact ⟨h.norm, h.tail, h.project, p.cut_idem, h.absolute.cut_le⟩

/-- Lemat 4.8 dla G. -/
theorem hasStar [UniformConvexSpace G] (h : AbsoluteSum p g v)
    (hs : ∀ i, HasStar (E i)) : HasStar X := by
  exact h.projectionNorms.hasStar p.norming (p.hasStar_cut_range hs)

end AbsoluteSum

end Publication9.Revision20261222
