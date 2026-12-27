module

public import Publication9.Revision20261222.AbsoluteMonotone
public import Publication9.Revision20261222.DiametralSequences
public import Publication9.Revision20261222.ImageProfiles

/-! Propozycja 4.9, wiersze 524–525 w Main-2026-12-22.tex. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {ι X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {E : ι → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {p : SumCoordinates X E} {g : SumCoordinates G (fun _ : ι => ℝ)}
    {v : X → G} {a : ℕ → X} {y z : X}

theorem AbsoluteSum.midpoint_lower (h : AbsoluteSum p g v) (x y z : X) :
    2 * dist x ((1/2 : ℝ) • y + (1/2 : ℝ) • z) ≤ ‖v (x - y) + v (x - z)‖ := by
  have he : (2 : ℝ) • (x - ((1/2 : ℝ) • y + (1/2 : ℝ) • z)) = (x - y) + (x - z) := by
    module
  have hl := h.norm_add_le (x - y) (x - z)
  rwa [← he, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← dist_eq_norm] at hl

theorem AbsoluteSum.tendsto_norm_sum (h : AbsoluteSum p g v)
    (ha : DiametralSequence a) (hy : y ∈ imageHull a) (hz : z ∈ imageHull a) :
    Tendsto (fun n => ‖v (a n - y) + v (a n - z)‖) atTop (𝓝 (2 * Metric.diam (imageHull a))) := by
  have hc : Convex ℝ (imageHull a) := (convex_convexHull ℝ _).closure
  have hm := hc hy hz (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)
  have ht := (ha.tendsto_dist hy).add (ha.tendsto_dist hz)
  rw [← two_mul] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le ((ha.tendsto_dist hm).const_mul 2)
    ht (fun n => h.midpoint_lower (a n) y z)
  intro n
  simpa only [h.norm, dist_eq_norm] using _root_.norm_add_le (v (a n - y)) (v (a n - z))

variable [UniformConvexSpace G]

theorem AbsoluteSum.tendsto_vector_sub (h : AbsoluteSum p g v)
    (ha : DiametralSequence a) (hy : y ∈ imageHull a) (hz : z ∈ imageHull a) :
    Tendsto (fun n => v (a n - y) - v (a n - z)) atTop (𝓝 0) := by
  let M := Metric.diam (imageHull a)
  have hb : Bornology.IsBounded (imageHull a) := (isBounded_convexHull.mpr ha.bounded).closure
  have hle (n : ℕ) (w : X) (hw : w ∈ imageHull a) : ‖v (a n - w)‖ ≤ M := by
    rw [h.norm, ← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hb (subset_closure (subset_convexHull ℝ _ (mem_range_self n))) hw
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := exists_forall_closed_ball_dist_add_le_two_mul_sub G hε M
  filter_upwards [(h.tendsto_norm_sum ha hy hz).eventually
    (lt_mem_nhds (sub_lt_self (2 * M) hδ))] with n hn
  rw [dist_zero_right]
  exact lt_of_not_ge fun hge => hn.not_ge (huc (hle n _ hy) (hle n _ hz) hge)

theorem AbsoluteSum.tendsto_coordinate_dist_sub (h : AbsoluteSum p g v)
    (ha : DiametralSequence a) (hy : y ∈ imageHull a) (hz : z ∈ imageHull a) (i : ι) :
    Tendsto (fun n => dist (p.coord i y) (p.coord i (a n)) - dist (p.coord i z) (p.coord i (a n)))
      atTop (𝓝 0) := by
  have ht := ((g.coord i).continuous.tendsto 0).comp (h.tendsto_vector_sub ha hy hz)
  rw [map_zero] at ht
  simp only [Function.comp_def, map_sub, h.coord] at ht
  simpa only [dist_eq_norm, norm_sub_rev] using ht

end Publication9.Revision20261222
