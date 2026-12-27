module

public import Publication9.Revision20261222.NormingProjections
public import Mathlib.Analysis.Convex.Uniform

/-! Tail estimates for coordinate projections in Lemma 4.8. -/

@[expose] public section
noncomputable section
namespace Publication9.Revision20261222

variable {X G ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {P : ι → X →L[ℝ] X}

theorem smallProjectionTails_of_additive
    (ha : ∀ i x, ‖P i x‖ + ‖x - P i x‖ = ‖x‖) : SmallProjectionTails P := by
  intro M _ ε hε
  refine ⟨ε, hε, ?_⟩
  intro i x hx hp
  linarith [ha i x]

theorem NormingFamily.hasStar_of_additive (h : NormingFamily P)
    (ha : ∀ i x, ‖P i x‖ + ‖x - P i x‖ = ‖x‖)
    (hs : ∀ i, HasStar (P i).range) : HasStar X := by
  refine h.hasStar (smallProjectionTails_of_additive ha) ?_ hs
  intro i
  apply (P i).opNorm_le_bound zero_le_one
  intro x
  rw [one_mul]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans_eq (ha i x)

/-- The vector v of coordinate norms and the corresponding projections Q in G. -/
structure ProjectionNorms (P : ι → X →L[ℝ] X) (v : X → G) (Q : ι → G →L[ℝ] G) : Prop where
  norm : ∀ x, ‖v x‖ = ‖x‖
  tail : ∀ i x, v (x - P i x) = v x - v (P i x)
  project : ∀ i x, Q i (v x) = v (P i x)
  idem : ∀ i x, P i (P i x) = P i x
  contract : ∀ i z, ‖Q i z‖ ≤ ‖z‖

namespace ProjectionNorms

variable {v : X → G} {Q : ι → G →L[ℝ] G}

theorem norm_le (h : ProjectionNorms P v Q) (i : ι) (x : X) : ‖P i x‖ ≤ ‖x‖ := by
  simpa only [h.project, h.norm] using h.contract i (v x)

theorem two_mul_le (h : ProjectionNorms P v Q) (i : ι) (x : X) :
    2 * ‖P i x‖ ≤ ‖v x + v (P i x)‖ := by
  have hl := h.contract i (v x + v (P i x))
  rw [map_add, h.project, h.project, h.idem, ← two_smul ℝ, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), h.norm] at hl
  exact hl

theorem small_tails [UniformConvexSpace G] (h : ProjectionNorms P v Q) :
    SmallProjectionTails P := by
  intro M _ ε hε
  obtain ⟨δ, hδ, huc⟩ := exists_forall_closed_ball_dist_add_le_two_mul_sub G hε M
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro i x hx hp
  by_contra! hge
  have hx' : ‖v x‖ ≤ M := (h.norm x).le.trans hx
  have hy : ‖v (P i x)‖ ≤ M := (h.norm _).le.trans ((h.norm_le i x).trans hx)
  have he : ε ≤ ‖v x - v (P i x)‖ := by rwa [← h.tail, h.norm]
  have hbound := (h.two_mul_le i x).trans (huc hx' hy he)
  linarith

theorem hasStar [UniformConvexSpace G] (h : ProjectionNorms P v Q)
    (hn : NormingFamily P) (hs : ∀ i, HasStar (P i).range) : HasStar X := by
  refine hn.hasStar h.small_tails ?_ hs
  intro i
  apply (P i).opNorm_le_bound zero_le_one
  intro x
  rw [one_mul]
  exact h.norm_le i x

end ProjectionNorms

end Publication9.Revision20261222
