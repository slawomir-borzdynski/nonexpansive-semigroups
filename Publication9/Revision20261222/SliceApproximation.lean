module

public import Publication9.Revision20261222.StarProducts

/-! Lemat 4.8, wiersze 508–510 w Main-2026-12-22.tex.
Część argumentu Landesa wspólna dla obu typów sum. -/

@[expose] public section
noncomputable section
open Set
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D A : Set X} {ε : ℝ} {P : X →L[ℝ] X}

theorem projected_leaf_lower {x y : X} (hx : ‖x - P x‖ < ε / 12)
    (hy : ‖y - P y‖ < ε / 12) (hfar : ε / 3 ≤ ‖y - x‖) :
    ε / 6 ≤ ‖P y - P x‖ := by
  have h₁ := norm_sub_le_norm_sub_add_norm_sub y (P y) x
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (P y) (P x) x
  rw [norm_sub_rev (P x) x] at h₂
  linarith

theorem hasStarOn_of_slice_approximation (hb : Bornology.IsBounded D)
    (hd : IsClosed D) (hc : Convex ℝ D) (hε : 0 < ε) (hs : IsSlice D A)
    (hp : ‖P‖ ≤ 1) (hr : HasStar P.range)
    (htail : ∀ x ∈ A, ‖x - P x‖ < ε / 12) : HasStarOn D ε := by
  by_contra hf
  let J := P.codRestrict P.range (fun x => ⟨x, rfl⟩)
  have hj : ‖J‖ ≤ 1 := by
    apply J.opNorm_le_bound zero_le_one
    intro x
    exact (P.le_opNorm x).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  obtain ⟨hne, f, a, rfl⟩ := hs
  obtain ⟨g, b, hn, N, hN, avoid⟩ := hr.exists_slice_on_image J hj hne
    (hb.subset (fun _ hx => hx.1)) (show 0 < ε / 6 by positivity)
  obtain ⟨z, ⟨hz, hfz⟩, hgz⟩ := hn
  obtain ⟨n, hn', x, ht⟩ := exists_farTree_two_halfSpaces hd hc hε hf f g a b
    ⟨z, hz, hfz, hgz⟩ hN
  have hx := ht.root_mem
  apply avoid n hn' x
  obtain ⟨v, hroot, hv, hl⟩ := hasTree_iff.mp ht
  refine hasTree_iff.mpr ⟨v, hroot, ⟨?_, hv.weak, hv.step⟩, ?_⟩
  · intro τ hτ
    have hm := hv.mem τ hτ
    exact ⟨⟨hm.1, hm.2.1⟩, hm.2.2⟩
  · intro τ hτ
    have hm := hv.mem τ hτ.le
    exact projected_leaf_lower (htail x ⟨hx.1, hx.2.1⟩)
      (htail _ ⟨hm.1, hm.2.1⟩) (hl τ hτ)

/-- Operator i przekrój można dobierać osobno dla każdego D i każdej tolerancji. -/
theorem hasStar_of_slice_approximation
    (h : ∀ D : Set X, D.Nonempty → Bornology.IsBounded D → IsClosed D → Convex ℝ D →
      ∀ δ : ℝ, 0 < δ → ∃ (P : X →L[ℝ] X) (A : Set X),
        ‖P‖ ≤ 1 ∧ HasStar P.range ∧ IsSlice D A ∧ ∀ x ∈ A, ‖x - P x‖ < δ) :
    HasStar X := by
  apply hasStar_of_closed_convex_test
  intro D hn hb hd hc ε hε
  obtain ⟨P, A, hp, hr, hs, ht⟩ := h D hn hb hd hc (ε / 12) (by positivity)
  exact hasStarOn_of_slice_approximation hb hd hc hε hs hp hr ht

end Publication9.Revision20261222
