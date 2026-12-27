module

public import Publication9.FiniteActionDeformation

/-! Deformation of the same selected curve after an arbitrarily fine refinement. -/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Semigroup S] {K : Set X}

/-- The selected curve is retained and deformed using genuine finite data. -/
theorem FiniteActionResponseData.exists_ordered_deformation
    {T : NonexpansiveAction S K} {L : Set (Ultrafilter S)} (D : FiniteActionResponseData T L)
    (hw : WeaklyCompact K) (hc : Convex ℝ K) (hd : Metric.diam K = 1)
    (y x : K) (Γ : ℝ → X) (hΓ : (D.asData hc).IsCurveFrom y x Γ)
    (hsurj : ∀ s, LeftTranslate s '' L = L) (r : ℝ) (hr : 0 < r)
    (hflat : FlatProfiles T L y.val r) (ω₀ : Ultrafilter S) (hω₀ : ω₀ ∈ L)
    (hweak : WeakTendsto (fun a => T.map a y.val) (ω₀ : Filter S) x.val)
    (τ δ : ℝ) (hτ : 0 < τ) (hδ : 0 < δ) :
    ∃ (O : OrderedColourPartition) (R : ColourPartition.Refinement O.partition D.partition),
      let D₀ := D.refine hc O.partition R
      ∃ B : FamilyDeformationData (T.colourFamily O.partition D₀.labels y)
          (D₀.response.toColourResponse hc) hc x D₀.ultrafilter r (τ / 2),
        (∀ i : Fin O.partition.size, O.cut (i.val + 1) - O.cut i.val < δ) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, B.gammaX t = Γ t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ‖B.gamma t - Γ t‖ ≤ δ + τ / 2) ∧
        3 * r / 4 ≤ ∑ b : B.Label,
          ‖(B.gamma (B.right b) - Γ (B.right b)) -
            (B.gamma (B.left b) - Γ (B.left b))‖ := by
  obtain ⟨O, R, hmesh, hΓ₀⟩ := D.exists_fine_representation hc y x Γ hΓ δ hδ
  let D₀ := D.refine hc O.partition R
  obtain ⟨B, hclose, _, hfinite, _⟩ := T.exists_action_curve_deformation O D₀.labels y x
    (D₀.response.toColourResponse hc) D₀.element (D₀.orbit.toColourResponse hc)
    hw hc hd L hsurj r hr hflat ω₀ hω₀ hweak D₀.ultrafilter D₀.ultrafilter_mem
    hτ δ (fun i => (hmesh i).le)
  have heq : ∀ t ∈ Icc (0 : ℝ) 1, B.gammaX t = Γ t := by
    apply B.gammaX_eq_of_finite Γ
    intro t ht
    have H := hΓ₀ t ht
    dsimp only [D₀, FiniteActionResponseData.refine]
    dsimp only [ActionResponseData.reference, FiniteActionResponseData.asData,
      FiniteActionResponseData.refine] at H
    simpa only [NonexpansiveAction.colourFamily_colouring] using H
  refine ⟨O, R, B, hmesh, heq, ?_, ?_⟩
  · intro t ht
    rw [← heq t ht]
    exact hclose t ht
  · simpa only [heq _ (B.left_mem _), heq _ (B.right_mem _)] using hfinite

end Publication9
