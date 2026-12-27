module

public import Publication9.FamilyEndpointEstimates

/-! Main-2026-12-11.tex, `lem:curve-deformation`: the arbitrary-family
instability lemma, including finite variation on the actual refinement. -/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace Publication9.ColourFamily
variable {X A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {K : Set X} {O : OrderedColourPartition}

/-- Instability for arbitrary r-flat families. The geometric mesh is supplied
as any upper bound δ on the coarse cell lengths. -/
theorem exists_curve_deformation (F : ColourFamily K O.partition A) (R : ColourResponse K)
    (hw : WeaklyCompact K) (hc : Convex ℝ K) (hd : Metric.diam K = 1)
    (x : K) (ω : Ultrafilter A) (η : Fin O.partition.size → Ultrafilter A)
    (r : ℝ) (hr : 0 < r) (hflatω : F.FlatAlong R ω r)
    (hflatη : ∀ i, F.FlatAlong R (η i) r)
    (hweak : ∀ i, WeakTendsto (fun a => F.values a i) (η i : Filter A) x.val)
    {τ : ℝ} (hτ : 0 < τ) (δ : ℝ)
    (hmesh : ∀ i : Fin O.partition.size, O.cut (i.val + 1) - O.cut i.val ≤ δ) :
    ∃ B : FamilyDeformationData F R hc x ω r (τ / 2),
      (∀ t ∈ Icc (0 : ℝ) 1, ‖B.gamma t - B.gammaX t‖ ≤ δ + τ / 2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖B.gamma t - B.gammaX t‖ < τ + δ) ∧
      (3 * r / 4 ≤ ∑ b : B.Label,
        ‖(B.gamma (B.right b) - B.gammaX (B.right b)) -
          (B.gamma (B.left b) - B.gammaX (B.left b))‖) ∧
      ENNReal.ofReal (3 * r / 4) ≤
        eVariationOn (fun t => B.gamma t - B.gammaX t) (Icc (0 : ℝ) 1) := by
  obtain ⟨B⟩ := F.exists_deformationData R hw hc hd x ω η r hr hflatη hweak (half_pos hτ)
  have hclose := B.close δ (half_pos hτ).le hmesh
  exact ⟨B, hclose, fun t ht => (hclose t ht).trans_lt (by linarith),
    B.finite_variation_lower hr hflatω, B.variation_lower hr hflatω⟩

end Publication9.ColourFamily
