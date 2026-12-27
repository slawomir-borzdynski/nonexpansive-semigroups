module

public import Publication9.FiniteActionResponses

/-! Lift the genuine block substitution to weak limit curves, with separate
orbit start y and constant target x. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Semigroup S] {K : Set X}
namespace FiniteActionResponseData
variable {T : NonexpansiveAction S K} {L : Set (Ultrafilter S)}

/-- The selected deformed tuple on the outer cells. -/
def target (D : FiniteActionResponseData T L) (a : Fin D.partition.size → S) (y : K) : Colouring K :=
  Colouring.ofIndex D.partition (fun i => T.map (D.labels i * a i) y.val)
    (fun i => T.mapsTo _ y.property)

/-- The block error before taking either weak limit. -/
theorem block_curve_boundary_le (D E : FiniteActionResponseData T L) (hc : Convex ℝ K)
    (a b : Fin D.partition.size → S) (v : S) (hfactor : ∀ i, a i * E.element * b i = v)
    (ω : Ultrafilter S) (hω : ω ∈ L) (t : ℝ)
    (ht : (D.partition.blockSubdivision E.partition).IsBoundary t) (ξ : S) (x y : K)
    (δ : ℝ) (hδ : 0 ≤ δ) (hxy : ‖(E.response.toFun (fun _ => x)).val - y.val‖ ≤ δ) :
    ‖((D.block E a b v hfactor ω hω).asData hc).response.curve (Colouring.const x)
        (((D.block E a b v hfactor ω hω).asData hc).reference y ξ) t -
      (D.asData hc).response.curve (D.target a y) ((D.asData hc).reference y (v * ξ)) t‖ ≤ δ := by
  let D' := D.block E a b v hfactor ω hω
  let z : K := ⟨T.map ξ y.val, T.mapsTo _ y.property⟩
  have hleft : orbitColouring T (D'.partition.index.map D'.labels) (D'.partition.step.map _) z =
      (D'.asData hc).reference y ξ := by
    exact (orbitColouring_mul T (D'.partition.index.map D'.labels)
      (D'.partition.step.map _) ξ y).symm
  have hright : orbitColouring T (D.partition.index.map (fun i => D.labels i * v))
      (D.partition.step.map _) z = (D.asData hc).reference y (v * ξ) := by
    rw [← orbitColouring_mul T (D.partition.index.map (fun i => D.labels i * v))
      (D.partition.step.map _) ξ y]
    apply orbitColouring_congr
    apply Eventually.of_forall
    intro s
    simp only [SimpleFunc.map_apply, asData, mul_assoc]
  have H := D.response.actionBlock_curve_boundary_le T E.response hc D.labels E.labels
    E.element v a b E.orbit hfactor t ht x y z δ hδ hxy
  change ‖(D'.asData hc).response.curve (Colouring.const x)
      (orbitColouring T (D'.partition.index.map D'.labels) (D'.partition.step.map _) z) t -
    (D.asData hc).response.curve (D.target a y)
      (orbitColouring T (D.partition.index.map (fun i => D.labels i * v)) (D.partition.step.map _) z) t‖ ≤ δ at H
  rw [hleft, hright] at H
  exact H

/-- A represented compatible curve approximates G at all outer boundaries.
No equality between the orbit start y and the weak limit x is assumed. -/
theorem exists_block_curve [Nonempty S] (D E : FiniteActionResponseData T L)
    (hw : WeaklyCompact K) (hc : Convex ℝ K) (hd : Metric.diam K = 1)
    (hLR : LeftReversible S) (hL : ∀ v, Ultrafilter.map (fun a => v * a) '' L = L)
    (a : Fin D.partition.size → S) (x y : K) (δ : ℝ) (hδ : 0 ≤ δ)
    (hxy : ‖(E.response.toFun (fun _ => x)).val - y.val‖ ≤ δ)
    (G : ℝ → X) (hG : ∀ t ∈ Icc (0 : ℝ) 1, WeakTendsto
      (fun ξ => (D.asData hc).response.curve (D.target a y) ((D.asData hc).reference y ξ) t)
      (D.ultrafilter : Filter S) (G t)) :
    ∃ (D' : FiniteActionResponseData T L) (Γ : ℝ → X),
      (D'.asData hc).IsCurveFrom y x Γ ∧ LipschitzOnWith 1 Γ (Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (D.partition.blockSubdivision E.partition).IsBoundary t →
        ‖Γ t - G t‖ ≤ δ := by
  obtain ⟨v, b, hfactor, ω, hω, hmap⟩ := D.exists_block E hLR hL a
  let D' := D.block E a b v hfactor ω hω
  obtain ⟨Γ, _, hΓ, hlip⟩ := (D'.asData hc).exists_curve_from hw hd y x
  refine ⟨D', Γ, hΓ, hlip, ?_⟩
  intro t ht hb
  have hg := hG t ht
  rw [← hmap] at hg
  have hg' := (weakTendsto_ultrafilter_map_iff _ (fun ξ => v * ξ) ω (G t)).mp hg
  exact norm_sub_le_of_weakTendsto (hΓ t ht) hg' (Eventually.of_forall (fun ξ =>
    D.block_curve_boundary_le E hc a b v hfactor ω hω t hb ξ x y δ hδ hxy))

end FiniteActionResponseData
end Publication9
