module

public import Publication9.GroupedSwitching

/-! Simultaneous weak response curves and their uniform closeness, for
Main-2026-12-11.tex `lem:curve-deformation`. -/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace Publication9
variable {X A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {K : Set X} {P : ColourPartition}
namespace ColourFamily

/-- Grouping identifies the selected weak curve with the response surface.
This uses uniqueness of weak limits, without weak continuity of R. -/
theorem weak_surface_eq (F : ColourFamily K P A) (D : P.WeightedSubdivision)
    (R : ColourResponse K) (hc : Convex ℝ K) (ω : Ultrafilter A)
    (v : D.Label → X) (hv : ∀ b, v b ∈ K) (x : K)
    (Φ : Icc (0 : ℝ) 1 × (Fin P.size → K) → X)
    (hΦ : ∀ z, WeakTendsto (fun a => (R.coarsen P hc).curve
      (Colouring.ofIndex P (fun i => (z.2 i).val) (fun i => (z.2 i).property))
      (F.colouring a) z.1) (ω : Filter A) (Φ z))
    (γ : ℝ → X) (hγ : ∀ t, WeakTendsto (fun a => (R.coarsen P hc).curve
      (Colouring.ofIndex D.partition (D.values v) (fun k => hv (D.labelEquiv.symm k)))
      (F.colouring a) t) (ω : Filter A) (γ t))
    (t : Icc (0 : ℝ) 1) :
    γ t = Φ (t, fun i => ⟨D.groupedValues v x.val t i, D.groupedValues_mem hc v hv x t i⟩) := by
  apply (toWeakSpace ℝ X).injective
  apply tendsto_nhds_unique (hγ t)
  apply (hΦ (t, fun i => ⟨D.groupedValues v x.val t i,
    D.groupedValues_mem hc v hv x t i⟩)).congr'
  exact Eventually.of_forall (fun a => by
    exact congrArg (toWeakSpace ℝ X)
      (D.coarsen_curve_grouped R hc v hv (F.values a) (F.mem a) x t).symm)

/-- Cell means close to x imply uniform closeness of the actual weak curves. -/
theorem response_curves_close (F : ColourFamily K P A) (D : P.WeightedSubdivision)
    (R : ColourResponse K) (hc : Convex ℝ K) (ω : Ultrafilter A)
    (v : D.Label → X) (hv : ∀ b, v b ∈ K) (x : K) (δ τ : ℝ) (hτ : 0 ≤ τ)
    (hm : ∀ i, ‖D.means v i - x.val‖ ≤ τ)
    (hmesh : ∀ i, D.right i - D.left i ≤ δ)
    (γ γx : ℝ → X)
    (hγ : ∀ t, WeakTendsto (fun a => (R.coarsen P hc).curve
      (Colouring.ofIndex D.partition (D.values v) (fun k => hv (D.labelEquiv.symm k)))
      (F.colouring a) t) (ω : Filter A) (γ t))
    (hγx : ∀ t, WeakTendsto (fun a => (R.coarsen P hc).curve
      (Colouring.const x) (F.colouring a) t) (ω : Filter A) (γx t))
    (hγlip : LipschitzOnWith 1 γ (Icc (0 : ℝ) 1))
    (hγxlip : LipschitzOnWith 1 γx (Icc (0 : ℝ) 1)) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - γx t‖ ≤ δ + τ := by
  apply D.norm_sub_le_of_cell_mesh γ γx δ τ hmesh hγlip hγxlip
  intro t _ ht
  apply norm_sub_le_of_weakTendsto (hγ t) (hγx t)
  apply Eventually.of_forall
  intro a
  have h := D.response_boundary_error_le (R.coarsen P hc) hc t ht v
    (F.values a) hv (F.mem a) x τ hτ hm
  simpa only [ColourResponse.coarsen, ColourResponse.curve,
    Colouring.average_idempotent, ColourFamily.colouring] using h

/-- Both weak response curves exist and are uniformly close. -/
theorem exists_close_response_curves (F : ColourFamily K P A) (D : P.WeightedSubdivision)
    (R : ColourResponse K) (hw : WeaklyCompact K) (hc : Convex ℝ K)
    (hd : Metric.diam K = 1) (ω : Ultrafilter A)
    (v : D.Label → X) (hv : ∀ b, v b ∈ K) (x : K) (δ τ : ℝ) (hτ : 0 ≤ τ)
    (hm : ∀ i, ‖D.means v i - x.val‖ ≤ τ)
    (hmesh : ∀ i, D.right i - D.left i ≤ δ) :
    ∃ γ γx : ℝ → X, (∀ t, γ t ∈ K) ∧ (∀ t, γx t ∈ K) ∧
      (∀ t, WeakTendsto (fun a => (R.coarsen P hc).curve
        (Colouring.ofIndex D.partition (D.values v) (fun k => hv (D.labelEquiv.symm k)))
        (F.colouring a) t) (ω : Filter A) (γ t)) ∧
      (∀ t, WeakTendsto (fun a => (R.coarsen P hc).curve
        (Colouring.const x) (F.colouring a) t) (ω : Filter A) (γx t)) ∧
      LipschitzOnWith 1 γ (Icc (0 : ℝ) 1) ∧
      LipschitzOnWith 1 γx (Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - γx t‖ ≤ δ + τ := by
  obtain ⟨γ, hγK, hγ, hγlip⟩ := exists_weak_response_curve_lipschitz hw hd
    (fun _ : A => R.coarsen P hc)
    (fun _ => Colouring.ofIndex D.partition (D.values v) (fun k => hv (D.labelEquiv.symm k)))
    F.colouring ω
  obtain ⟨γx, hγxK, hγx, hγxlip⟩ := exists_weak_response_curve_lipschitz hw hd
    (fun _ : A => R.coarsen P hc) (fun _ => Colouring.const x) F.colouring ω
  exact ⟨γ, γx, hγK, hγxK, hγ, hγx, hγlip, hγxlip,
    F.response_curves_close D R hc ω v hv x δ τ hτ hm hmesh γ γx hγ hγx hγlip hγxlip⟩

end ColourFamily
end Publication9
