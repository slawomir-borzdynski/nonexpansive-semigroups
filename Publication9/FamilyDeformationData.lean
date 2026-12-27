module

public import Publication9.FamilyEndpointHistory
public import Publication9.FamilyResponseCurves

/-! Concrete data for the arbitrary-family deformation argument. All compact
tests refer to the surface fixed before the adaptive choices. -/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace Publication9
variable {X A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {K : Set X} {O : OrderedColourPartition}

structure FamilyDeformationData (F : ColourFamily K O.partition A) (R : ColourResponse K)
    (hc : Convex ℝ K) (x : K) (ω : Ultrafilter A) (r τ : ℝ) where
  surface : Icc (0 : ℝ) 1 × (Fin O.partition.size → K) → X
  surface_mem : ∀ z, surface z ∈ K
  surface_weak : ∀ z, WeakTendsto (fun a => (R.coarsen O.partition hc).curve
    (Colouring.ofIndex O.partition (fun i => (z.2 i).val) (fun i => (z.2 i).property))
    (F.colouring a) z.1) (ω : Filter A) (surface z)
  data : Fin O.partition.size → ColourCellData A X
  legal : ∀ i, AdaptiveLegal (F.CandidateAllowed R r
    (F.historyTests x hc surface i (fun j => data ⟨j.val, j.isLt.trans i.isLt⟩))
    (O.partition.childError (r / 2) i)) (data i).indices
  mean_close : ∀ i, ‖(O.familySubdivision data).means (O.familyValues F data) i - x.val‖ < τ
  budget : (∑ b : (O.familySubdivision data).Label,
    O.partition.childError (r / 2) b.1 b.2.val) ≤ r / 16
  gamma : ℝ → X
  gammaX : ℝ → X
  gamma_mem : ∀ t, gamma t ∈ K
  gammaX_mem : ∀ t, gammaX t ∈ K
  gamma_weak : ∀ t, WeakTendsto (fun a => (R.coarsen O.partition hc).curve
    (Colouring.ofIndex (O.familySubdivision data).partition
      ((O.familySubdivision data).values (O.familyValues F data))
      (fun k => O.familyValues_mem F data ((O.familySubdivision data).labelEquiv.symm k)))
    (F.colouring a) t) (ω : Filter A) (gamma t)
  gammaX_weak : ∀ t, WeakTendsto (fun a => (R.coarsen O.partition hc).curve
    (Colouring.const x) (F.colouring a) t) (ω : Filter A) (gammaX t)
  gamma_lip : LipschitzOnWith 1 gamma (Icc (0 : ℝ) 1)
  gammaX_lip : LipschitzOnWith 1 gammaX (Icc (0 : ℝ) 1)

namespace ColourFamily
/-- The selected data and both actual weak curves, with no extra premises. -/
theorem exists_deformationData (F : ColourFamily K O.partition A) (R : ColourResponse K)
    (hw : WeaklyCompact K) (hc : Convex ℝ K) (hd : Metric.diam K = 1)
    (x : K) (ω : Ultrafilter A) (η : Fin O.partition.size → Ultrafilter A)
    (r : ℝ) (hr : 0 < r) (hflat : ∀ i, F.FlatAlong R (η i) r)
    (hweak : ∀ i, WeakTendsto (fun a => F.values a i) (η i : Filter A) x.val)
    {τ : ℝ} (hτ : 0 < τ) : Nonempty (FamilyDeformationData F R hc x ω r τ) := by
  obtain ⟨Φ, hΦK, hΦweak, _, d, hlegal, hm, hb⟩ :=
    F.exists_surface_test_subdivision O R hw hc hd x ω η r hr hflat hweak hτ
  let D := O.familySubdivision d
  let v := O.familyValues F d
  have hv : ∀ b, v b ∈ K := O.familyValues_mem F d
  obtain ⟨γ, hγK, hγ, hγlip⟩ := exists_weak_response_curve_lipschitz hw hd
    (fun _ : A => R.coarsen O.partition hc)
    (fun _ => Colouring.ofIndex D.partition (D.values v) (fun k => hv (D.labelEquiv.symm k)))
    F.colouring ω
  obtain ⟨γx, hγxK, hγx, hγxlip⟩ := exists_weak_response_curve_lipschitz hw hd
    (fun _ : A => R.coarsen O.partition hc) (fun _ => Colouring.const x) F.colouring ω
  exact ⟨{
    surface := Φ
    surface_mem := hΦK
    surface_weak := hΦweak
    data := d
    legal := hlegal
    mean_close := hm
    budget := hb
    gamma := γ
    gammaX := γx
    gamma_mem := hγK
    gammaX_mem := hγxK
    gamma_weak := hγ
    gammaX_weak := hγx
    gamma_lip := hγlip
    gammaX_lip := hγxlip }⟩
end ColourFamily

namespace FamilyDeformationData
variable {F : ColourFamily K O.partition A} {R : ColourResponse K} {hc : Convex ℝ K}
    {x : K} {ω : Ultrafilter A} {r τ : ℝ} (B : FamilyDeformationData F R hc x ω r τ)

abbrev subdivision := O.familySubdivision B.data
abbrev values := O.familyValues F B.data
abbrev Label := B.subdivision.Label

def candidate (b : B.Label) : A := (B.data b.1).indices.get b.2
def error (b : B.Label) : ℝ := O.partition.childError (r / 2) b.1 b.2.val
def left (b : B.Label) : ℝ :=
  weightedCut (B.subdivision.left b.1) (B.subdivision.right b.1) (B.subdivision.weights b.1) b.2.val
def right (b : B.Label) : ℝ :=
  weightedCut (B.subdivision.left b.1) (B.subdivision.right b.1) (B.subdivision.weights b.1) (b.2.val + 1)

/-- Uniform closeness, with the exact geometric mesh allowance. -/
theorem close (δ : ℝ) (hτ : 0 ≤ τ)
    (hmesh : ∀ i : Fin O.partition.size, O.cut (i.val + 1) - O.cut i.val ≤ δ) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖B.gamma t - B.gammaX t‖ ≤ δ + τ :=
  F.response_curves_close B.subdivision R hc ω B.values (O.familyValues_mem F B.data)
    x δ τ hτ (fun i => (B.mean_close i).le) hmesh B.gamma B.gammaX
    B.gamma_weak B.gammaX_weak B.gamma_lip B.gammaX_lip

end FamilyDeformationData
end Publication9
