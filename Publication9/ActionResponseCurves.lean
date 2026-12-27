module

public import Publication9.OrbitResponses
public import Publication9.WeakCurveLimits

/-! The action branch of the response-curve family in Main.tex.
Only existence, K-valuedness and the unit Lipschitz bound are proved here. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
local infixr:25 " →ₛ " => MeasureTheory.SimpleFunc

namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [Semigroup S] {K : Set X}

/-- The admissible data P,h,g,Λ before forming a response curve. -/
structure ActionResponseData (T : NonexpansiveAction S K) (L : Set (Ultrafilter S)) where
  response : ColourResponse K
  labels : ℝ →ₛ S
  labels_step : IntervalStep labels
  element : S
  orbit : OrbitResponse T response labels labels_step element
  ultrafilter : Ultrafilter S
  ultrafilter_mem : ultrafilter ∈ L

namespace ActionResponseData
variable {T : NonexpansiveAction S K} {L : Set (Ultrafilter S)}

/-- c^ξ(s)=U_{h(s)ξ}x, with the multiplication order of the manuscript. -/
def reference (D : ActionResponseData T L) (x : K) (ξ : S) : Colouring K :=
  orbitColouring T (D.labels.map (fun s => s * ξ)) (D.labels_step.map _) x

/-- One curve before taking its weak ultrafilter limit. -/
def approximation (D : ActionResponseData T L) (x : K) (ξ : S) (t : ℝ) : X :=
  D.response.curve (Colouring.const x) (D.reference x ξ) t

theorem approximation_mem (D : ActionResponseData T L) (x : K) (ξ : S) (t : ℝ) :
    D.approximation x ξ t ∈ K :=
  D.response.curve_mem (Colouring.const x) (D.reference x ξ) t

variable [NormedSpace ℝ X]

/-- Membership uses only the actual curve domain [0,1]; values outside are immaterial. -/
def IsCurve (D : ActionResponseData T L) (x : K) (Γ : ℝ → X) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1,
    WeakTendsto (fun ξ => D.approximation x ξ t) (D.ultrafilter : Filter S) (Γ t)

theorem isCurve_mem (D : ActionResponseData T L) (hw : WeaklyCompact K) (x : K)
    {Γ : ℝ → X} (hΓ : D.IsCurve x Γ) : MapsTo Γ (Icc (0 : ℝ) 1) K := by
  have : T2Space (WeakSpace ℝ X) := OAI.ReflexiveFixedPoints.weakSpaceT2Space
  have hclosed : IsClosed (toWeakSpace ℝ X '' K) := (show IsCompact _ from hw).isClosed
  intro t ht
  have hh := hclosed.mem_of_tendsto (hΓ t ht)
    (Eventually.of_forall (fun ξ =>
      ⟨D.approximation x ξ t, D.approximation_mem x ξ t, rfl⟩))
  obtain ⟨z, hz, heq⟩ := hh
  have heq' : z = Γ t := (toWeakSpace ℝ X).injective heq
  exact heq' ▸ hz

theorem isCurve_lipschitz (D : ActionResponseData T L) (hd : Metric.diam K = 1) (x : K)
    {Γ : ℝ → X} (hΓ : D.IsCurve x Γ) : LipschitzOnWith 1 Γ (Icc (0 : ℝ) 1) := by
  exact lipschitzOnWith_of_pointwise_weakTendsto _ Γ 1 _
    (fun ξ => D.response.curve_lipschitzOn_diam_one hd (Colouring.const x) (D.reference x ξ)) hΓ

theorem exists_curve (D : ActionResponseData T L) (hw : WeaklyCompact K)
    (hd : Metric.diam K = 1) (x : K) :
    ∃ Γ : ℝ → X, MapsTo Γ (Icc (0 : ℝ) 1) K ∧ D.IsCurve x Γ ∧
      LipschitzOnWith 1 Γ (Icc (0 : ℝ) 1) := by
  obtain ⟨Γ, hΓ, hlim, hlip⟩ := exists_weak_response_curve_lipschitz hw hd
    (fun _ : S => D.response) (fun _ => Colouring.const x) (D.reference x) D.ultrafilter
  exact ⟨Γ, fun t _ => hΓ t, fun t _ => hlim t, hlip⟩

variable [CompleteSpace X]

/-- P₀ and h≡g are admissible for every Λ∈L, without an identity in S. -/
def initial (hc : Convex ℝ K) (g : S) (ω : Ultrafilter S) (hω : ω ∈ L) :
    ActionResponseData T L where
  response := ColourResponse.averaging hc
  labels := SimpleFunc.const ℝ g
  labels_step := .const g
  element := g
  orbit := averaging_orbitResponse hc T g
  ultrafilter := ω
  ultrafilter_mem := hω

end ActionResponseData

variable [NormedSpace ℝ X]

/-- The family R in the action branch, with exactly the orbit condition and Λ∈L. -/
def ActionResponseCurves (T : NonexpansiveAction S K) (L : Set (Ultrafilter S)) (x : K) :
    Set (ℝ → X) := {Γ | ∃ D : ActionResponseData T L, D.IsCurve x Γ}

theorem actionResponseCurves_regular (T : NonexpansiveAction S K) (L : Set (Ultrafilter S))
    (hw : WeaklyCompact K) (hd : Metric.diam K = 1) (x : K)
    {Γ : ℝ → X} (hΓ : Γ ∈ ActionResponseCurves T L x) :
    MapsTo Γ (Icc (0 : ℝ) 1) K ∧ LipschitzOnWith 1 Γ (Icc (0 : ℝ) 1) := by
  obtain ⟨D, hD⟩ := hΓ
  exact ⟨D.isCurve_mem hw x hD, D.isCurve_lipschitz hd x hD⟩

theorem actionResponseCurves_nonempty [CompleteSpace X] [Nonempty S]
    (T : NonexpansiveAction S K) (L : Set (Ultrafilter S))
    (hw : WeaklyCompact K) (hc : Convex ℝ K) (hd : Metric.diam K = 1)
    (hL : L.Nonempty) (x : K) : (ActionResponseCurves T L x).Nonempty := by
  obtain ⟨ω, hω⟩ := hL
  let g : S := Classical.choice inferInstance
  let D : ActionResponseData T L := ActionResponseData.initial hc g ω hω
  obtain ⟨Γ, _, hΓ, _⟩ := D.exists_curve hw hd x
  exact ⟨Γ, D, hΓ⟩

end Publication9
