module

public import Publication9.SwitchedColourings
public import Publication9.OpenAICompatibility

/-! Pointwise weak ultrafilter limits in a weakly compact domain.
Pointwise limits are selected in R26.11.1; R26.11.2 transfers Lipschitz bounds. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped NNReal

namespace Publication9
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Weak compactness gives an actual weak limit along every ultrafilter. -/
theorem WeaklyCompact.exists_weak_ultrafilter_limit {ι : Type} {K : Set X}
    (hK : WeaklyCompact K) (f : ι → X) (hf : ∀ i, f i ∈ K) (ω : Ultrafilter ι) :
    ∃ x ∈ K, WeakTendsto f (ω : Filter ι) x := by
  have hmap : Filter.map (fun i => toWeakSpace ℝ X (f i)) (ω : Filter ι) ≤
      𝓟 (toWeakSpace ℝ X '' K) := by
    rw [Filter.le_principal_iff]
    change ∀ᶠ i in (ω : Filter ι), toWeakSpace ℝ X (f i) ∈ toWeakSpace ℝ X '' K
    exact Eventually.of_forall (fun i => ⟨f i, hf i, rfl⟩)
  obtain ⟨_, ⟨x, hx, rfl⟩, hlim⟩ :=
    (show IsCompact _ from hK).ultrafilter_le_nhds
      (Ultrafilter.map (fun i => toWeakSpace ℝ X (f i)) ω) hmap
  exact ⟨x, hx, hlim⟩

/-- One function selects all pointwise weak limits along the same ultrafilter. -/
theorem exists_pointwise_weak_ultrafilter_limit {ι τ : Type} {K : Set X}
    (hK : WeaklyCompact K) (f : ι → τ → X) (hf : ∀ i t, f i t ∈ K)
    (ω : Ultrafilter ι) :
    ∃ Γ : τ → X, (∀ t, Γ t ∈ K) ∧
      ∀ t, WeakTendsto (fun i => f i t) (ω : Filter ι) (Γ t) := by
  choose Γ hΓ hlim using fun t =>
    hK.exists_weak_ultrafilter_limit (fun i => f i t) (fun i => hf i t) ω
  exact ⟨Γ, hΓ, hlim⟩

/-- Existence and K-valuedness of the response-curve limit in Main.tex.
No weak continuity of any response is assumed. -/
theorem exists_weak_response_curve {ι : Type} {K : Set X} (hK : WeaklyCompact K)
    (R : ι → ColourResponse K) (F G : ι → Colouring K) (ω : Ultrafilter ι) :
    ∃ Γ : ℝ → X, (∀ t, Γ t ∈ K) ∧
      ∀ t, WeakTendsto (fun i => (R i).curve (F i) (G i) t) (ω : Filter ι) (Γ t) := by
  exact exists_pointwise_weak_ultrafilter_limit hK
    (fun i t => (R i).curve (F i) (G i) t)
    (fun i t => (R i).curve_mem (F i) (G i) t) ω

/-- A weak limit preserves an eventual upper bound on the norm. -/
theorem norm_le_of_weakTendsto {ι : Type} {l : Filter ι} [l.NeBot]
    {f : ι → X} {x : X} {r : ℝ} (h : WeakTendsto f l x)
    (hb : ∀ᶠ i in l, ‖f i‖ ≤ r) : ‖x‖ ≤ r := by
  have hh := (OAI.ReflexiveFixedPoints.weaklyClosed_closedBall (0 : X) r).mem_of_tendsto h
    (hb.mono (fun i hi => ⟨f i, by simpa only [Metric.mem_closedBall, dist_zero_right] using hi, rfl⟩))
  obtain ⟨z, hz, heq⟩ := hh
  have hzx : z = x := (toWeakSpace ℝ X).injective heq
  simpa only [hzx, Metric.mem_closedBall, dist_zero_right] using hz

/-- The uniform norm bound for differences passes to simultaneous weak limits. -/
theorem norm_sub_le_of_weakTendsto {ι : Type} {l : Filter ι} [l.NeBot]
    {f g : ι → X} {x y : X} {r : ℝ}
    (hf : WeakTendsto f l x) (hg : WeakTendsto g l y)
    (hb : ∀ᶠ i in l, ‖f i - g i‖ ≤ r) : ‖x - y‖ ≤ r := by
  apply norm_le_of_weakTendsto (f := fun i => f i - g i) _ hb
  change Tendsto (fun i => toWeakSpace ℝ X (f i)) l (𝓝 (toWeakSpace ℝ X x)) at hf
  change Tendsto (fun i => toWeakSpace ℝ X (g i)) l (𝓝 (toWeakSpace ℝ X y)) at hg
  change Tendsto (fun i => toWeakSpace ℝ X (f i - g i)) l (𝓝 (toWeakSpace ℝ X (x - y)))
  simpa only [map_sub] using hf.sub hg

/-- Pointwise weak limits inherit a common Lipschitz bound. -/
theorem lipschitzOnWith_of_pointwise_weakTendsto {ι : Type} {l : Filter ι} [l.NeBot]
    (f : ι → ℝ → X) (Γ : ℝ → X) (M : ℝ≥0) (s : Set ℝ)
    (hf : ∀ i, LipschitzOnWith M (f i) s)
    (hlim : ∀ t ∈ s, WeakTendsto (fun i => f i t) l (Γ t)) :
    LipschitzOnWith M Γ s := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro t ht u hu
  rw [dist_eq_norm]
  exact norm_sub_le_of_weakTendsto (hlim t ht) (hlim u hu)
    (Eventually.of_forall (fun i => by
      simpa only [dist_eq_norm] using (hf i).dist_le_mul t ht u hu))

/-- The weak response curve has the required unit Lipschitz bound. -/
theorem exists_weak_response_curve_lipschitz {ι : Type} {K : Set X}
    (hK : WeaklyCompact K) (hd : Metric.diam K = 1)
    (R : ι → ColourResponse K) (F G : ι → Colouring K) (ω : Ultrafilter ι) :
    ∃ Γ : ℝ → X, (∀ t, Γ t ∈ K) ∧
      (∀ t, WeakTendsto (fun i => (R i).curve (F i) (G i) t) (ω : Filter ι) (Γ t)) ∧
      LipschitzOnWith 1 Γ (Icc (0 : ℝ) 1) := by
  obtain ⟨Γ, hΓ, hlim⟩ := exists_weak_response_curve hK R F G ω
  refine ⟨Γ, hΓ, hlim, ?_⟩
  exact lipschitzOnWith_of_pointwise_weakTendsto _ Γ 1 _
    (fun i => (R i).curve_lipschitzOn_diam_one hd (F i) (G i)) (fun t _ => hlim t)

end Publication9
