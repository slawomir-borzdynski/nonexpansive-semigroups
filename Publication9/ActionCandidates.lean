module

public import Publication9.ActionProfiles
public import Publication9.CompactDistanceProfiles

/-! A single action candidate for supplied compact test sets and finite history.
The prediction compact and the adaptive list of weights are separate steps. -/

@[expose] public section
noncomputable section
open Set Filter Topology

namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Semigroup S]
    {K : Set X} {T : NonexpansiveAction S K} {L : Set (Ultrafilter S)} {x : X} {ρ : ℝ}

/-- All constraints on a candidate hold on one event of η, including weak return. -/
theorem eventually_action_candidate {ι : Type}
    (hsurj : ∀ s, LeftTranslate s '' L = L) (hflat : FlatProfiles T L x ρ)
    {ω η : Ultrafilter S} (hη : η ∈ L) (a g : S) (hmap : LeftTranslate a η = ω)
    (hreturn : WeakTendsto (fun r => T.map r x) (ω : Filter S) x)
    {Q C : Set X} (hQ : IsCompact Q) (hQne : Q.Nonempty) (hQK : Q ⊆ K)
    (hC : IsCompact C) (hCK : C ⊆ K)
    (J : Finset ι) (h : ι → S) (m : ι → X) (hm : ∀ j ∈ J, m j ∈ K)
    (E : Finset X) (hE : ∀ p ∈ E, p ∈ K)
    {U : Set (WeakSpace ℝ X)} (hU : U ∈ 𝓝 (toWeakSpace ℝ X x))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in (η : Filter S),
      toWeakSpace ℝ X (T.map (a * r) x) ∈ U ∧
      ρ - ε < Metric.infDist (T.map (g * r) x) Q ∧
      (∀ p ∈ C, ‖T.map (g * r) x - p‖ < ρ + ε) ∧
      (∀ j ∈ J, ‖m j - T.map (h j * r) x‖ < ρ + ε) ∧
      (∀ p ∈ E, ‖T.map (a * r) x - p‖ < ρ + ε) := by
  have hw := (weakReturn_left_mul a hmap hreturn) hU
  have hsep := eventually_infDist_gt (fun r => T.map (g * r) x) (η : Filter S)
    hQ hQne ρ (fun p hp => hflat.tendsto_left_mul hsurj hη g (hQK hp)) hε
  have hcurve := eventually_norm_profile_bounds (fun r => T.map (g * r) x) (η : Filter S)
    hC ρ (fun p hp => hflat.tendsto_left_mul hsurj hη g (hCK hp)) hε
  have hmeans : ∀ᶠ r in (η : Filter S), ∀ j ∈ J, ‖m j - T.map (h j * r) x‖ < ρ + ε := by
    apply J.eventually_all.mpr
    intro j hj
    have ht := hflat.tendsto_left_mul hsurj hη (h j) (hm j hj)
    have he := (tendsto_order.mp ht).2 (ρ + ε) (by linarith)
    simpa only [norm_sub_rev] using he
  have hcolours : ∀ᶠ r in (η : Filter S), ∀ p ∈ E, ‖T.map (a * r) x - p‖ < ρ + ε := by
    apply E.eventually_all.mpr
    intro p hp
    exact (tendsto_order.mp (hflat.tendsto_left_mul hsurj hη a (hE p hp))).2
      (ρ + ε) (by linarith)
  filter_upwards [hw, hsep, hcurve, hmeans, hcolours] with r hrU hrQ hrC hrm hrE
  aesop

/-- The nonempty ultrafilter event supplies an actual candidate parameter. -/
theorem exists_action_candidate {ι : Type}
    (hsurj : ∀ s, LeftTranslate s '' L = L) (hflat : FlatProfiles T L x ρ)
    {ω : Ultrafilter S} (hω : ω ∈ L) (a g : S)
    (hreturn : WeakTendsto (fun r => T.map r x) (ω : Filter S) x)
    {Q C : Set X} (hQ : IsCompact Q) (hQne : Q.Nonempty) (hQK : Q ⊆ K)
    (hC : IsCompact C) (hCK : C ⊆ K)
    (J : Finset ι) (h : ι → S) (m : ι → X) (hm : ∀ j ∈ J, m j ∈ K)
    (E : Finset X) (hE : ∀ p ∈ E, p ∈ K)
    {U : Set (WeakSpace ℝ X)} (hU : U ∈ 𝓝 (toWeakSpace ℝ X x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : S, toWeakSpace ℝ X (T.map (a * r) x) ∈ U ∧
      ρ - ε < Metric.infDist (T.map (g * r) x) Q ∧
      (∀ p ∈ C, ‖T.map (g * r) x - p‖ < ρ + ε) ∧
      (∀ j ∈ J, ‖m j - T.map (h j * r) x‖ < ρ + ε) ∧
      (∀ p ∈ E, ‖T.map (a * r) x - p‖ < ρ + ε) := by
  have hpre : ω ∈ LeftTranslate a '' L := (hsurj a).symm ▸ hω
  obtain ⟨η, hη, hmap⟩ := hpre
  exact Filter.nonempty_of_mem (eventually_action_candidate hsurj hflat hη a g hmap hreturn
    hQ hQne hQK hC hCK J h m hm E hE hU hε)

/-- Specialise the compact upper-test set to the whole response curve. -/
theorem exists_action_curve_candidate {ι : Type}
    (hsurj : ∀ s, LeftTranslate s '' L = L) (hflat : FlatProfiles T L x ρ)
    {ω : Ultrafilter S} (hω : ω ∈ L) (a g : S)
    (hreturn : WeakTendsto (fun r => T.map r x) (ω : Filter S) x)
    {Q : Set X} (hQ : IsCompact Q) (hQne : Q.Nonempty) (hQK : Q ⊆ K)
    (Γ : ℝ → X) (hΓ : ContinuousOn Γ (Icc (0 : ℝ) 1))
    (hΓK : MapsTo Γ (Icc (0 : ℝ) 1) K)
    (J : Finset ι) (h : ι → S) (m : ι → X) (hm : ∀ j ∈ J, m j ∈ K)
    (E : Finset X) (hE : ∀ p ∈ E, p ∈ K)
    {U : Set (WeakSpace ℝ X)} (hU : U ∈ 𝓝 (toWeakSpace ℝ X x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : S, toWeakSpace ℝ X (T.map (a * r) x) ∈ U ∧
      ρ - ε < Metric.infDist (T.map (g * r) x) Q ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖T.map (g * r) x - Γ t‖ < ρ + ε) ∧
      (∀ j ∈ J, ‖m j - T.map (h j * r) x‖ < ρ + ε) ∧
      (∀ p ∈ E, ‖T.map (a * r) x - p‖ < ρ + ε) := by
  obtain ⟨r, hrU, hrQ, hrC, hrm, hrE⟩ := exists_action_candidate hsurj hflat hω a g hreturn
    hQ hQne hQK (isCompact_Icc.image_of_continuousOn hΓ)
    (by rintro _ ⟨t, ht, rfl⟩; exact hΓK ht) J h m hm E hE hU hε
  exact ⟨r, hrU, hrQ, fun t ht => hrC _ ⟨t, ht, rfl⟩, hrm, hrE⟩

end Publication9
