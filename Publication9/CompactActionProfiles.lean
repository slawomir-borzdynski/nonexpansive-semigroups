module

public import Publication9.UltrafilterDistanceProfiles

/-! Abstract compact families of convex profiles, separating the two AR cases. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9
variable {S X Y : Type} [Semigroup S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace Y] [T2Space Y]

/-- The sublevel-set minimality principle also allows relative continuity. -/
theorem MinimalInvariant.convex_function_constant {K : Set X}
    {T : NonexpansiveAction S K} (hmin : MinimalInvariant T) (hk : IsClosed K)
    (f : X → ℝ) (hf : ContinuousOn f K) (hconv : ConvexOn ℝ K f)
    (hdecr : ∀ s p, p ∈ K → f (T.map s p) ≤ f p) :
    ∀ p ∈ K, ∀ q ∈ K, f p = f q := by
  have hle (p : X) (hp : p ∈ K) (q : X) (hq : q ∈ K) : f p ≤ f q := by
    have heq : {z | z ∈ K ∧ f z ≤ f q} = K := by
      apply hmin {z | z ∈ K ∧ f z ≤ f q} (fun _ hz => hz.1) ⟨q, hq, le_refl (f q)⟩
      · exact hf.preimage_isClosed_of_isClosed hk isClosed_Iic
      · exact hconv.convex_le _
      · intro s z hz
        exact ⟨T.mapsTo s hz.1, (hdecr s z hz.1).trans hz.2⟩
    exact (show p ∈ {z | z ∈ K ∧ f z ≤ f q} from heq.symm ▸ hp).2
  exact fun p hp q hq => le_antisymm (hle p hp q hq) (hle q hq p hp)

/-- A family with the analytic properties of ultrafilter orbit distances. -/
structure CompactActionProfiles {K : Set X} (T : NonexpansiveAction S K)
    (A : S → Y → Y) (L : Set Y) (D : ℝ) where
  profile : Y → X → ℝ
  continuous : ∀ p, Continuous (fun ω => profile ω p)
  lipschitz : ∀ ω, LipschitzWith 1 (profile ω)
  convex : ∀ ω ∈ L, ConvexOn ℝ K (profile ω)
  nonneg : ∀ ω ∈ L, ∀ p ∈ K, 0 ≤ profile ω p
  upper : ∀ ω ∈ L, ∀ p ∈ K, profile ω p ≤ D
  shift : ∀ s ω, ω ∈ L → ∀ p ∈ K, profile (A s ω) (T.map s p) ≤ profile ω p

namespace CompactActionProfiles
variable {K : Set X} {T : NonexpansiveAction S K} {A : S → Y → Y}
  {L : Set Y} {D : ℝ} (F : CompactActionProfiles T A L D)

theorem constant_of_point_independent (hL : MinimalCompactAction A L) (hne : K.Nonempty)
    (hi : ∀ ω ∈ L, ∀ p ∈ K, ∀ q ∈ K, F.profile ω p = F.profile ω q) :
    ∃ r : ℝ, ∀ ω ∈ L, ∀ p ∈ K, F.profile ω p = r := by
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨ω₀, hω₀⟩ := hL.1
  have hdecr : ∀ s ω, ω ∈ L → F.profile (A s ω) p₀ ≤ F.profile ω p₀ := by
    intro s ω hω
    rw [hi (A s ω) (hL.2.2.1 s hω) p₀ hp₀ (T.map s p₀) (T.mapsTo s hp₀)]
    exact F.shift s ω hω p₀ hp₀
  have hc := hL.eq_of_nonincreasing (F.continuous p₀) hdecr
  exact ⟨F.profile ω₀ p₀, fun ω hω p hp =>
    (hi ω hω p hp p₀ hp₀).trans (hc ω hω ω₀ hω₀)⟩

end CompactActionProfiles
end Publication9
