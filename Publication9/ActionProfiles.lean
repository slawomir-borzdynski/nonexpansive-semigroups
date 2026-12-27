module

public import Publication9.Basic

/-! Translation of the flat distance profiles used in the action branch. -/

@[expose] public section
noncomputable section
open Set Filter Topology

namespace Publication9
variable {S : Type} [Semigroup S]

def LeftTranslate (s : S) (ω : Ultrafilter S) : Ultrafilter S :=
  Ultrafilter.map (fun t => s * t) ω

theorem tendsto_leftTranslate_iff {Y : Type*} (f : S → Y) (s : S)
    (η : Ultrafilter S) (l : Filter Y) :
    Tendsto f (LeftTranslate s η : Filter S) l ↔
      Tendsto (fun r => f (s * r)) (η : Filter S) l := by
  unfold LeftTranslate Filter.Tendsto
  rw [Ultrafilter.coe_map, Filter.map_map]
  rfl

theorem leftTranslate_mem {L : Set (Ultrafilter S)}
    (hsurj : ∀ s, LeftTranslate s '' L = L) {η : Ultrafilter S} (hη : η ∈ L) (s : S) :
    LeftTranslate s η ∈ L := by
  rw [← hsurj s]
  exact ⟨η, hη, rfl⟩

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

def FlatProfiles (T : NonexpansiveAction S K)
    (L : Set (Ultrafilter S)) (x : X) (ρ : ℝ) : Prop :=
  ∀ η ∈ L, ∀ p ∈ K,
    Tendsto (fun t => ‖T.map t x - p‖) (η : Filter S) (𝓝 ρ)

omit [NormedSpace ℝ X] in
theorem FlatProfiles.tendsto_left_mul {T : NonexpansiveAction S K}
    {L : Set (Ultrafilter S)} {x : X} {ρ : ℝ} (hflat : FlatProfiles T L x ρ)
    (hsurj : ∀ s, LeftTranslate s '' L = L) {η : Ultrafilter S} (hη : η ∈ L)
    (s : S) {p : X} (hp : p ∈ K) :
    Tendsto (fun r => ‖T.map (s * r) x - p‖) (η : Filter S) (𝓝 ρ) := by
  exact (tendsto_leftTranslate_iff (fun r => ‖T.map r x - p‖) s η (𝓝 ρ)).mp
    (hflat _ (leftTranslate_mem hsurj hη s) p hp)

theorem weakReturn_left_mul {T : NonexpansiveAction S K} {x : X}
    {ω η : Ultrafilter S} (a : S) (hmap : LeftTranslate a η = ω)
    (hreturn : WeakTendsto (fun r => T.map r x) (ω : Filter S) x) :
    WeakTendsto (fun r => T.map (a * r) x) (η : Filter S) x := by
  unfold WeakTendsto at *
  apply (tendsto_leftTranslate_iff (fun r => toWeakSpace ℝ X (T.map r x)) a η
    (𝓝 (toWeakSpace ℝ X x))).mp
  rw [hmap]
  exact hreturn

end Publication9
