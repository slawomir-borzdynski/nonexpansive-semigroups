module

public import Publication9.Basic

/-! Wspólny maksymizator z lematu 2.1(a) w Main-2026-12-22.tex. -/

@[expose] public section
noncomputable section
open Set
namespace Publication9.Revision20261222

/-- Lemat 2.1(a) w postaci parametrycznej. Ciągłość w parametrze odpowiada
topologii zbieżności punktowej. Argument ze środkami pochodzi z RcProfiles. -/
theorem exists_constant_of_compact_max {V Y : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace Y] {K : Set V} {L : Set Y} (hne : K.Nonempty)
    (hk : IsCompact L) (f : Y → V → ℝ) (r : ℝ)
    (hcont : ∀ p ∈ K, ContinuousOn (fun w => f w p) L)
    (hconv : ∀ w ∈ L, ConvexOn ℝ K (f w))
    (hub : ∀ w ∈ L, ∀ p ∈ K, f w p ≤ r)
    (hatt : ∀ p ∈ K, ∃ w ∈ L, f w p = r) :
    ∃ w ∈ L, ∀ p ∈ K, f w p = r := by
  classical
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨w₀, hw₀, _⟩ := hatt p₀ hp₀
  have hc := (hconv w₀ hw₀).1
  -- Dla skończonego zbioru punktów wystarczy jeden test w K.
  have test (B : Finset K) : ∃ z ∈ K, ∀ w ∈ L, f w z = r → ∀ p ∈ B, f w p = r := by
    induction B using Finset.induction_on with
    | empty => exact ⟨p₀, hp₀, fun _ _ _ p hp => by simp at hp⟩
    | @insert p B _ ih =>
      obtain ⟨z, hz, htest⟩ := ih
      have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
      have hs : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
      refine ⟨_, hc p.property hz hh hh hs, ?_⟩
      intro w hw heq q hq
      have h := (hconv w hw).2 p.property hz hh hh hs
      rw [heq] at h
      simp only [smul_eq_mul] at h
      have hp := hub w hw p p.property
      have hz' := hub w hw z hz
      obtain rfl | hq := Finset.mem_insert.mp hq
      · linarith
      · exact htest w hw (by linarith) q hq
  let : CompactSpace L := isCompact_iff_compactSpace.mp hk
  have hclosed (p : K) : IsClosed {w : L | f w p = r} :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp (hcont p p.property)) continuous_const
  obtain ⟨w, _, hw⟩ := isCompact_univ.inter_iInter_nonempty
    (fun p : K => {w : L | f w p = r}) hclosed (fun B => by
      obtain ⟨z, hz, htest⟩ := test B
      obtain ⟨w, hw, heq⟩ := hatt z hz
      exact ⟨⟨w, hw⟩, mem_univ _, mem_iInter.mpr fun p =>
        mem_iInter.mpr fun hp => htest w hw heq p hp⟩)
  exact ⟨w, w.property, fun p hp => mem_iInter.mp hw ⟨p, hp⟩⟩

end Publication9.Revision20261222
