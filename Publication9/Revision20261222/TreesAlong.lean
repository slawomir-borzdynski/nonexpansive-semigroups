module

public import Publication9.Revision20261222.TreeTestContinuity
public import Publication9.Revision20261222.AdaptiveSelection

/-! Lemat 3.5, koniec kroku 1 (Main-2026-12-22.tex, wiersze 293–313). -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {S X E : Type} [NormedAddCommGroup X] {C : Set X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  {A : S → Set X} {L : S → Set (Ultrafilter C)}

/-- Filtr otoczeń względem Π_s(ℓ) zachowuje równocześnie obie współrzędne.
Dla każdego H wybieramy ciąg osobno. -/
theorem TreeTest.roots_of_closure {s : S} {η ν : Ultrafilter C}
    {l : List (TreeTest C E (n + 1))} {F : TreeTest C E (n + 1)}
    (hf : F ∈ l) (hp : (η, ν) ∈ closure (TreePairTests A L n s l))
    (hν : ∀ᶠ μ in 𝓝[L s] ν, ‖F.value μ - F.value ν‖ ≤ Metric.diam C) :
    F.roots (n + 1) η := by
  let P := TreePairTests A L n s l
  let p := 𝓝[P] (η, ν)
  let : p.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hp
  have ha : Tendsto Prod.fst p (𝓝 η) := continuous_fst.continuousWithinAt
  have hb : Tendsto Prod.snd p (𝓝 ν) := continuous_snd.continuousWithinAt
  have hP : ∀ᶠ q in p, q ∈ P := self_mem_nhdsWithin
  have h₁ : WeakTendsto (fun q => F.value q.1) p (F.value η) :=
    (F.continuous_value.tendsto η).comp ha
  have h₂ : WeakTendsto (fun q => F.value q.2) p (F.value ν) :=
    (F.continuous_value.tendsto ν).comp hb
  have he : ‖F.value η - F.value ν‖ ≤ Metric.diam C :=
    norm_sub_le_of_weakTendsto h₁ h₂ (hP.mono fun _ h => (h.2.2 F hf).2)
  have ht : Tendsto Prod.snd p (𝓝[L s] ν) :=
    tendsto_nhdsWithin_iff.mpr ⟨hb, hP.mono fun _ h => h.2.1⟩
  intro H hH
  let B := {q : Ultrafilter C × Ultrafilter C |
    ‖F.value q.1 - F.value η‖ ≤ 3 * Metric.diam C ∧
    HasTree univ (F.f '' H) (3 * Metric.diam C) n (F.value q.1)}
  have hB : B ∈ p := by
    have hh : ∀ᶠ q in p, H ∈ q.1 := ha ((ultrafilter_isOpen_basic H).mem_nhds hH)
    change ∀ᶠ q in p, q ∈ B
    filter_upwards [hP, ht.eventually hν, hh] with q hq hqν hqH
    obtain ⟨hr, hd⟩ := hq.2.2 F hf
    refine ⟨?_, hr H hqH⟩
    have h₃ := norm_sub_le_norm_sub_add_norm_sub (F.value q.1) (F.value q.2) (F.value η)
    have h₄ := norm_sub_le_norm_sub_add_norm_sub (F.value q.2) (F.value ν) (F.value η)
    rw [norm_sub_rev (F.value ν) (F.value η)] at h₄
    linarith
  have hmem (μ : Ultrafilter C) : F.value μ ∈ F.K :=
    (F.compact.exists_weak_ultrafilter_limit F.f F.values μ).choose_spec.1
  obtain ⟨b, hb', hw⟩ := weakly_convergent_selection F.compact (fun q : Ultrafilter C × Ultrafilter C => hmem q.1)
    h₁ (fun _ => B) (fun _ => hB)
  exact .node (mem_univ _) _ hw (fun i => (hb' i).1) (fun i => (hb' i).2)

theorem TreeTest.roots_zero (F : TreeTest C E 0) (ν : Ultrafilter C) :
    F.roots 0 ν := by
  intro H hH
  obtain ⟨x, hx⟩ := Filter.nonempty_of_mem (show H ∈ (ν : Filter C) from hH)
  have he : ‖F.value ν - F.f x‖ ≤ 0 := by
    apply norm_sub_le_of_weakTendsto (F.limit ν)
      (show WeakTendsto (fun _ : C => F.f x) (ν : Filter C) (F.f x) from tendsto_const_nhds)
    exact Eventually.of_forall fun y => by simpa only [Nat.cast_zero, zero_mul] using F.lip y x
  exact .leaf (mem_univ _) ⟨x, hx, (sub_eq_zero.mp (norm_le_zero_iff.mp he)).symm⟩

variable [NormedSpace ℝ X] [Monoid S] {T : NonexpansiveAction S C}

theorem TreesAlong.succ (ht : TreesAlong E n L)
    (hc : Convex ℝ C) (hb : Bornology.IsBounded C) (hδ : 0 < Metric.diam C)
    (hA : ClosedConvexFamily T A) (hs : L ≤ fun s => beta (Subtype.val ⁻¹' A s))
    (hL : MinimalFamily (liftAction (onDomain T)) L) :
    ∃ V ≤ (fun s => beta (Subtype.val ⁻¹' A s)), MinimalFamily (liftAction (onDomain T)) V ∧
      TreesAlong E (n + 1) V := by
  obtain ⟨V, hV, hm, hl⟩ := exists_treePairFamily hc hb hA hs hL ht
  refine ⟨V, hV, hm, ?_⟩
  intro s l
  obtain ⟨ν, hν, hw⟩ := exists_treeTest_neighborhood (hL.1.compact s) (hL.1.nonempty s) l hδ
  obtain ⟨η, hη, hp⟩ := hl s ν hν
  exact ⟨η, hη, fun F hf => TreeTest.roots_of_closure hf (hp l) (hw.mono fun _ h => h F hf)⟩

/-- Dla każdego n rodzina jest wybierana przed składową i listą testów. -/
theorem exists_treesAlong (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hc : Convex ℝ C) (hb : Bornology.IsBounded C) (hδ : 0 < Metric.diam C)
    (hA : ClosedConvexFamily T A) (n : ℕ) :
    ∃ L ≤ (fun s => beta (Subtype.val ⁻¹' A s)), MinimalFamily (liftAction (onDomain T)) L ∧
      TreesAlong E n L := by
  induction n with
  | zero =>
    have hβ : CompactFamily (liftAction (onDomain T))
        (fun s => beta (Subtype.val ⁻¹' A s)) := by
      refine beta_compactFamily (A := fun s => Subtype.val ⁻¹' A s) ?_ ⟨?_, ?_⟩
      · intro s
        obtain ⟨x, hx⟩ := hA.nonempty s
        exact ⟨⟨x, hA.inside s hx⟩, hx⟩
      · exact fun s t _ hx => hA.subset s t hx
      · exact fun s t _ hx => hA.maps s t hx
    obtain ⟨M, hM, hm⟩ := exists_minimalFamily hβ
    refine ⟨M, hM, hm, ?_⟩
    intro s l
    obtain ⟨ν, hν⟩ := hm.1.nonempty s
    exact ⟨ν, hν, fun F _ => F.roots_zero ν⟩
  | succ n ih =>
    obtain ⟨M, hM, hm, ht⟩ := ih
    exact ht.succ hc hb hδ hA hM hm

end Publication9.Revision20261222
