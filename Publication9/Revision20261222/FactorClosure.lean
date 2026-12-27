module

public import Publication9.Basic

/-! Twierdzenie 4.3, wiersz 427 w Main-2026-12-22.tex.
Przedłużenie pierwszego odwzorowania faktoryzacji do domknięcia. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

section Extension
variable {X Y : Type} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    {A : Set X} {D : Set Y} {W : X → Y}

theorem exists_nonexpansive_extension (hW : LipschitzOnWith 1 W A)
    (hm : MapsTo W A D) (hd : IsClosed D) :
    ∃ F : X → Y, EqOn F W A ∧ LipschitzOnWith 1 F (closure A) ∧ MapsTo F (closure A) D := by
  classical
  choose v hv ht using fun x : closure A => mem_closure_iff_seq_limit.mp x.property
  have hlim (x : closure A) : CauchySeq (W ∘ v x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (ht x).cauchySeq ε hε
    refine ⟨N, fun m hm' n hn => ?_⟩
    exact (hW.dist_le_mul _ (hv x m) _ (hv x n)).trans_lt (by simpa using hN m hm' n hn)
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hlim x)
  let F (x : X) := if hx : x ∈ closure A then g ⟨x, hx⟩ else W x
  have hF (x : closure A) : F x = g x := by simp [F]
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x hx
    let y : closure A := ⟨x, subset_closure hx⟩
    rw [hF ⟨x, subset_closure hx⟩]
    have hcont := hW.continuousOn x hx
    exact tendsto_nhds_unique (hg y)
      (hcont.tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨ht y, Eventually.of_forall (hv y)⟩))
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [hF ⟨x, hx⟩, hF ⟨y, hy⟩]
    apply le_of_tendsto_of_tendsto ((hg ⟨x, hx⟩).dist (hg ⟨y, hy⟩))
      (((ht ⟨x, hx⟩).dist (ht ⟨y, hy⟩)).const_mul _)
    exact Eventually.of_forall fun n => hW.dist_le_mul _ (hv _ n) _ (hv _ n)
  · intro x hx
    rw [hF ⟨x, hx⟩]
    exact hd.mem_of_tendsto (hg ⟨x, hx⟩) (Eventually.of_forall fun n => hm (hv _ n))

theorem factor_closure {L : Y → X} {f : X → X}
    (hW : LipschitzOnWith 1 W A) (hm : MapsTo W A D) (hd : IsClosed D)
    (hL : ContinuousOn L D) (hf : ContinuousOn f (closure A)) (he : EqOn f (L ∘ W) A) :
    ∃ F : X → Y, EqOn F W A ∧ LipschitzOnWith 1 F (closure A) ∧
      MapsTo F (closure A) D ∧ EqOn f (L ∘ F) (closure A) := by
  obtain ⟨F, hF, hl, hD⟩ := exists_nonexpansive_extension hW hm hd
  refine ⟨F, hF, hl, hD, ?_⟩
  have he' : EqOn f (L ∘ F) A := fun _ hx => (he hx).trans (congrArg L (hF hx).symm)
  exact he'.of_subset_closure hf (hL.comp hl.continuousOn hD) subset_closure Subset.rfl

end Extension

variable {X Y S : Type} [NormedAddCommGroup X] [Semigroup S]
    [MetricSpace Y] [CompleteSpace Y] {C A : Set X} {D : Set Y}

theorem action_factor_closure (T : NonexpansiveAction S C) (d : S)
    (hC : IsClosed C) (ha : A ⊆ C) {W : X → Y} {L : Y → X}
    (hW : LipschitzOnWith 1 W A) (hm : MapsTo W A D) (hd : IsClosed D)
    (hL : LipschitzOnWith 1 L D) (he : EqOn (T.map d) (L ∘ W) A) :
    ∃ F : X → Y, EqOn F W A ∧ LipschitzOnWith 1 F (closure A) ∧
      MapsTo F (closure A) D ∧ EqOn (T.map d) (L ∘ F) (closure A) := by
  have ht : LipschitzOnWith 1 (T.map d) C := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simpa [dist_eq_norm] using T.nonexpansive d _ hx _ hy
  exact factor_closure hW hm hd hL.continuousOn
    (ht.continuousOn.mono (closure_minimal ha hC)) he

end Publication9.Revision20261222
