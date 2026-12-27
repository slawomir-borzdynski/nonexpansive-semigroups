module

public import Publication9.AdaptiveAction

/-! Countable subtree reduction for Mazur's theorem for trees.
The convex-successor condition is retained at every selected history. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9
variable {X B : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Norm approximation uses only countably many original convex generators. -/
theorem exists_countable_convex_witness (D : Set X) {x : X}
    (hx : x ∈ WeakClosure (convexHull ℝ D)) :
    ∃ A ⊆ D, A.Countable ∧ x ∈ closure (convexHull ℝ A) := by
  classical
  have hxnorm : x ∈ closure (convexHull ℝ D) := by
    change toWeakSpace ℝ X x ∈ closure (toWeakSpace ℝ X '' convexHull ℝ D) at hx
    rw [← (convex_convexHull ℝ D).toWeakSpace_closure ℝ] at hx
    obtain ⟨y, hy, heq⟩ := hx
    have hyx : y = x := (toWeakSpace ℝ X).injective heq
    simpa only [hyx] using hy
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp hxnorm
  have hex (n : ℕ) : ∃ t : Finset X, (t : Set X) ⊆ D ∧ v n ∈ convexHull ℝ (t : Set X) := by
    have h := hv n
    rw [convexHull_eq_union_convexHull_finite_subsets D] at h
    simp only [mem_iUnion] at h
    obtain ⟨t, hsub, hm⟩ := h
    exact ⟨t, hsub, hm⟩
  choose t hsub hconv using hex
  let A : Set X := ⋃ n : ℕ, (t n : Set X)
  have hAD : A ⊆ D := by
    intro y hy
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    exact hsub n hn
  have hAc : A.Countable := countable_iUnion (fun n => (t n).finite_toSet.countable)
  refine ⟨A, hAD, hAc, isClosed_closure.mem_of_tendsto ht ?_⟩
  exact Eventually.of_forall fun n => subset_closure
    (convexHull_mono (subset_iUnion (fun n : ℕ => (t n : Set X)) n) (hconv n))

/-- The selected witnesses retain actual indices, even when z is not injective. -/
theorem exists_countable_index_witness (z : B → X) (D : Set B) {x : X}
    (hx : x ∈ WeakClosure (convexHull ℝ (z '' D))) :
    ∃ A ⊆ D, A.Countable ∧ x ∈ closure (convexHull ℝ (z '' A)) := by
  classical
  obtain ⟨C, hCsub, hCc, hxC⟩ := exists_countable_convex_witness (z '' D) hx
  have hex (c : C) : ∃ b ∈ D, z b = c.val := hCsub c.property
  choose b hb hz using hex
  letI : Countable C := hCc.to_subtype
  let A : Set B := range b
  have hAD : A ⊆ D := by
    rintro a ⟨c, rfl⟩
    exact hb c
  have hCimage : C ⊆ z '' A := by
    intro c hc
    exact ⟨b ⟨c, hc⟩, mem_range_self _, hz ⟨c, hc⟩⟩
  exact ⟨A, hAD, countable_range b, (closure_mono (convexHull_mono hCimage)) hxC⟩

/-- Countable branching makes the family of all finite legal histories countable. -/
theorem countable_adaptive_legal (allowed : List B → B → Prop)
    (hcount : ∀ l, {b | allowed l b}.Countable) :
    {l | AdaptiveLegal allowed l}.Countable := by
  classical
  have hlevels : ∀ n : ℕ, {l : List B | AdaptiveLegal allowed l ∧ l.length = n}.Countable := by
    intro n
    induction n with
    | zero =>
      apply (Set.finite_singleton ([] : List B)).countable.mono
      intro l hl
      have heq : l = [] := by simpa only [List.length_eq_zero_iff] using hl.2
      exact heq
    | succ n ih =>
      have hc : (⋃ l ∈ {l : List B | AdaptiveLegal allowed l ∧ l.length = n},
          (fun b => l ++ [b]) '' {b | allowed l b}).Countable :=
        ih.biUnion (fun l _ => (hcount l).image (fun b => l ++ [b]))
      apply hc.mono
      intro l ⟨hl, hlen⟩
      cases hl with
      | nil => simp at hlen
      | @snoc l b hl hb =>
        have hlen' : l.length = n := by
          simp only [List.length_append, List.length_singleton] at hlen
          omega
        exact mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨⟨hl, hlen'⟩, ⟨b, hb, rfl⟩⟩⟩
  apply (countable_iUnion hlevels).mono
  intro l hl
  exact mem_iUnion.mpr ⟨l.length, hl, rfl⟩

/-- The full convex-successor hypothesis has a countable subtree witnessing it.
The conclusion gives norm closure of the convex children, hence also weak closure. -/
theorem exists_countable_adaptive_subtree (z : B → X) (L : Set (List B))
    (hempty : [] ∈ L) (x : X)
    (hnext : ∀ l ∈ L,
      x ∈ WeakClosure (convexHull ℝ {y | ∃ b, l ++ [b] ∈ L ∧ z b = y})) :
    ∃ L₀ : Set (List B), L₀.Countable ∧ L₀ ⊆ L ∧ [] ∈ L₀ ∧
      ∀ l ∈ L₀, x ∈ closure (convexHull ℝ {y | ∃ b, l ++ [b] ∈ L₀ ∧ z b = y}) := by
  classical
  have hex (l : List B) : ∃ D : Set B, D.Countable ∧
      (l ∈ L → D ⊆ {b | l ++ [b] ∈ L} ∧ x ∈ closure (convexHull ℝ (z '' D))) := by
    by_cases hl : l ∈ L
    · have h := hnext l hl
      change x ∈ WeakClosure (convexHull ℝ (z '' {b | l ++ [b] ∈ L})) at h
      obtain ⟨D, hsub, hc, hcl⟩ := exists_countable_index_witness z _ h
      exact ⟨D, hc, fun _ => ⟨hsub, hcl⟩⟩
    · exact ⟨∅, countable_empty, fun h => False.elim (hl h)⟩
  choose D hcount hprops using hex
  let allowed (l : List B) (b : B) : Prop := l ++ [b] ∈ L ∧ b ∈ D l
  let L₀ : Set (List B) := {l | AdaptiveLegal allowed l}
  have hsub : L₀ ⊆ L := by
    intro l hl
    cases hl with
    | nil => exact hempty
    | @snoc l b hl hb => exact hb.1
  have hc : L₀.Countable := countable_adaptive_legal allowed
    (fun l => (hcount l).mono fun b hb => hb.2)
  refine ⟨L₀, hc, hsub, AdaptiveLegal.nil, ?_⟩
  intro l hl
  have hD := hprops l (hsub hl)
  apply (closure_mono (convexHull_mono ?_)) hD.2
  rintro y ⟨b, hb, rfl⟩
  exact ⟨b, AdaptiveLegal.snoc hl ⟨hD.1 hb, hb⟩, rfl⟩

end Publication9
