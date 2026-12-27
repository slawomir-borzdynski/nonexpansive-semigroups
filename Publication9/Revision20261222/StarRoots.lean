module

public import Publication9.Revision20261222.StarCriteria
public import Publication9.AdaptiveCountableTree

/-! Zbiory korzeni i przeliczalny zbiór świadczący o porażce (*).
Lemat 2.3 z Main-2026-12-22.tex, wiersze 129–134. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D S : Set X} {ε : ℝ} {N : ℕ} {x : X}

/-- Korzenie drzew o wysokości n ≥ N, kroku ≤ 1/n i wszystkich liściach
w odległości co najmniej ε od korzenia. -/
def farRoots (D : Set X) (ε : ℝ) (N : ℕ) : Set X :=
  {x | ∃ n : ℕ, N ≤ n ∧ HasTree D {y | ε ≤ ‖y - x‖} (1 / (n : ℝ)) n x}

theorem farRoots_mono (h : S ⊆ D) : farRoots S ε N ⊆ farRoots D ε N := by
  rintro y ⟨n, hn, ht⟩
  exact ⟨n, hn, ht.mono h Subset.rfl le_rfl⟩

theorem farRoots_subset : farRoots D ε N ⊆ D := by
  rintro y ⟨_, _, ht⟩
  exact ht.root_mem

/-- Separacja punktu poza otoczką dałaby przekrój bez takich drzew. -/
theorem closure_convexHull_farRoots (hd : IsClosed D) (hc : Convex ℝ D)
    (h : ¬ HasStarOn D ε) (hN : 1 ≤ N) :
    closure (convexHull ℝ (farRoots D ε N)) = D := by
  refine Subset.antisymm (closure_minimal (convexHull_min farRoots_subset hc) hd) ?_
  intro z hz
  by_contra hout
  obtain ⟨f, a, hfar, hfz⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (farRoots D ε N)).closure isClosed_closure hout
  apply h
  refine hasStarOn_iff_no_far_tree.mpr
    ⟨{y ∈ D | a < f y}, ⟨⟨z, hz, hfz⟩, f, a, rfl⟩, N, hN, ?_⟩
  intro n hn y ht
  have hy : y ∈ farRoots D ε N :=
    ⟨n, hn, ht.mono (fun _ hu => hu.1) Subset.rfl le_rfl⟩
  exact (hfar y (subset_closure (subset_convexHull ℝ _ hy))).not_gt ht.root_mem.2

/-- W drugą stronę przycinamy wybrane drzewo do przekroju zawierającego korzeń. -/
theorem not_hasStarOn_of_farRoots
    (h : ∀ N : ℕ, 1 ≤ N → D ⊆ closure (convexHull ℝ (farRoots D ε N))) :
    ¬ HasStarOn D ε := by
  intro hstar
  obtain ⟨_, ⟨hne, f, a, rfl⟩, N, hN, havoid⟩ := hasStarOn_iff_no_far_tree.mp hstar
  obtain ⟨z, hz, hfz⟩ := hne
  let C := closure (convexHull ℝ (farRoots D ε N))
  have hs : IsSlice C {y ∈ C | a < f y} := ⟨⟨z, h N hN hz, hfz⟩, f, a, rfl⟩
  obtain ⟨y, ⟨n, hn, ht⟩, _, hfy⟩ := hs.inter_of_closure_convexHull.1
  let U := {w : WeakSpace ℝ X | a < f ((toWeakSpace ℝ X).symm w)}
  have ho : IsOpen (toWeakSpace ℝ X '' {u | a < f u}) := by
    change IsOpen (toWeakSpace ℝ X '' ((toWeakSpace ℝ X) ⁻¹' U))
    rw [image_preimage_eq _ (toWeakSpace ℝ X).surjective]
    exact isOpen_lt continuous_const (WeakBilin.eval_continuous (topDualPairing ℝ X).flip f)
  exact havoid n hn y (ht.prune ho hfy)

/-- Do zachowania jednego korzenia wystarcza zbiór wierzchołków jednego drzewa. -/
theorem exists_countable_tree_of_farRoot (hx : x ∈ farRoots D ε N) :
    ∃ B ⊆ D, B.Countable ∧ x ∈ farRoots B ε N := by
  obtain ⟨n, hn, ht⟩ := hx
  obtain ⟨v, hv, t, hl⟩ := hasTree_iff.mp ht
  refine ⟨D ∩ range v, inter_subset_left, (countable_range v).mono inter_subset_right,
    n, hn, hasTree_iff.mpr ⟨v, hv, ⟨?_, t.weak, t.step⟩, hl⟩⟩
  exact fun τ hτ => ⟨t.mem τ hτ, τ, rfl⟩

/-- Wybór przeliczalnie wielu korzeni wraz z ich drzewami dla jednego punktu i progu. -/
theorem exists_countable_farRoots_witness
    (hx : x ∈ closure (convexHull ℝ (farRoots D ε N))) :
    ∃ B ⊆ D, B.Countable ∧ x ∈ closure (convexHull ℝ (farRoots B ε N)) := by
  have hw : x ∈ WeakClosure (convexHull ℝ (farRoots D ε N)) := by
    change toWeakSpace ℝ X x ∈ closure (toWeakSpace ℝ X '' convexHull ℝ (farRoots D ε N))
    rw [← (convex_convexHull ℝ _).toWeakSpace_closure ℝ]
    exact ⟨x, hx, rfl⟩
  obtain ⟨A, hA, ha, hxa⟩ := exists_countable_convex_witness _ hw
  let : Countable A := ha.to_subtype
  choose B hBD hb hr using fun y : A => exists_countable_tree_of_farRoot (hA y.property)
  refine ⟨⋃ y : A, B y, iUnion_subset hBD, countable_iUnion hb, ?_⟩
  apply closure_mono (convexHull_mono ?_) hxa
  intro y hy
  exact farRoots_mono (subset_iUnion B (⟨y, hy⟩ : A)) (hr ⟨y, hy⟩)

/-- Po przeliczalnie wielu etapach każdy wybrany punkt ma świadków
dla wszystkich dodatnich progów w tym samym zbiorze. -/
theorem exists_countable_farRoots (hne : D.Nonempty) (hd : IsClosed D)
    (hc : Convex ℝ D) (h : ¬ HasStarOn D ε) :
    ∃ S ⊆ D, S.Nonempty ∧ S.Countable ∧
      ∀ N : ℕ, 1 ≤ N → S ⊆ closure (convexHull ℝ (farRoots S ε N)) := by
  classical
  obtain ⟨z, hz⟩ := hne
  have step (y : X) (hy : y ∈ D) (N : ℕ) (hN : 1 ≤ N) :
      ∃ B ⊆ D, B.Countable ∧ y ∈ closure (convexHull ℝ (farRoots B ε N)) :=
    exists_countable_farRoots_witness (by rw [closure_convexHull_farRoots hd hc h hN]; exact hy)
  choose! B hBD hb hr using step
  let level : ℕ → Set X := Nat.rec {z} fun _ T => ⋃ y ∈ T, ⋃ N : ℕ, B y (N + 1)
  have hl (n : ℕ) : level n ⊆ D ∧ (level n).Countable := by
    induction n with
    | zero => exact ⟨singleton_subset_iff.mpr hz, countable_singleton z⟩
    | succ n ih =>
      change (⋃ y ∈ level n, ⋃ N : ℕ, B y (N + 1)) ⊆ D ∧
        (⋃ y ∈ level n, ⋃ N : ℕ, B y (N + 1)).Countable
      exact ⟨iUnion₂_subset fun y hy => iUnion_subset fun N =>
        hBD y (ih.1 hy) (N + 1) (Nat.succ_pos N),
        ih.2.biUnion fun y hy => countable_iUnion fun N =>
          hb y (ih.1 hy) (N + 1) (Nat.succ_pos N)⟩
  refine ⟨⋃ n, level n, iUnion_subset fun n => (hl n).1,
    ⟨z, mem_iUnion.mpr ⟨0, rfl⟩⟩, countable_iUnion fun n => (hl n).2, ?_⟩
  rintro (_ | N) hN y hy
  · exact (Nat.not_succ_le_zero _ hN).elim
  obtain ⟨n, hn⟩ := mem_iUnion.mp hy
  have hsub : B y (N + 1) ⊆ level (n + 1) := by
    intro w hw
    exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hn, mem_iUnion.mpr ⟨N, hw⟩⟩⟩
  exact closure_mono (convexHull_mono (farRoots_mono (hsub.trans (subset_iUnion level (n + 1)))))
    (hr y ((hl n).1 hn) (N + 1) hN)

/-- D₀ jest generowany przez korzenie drzew już w S, osobno dla każdego N. -/
theorem exists_countable_not_hasStarOn (hne : D.Nonempty) (hd : IsClosed D)
    (hc : Convex ℝ D) (h : ¬ HasStarOn D ε) :
    ∃ S ⊆ D, S.Nonempty ∧ S.Countable ∧ ¬ HasStarOn S ε ∧
      ¬ HasStarOn (closure (convexHull ℝ S)) ε ∧
      ∀ N : ℕ, 1 ≤ N →
        closure (convexHull ℝ (farRoots S ε N)) = closure (convexHull ℝ S) := by
  obtain ⟨T, hTD, ht, hcount, hr⟩ := exists_countable_farRoots hne hd hc h
  have hf := not_hasStarOn_of_farRoots hr
  refine ⟨T, hTD, ht, hcount, hf, fun hs => hf hs.of_closure_convexHull, ?_⟩
  intro N hN
  exact Subset.antisymm (closure_mono (convexHull_mono farRoots_subset))
    (closure_minimal (convexHull_min (hr N hN) (convex_convexHull ℝ _).closure) isClosed_closure)

end Publication9.Revision20261222
