module

public import Publication9.Revision20261222.UniformWeights
import Publication9.AdaptiveTools

/-! Lemat 3.5, wiersze 341–342 w Main-2026-12-22.tex. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222.IncrementRepresentation

variable {S X E : Type} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set X}
    {T : NonexpansiveAction S C} {A : S → Set X} {L : S → Set (Ultrafilter C)}
    {s : S} {Q : C → E} {g : SliceScore E} {ν : Ultrafilter C}
    (D : IncrementRepresentation L Q) (hc : Convex ℝ C)
    (hw : WeaklyCompact C) (hL : ProfileFamily T A L)
    (he : Escapes L s Q)
    (hν : ∀ P ∈ increments E L s, ∃ z, WeakTendsto P (ν : Filter C) z ∧ g z ≤ 0)
    {x : C} {b : ℕ → C}

def Selected (D : IncrementRepresentation L Q) (hc : Convex ℝ C) (g : SliceScore E)
    (b : ℕ → C) : Prop :=
  ∀ i, b i ∈ D.historySet hc g ((List.range i).map b) ((1/2 : ℝ) ^ (i + 2))

include hw hL he hν in
theorem select_sequence (hx : WeakTendsto (fun y : C => (y : X)) (ν : Filter C) (x : X)) :
    ∃ b : ℕ → C, D.Selected hc g b ∧ WeakTendsto (fun i => (b i : X)) atTop (x : X) := by
  let H (l : List C) := D.historySet hc g l ((1/2 : ℝ) ^ (l.length + 2))
  obtain ⟨b, hb, ht⟩ := weakly_convergent_selection hw (fun y : C => y.property)
    hx H (fun l => D.historySet_mem hc hw.isBounded hL he hν l (by positivity))
  refine ⟨b, ?_, ht⟩
  intro i
  simpa only [H, List.length_map, List.length_range] using hb i

theorem score_prefix (hb : D.Selected hc g b) {n : ℕ} (w : Weights n) :
    g (Q (barycenter hc w (fun i => b i.val))) < 1/2 := by
  let p (i : Fin n) := b i.val
  have h (i : Fin n) :
      w.val i * g (D.piece hc w p i (p i)) < (1/2 : ℝ) ^ (i.val + 2) := by
    refine hb i.val n w p i (by simp) ?_
    intro j hj
    rw [List.getElem?_map, List.getElem?_range (show j.val < i.val from hj)]
    rfl
  change g (Q (barycenter hc w p)) < 1/2
  rw [D.splitting hc w p, g.weighted w (fun i => D.piece hc w p i (p i))]
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => (h i).le) ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => (1/2 : ℝ) ^ (i + 2)) n]
  simp only [pow_add, ← Finset.sum_mul]
  have hsum := geom_sum_mul_neg (1/2 : ℝ) n
  have hp : (0 : ℝ) < (1/2 : ℝ) ^ n := by positivity
  linarith only [hsum, hp]

theorem score_convexHull (hb : D.Selected hc g b)
    {y : C} (hy : (y : X) ∈ convexHull ℝ (range fun i => (b i : X))) :
    g (Q y) < 1/2 := by
  let u (n : ℕ) (i : Fin n) : X := b i.val
  let V (n : ℕ) := convexHull ℝ (range (u n))
  have hm : Monotone V := by
    intro m n h
    apply convexHull_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.val, i.isLt.trans_le h⟩, rfl⟩
  have hs : convexHull ℝ (range fun i => (b i : X)) ⊆ ⋃ n, V n := by
    refine convexHull_min ?_ (hm.directed_le.convex_iUnion fun _ => convex_convexHull ℝ _)
    rintro _ ⟨i, rfl⟩
    exact mem_iUnion.mpr ⟨i+1, subset_convexHull ℝ _ ⟨⟨i, i.lt_succ_self⟩, rfl⟩⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hs hy)
  obtain ⟨v, h₀, h₁, hv⟩ := finite_convex_weights (u n) hn
  let w : Weights n := ⟨v, h₀, h₁⟩
  have h : barycenter hc w (fun i => b i.val) = y := Subtype.ext hv
  rw [← h]
  exact D.score_prefix hc hb w

include hw hL he hν D hc in
theorem score_le_at_limit (hx : WeakTendsto (fun y : C => (y : X)) (ν : Filter C) (x : X)) :
    g (Q x) ≤ 1/2 := by
  obtain ⟨b, hb, ht⟩ := D.select_sequence hc hw hL he hν hx
  let V := convexHull ℝ (range fun i => (b i : X))
  have hv : (x : X) ∈ closure V := by
    have hu : toWeakSpace ℝ X (x : X) ∈ closure (toWeakSpace ℝ X '' V) := by
      apply isClosed_closure.mem_of_tendsto ht
      exact Eventually.of_forall fun i =>
        subset_closure ⟨_, subset_convexHull ℝ _ (mem_range_self i), rfl⟩
    rw [← (show Convex ℝ V from convex_convexHull ℝ _).toWeakSpace_closure ℝ] at hu
    obtain ⟨z, hz, heq⟩ := hu
    exact (toWeakSpace ℝ X).injective heq ▸ hz
  have hl : LipschitzWith 1 Q := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact D.nonexpansive_limit y z
  have hclosed : IsClosed (Subtype.val '' {y : C | g (Q y) ≤ 1/2}) :=
    hw.isClosed.isClosedMap_subtype_val _
      (isClosed_le ((g.lin.continuous.comp hl.continuous).sub continuous_const) continuous_const)
  have hsub : V ⊆ Subtype.val '' {y : C | g (Q y) ≤ 1/2} := by
    intro y hy
    have hyC : y ∈ C := convexHull_min (range_subset_iff.mpr fun i => (b i).property) hc hy
    exact ⟨⟨y, hyC⟩, (D.score_convexHull hc hb (y := ⟨y, hyC⟩) hy).le, rfl⟩
  obtain ⟨z, hz, heq⟩ := closure_minimal hsub hclosed hv
  exact (show z = x from Subtype.ext heq) ▸ (show g (Q z) ≤ 1/2 from hz)

end Publication9.Revision20261222.IncrementRepresentation
