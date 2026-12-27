module

public import Publication9.Revision20261222.FlatProfileChain
public import Publication9.Revision20261222.AdaptiveSelection
public import Publication9.GoebelKarlovitz

/-! Adaptive choice of a flat profile in Lemma 4.2. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B K : Set X} {ω : Ultrafilter B} {r : ℝ} {u : X}
    {P : Submodule ℝ X → Prop}

theorem FlatProfileSeed.farthest (hP : IsSubspaceProperty P)
    (hK : FlatProfileSeed P B r K) (Y : Submodule ℝ X)
    [FiniteDimensional ℝ Y] :
    ∃ q ∈ K, 0 < Metric.infDist q (Y : Set X) ∧
      ∀ y ∈ K, Metric.infDist y (Y : Set X) ≤ Metric.infDist q (Y : Set X) := by
  obtain ⟨q, hq, hm⟩ := hK.compact.exists_isMaxOn hK.nonempty
    (Metric.continuous_infDist_pt (Y : Set X)).continuousOn
  refine ⟨q, hq, ?_, fun _ hy => hm hy⟩
  by_contra! h
  have hs : K ⊆ (Y : Set X) := by
    intro y hy
    by_contra hn
    exact (not_lt_of_ge ((hm hy).trans h))
      ((Y.isClosed_of_finiteDimensional.notMem_iff_infDist_pos ⟨0, Y.zero_mem⟩).mp hn)
  apply hK.fails
  apply (hP.closedSpan_iff hK.nonempty).mp
  exact hP.mono (Submodule.isClosed_topologicalClosure _) Y.isClosed_of_finiteDimensional
    (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hs)
      Y.isClosed_of_finiteDimensional) (hP.finiteDimensional Y)

/-- The state after n choices depends only on the list of the first n points chosen. -/
theorem adaptive_path (hb : WeaklyCompact B)
    (hu : WeakTendsto (fun a : B => (a : X)) (ω : Filter B) u)
    {P : Type} (p₀ : P) (R : P → B → P → Prop)
    (hR : ∀ p, ∀ᶠ a : B in (ω : Filter B), ∃ v, R p a v) :
    ∃ (a : ℕ → B) (p : ℕ → P), WeakTendsto (fun n => (a n : X)) atTop u ∧
      p 0 = p₀ ∧ ∀ n, R (p n) (a n) (p (n+1)) := by
  classical
  let next (p : P) (a : B) := if h : ∃ v, R p a v then h.choose else p
  let state (l : List B) := l.foldl next p₀
  let H (l : List B) := {a | ∃ v, R (state l) a v}
  obtain ⟨a, ha, hw⟩ := adaptive_selection hb ω hu H (fun l => hR (state l))
  let p (n : ℕ) := state ((List.range n).map a)
  refine ⟨a, p, hw, rfl, ?_⟩
  intro n
  have he : p (n+1) = next (p n) (a n) := by
    simp [p, state, List.range_succ, List.foldl_append]
  have hv : ∃ v, R (p n) (a n) v := ha n
  rw [he, show next (p n) (a n) = hv.choose from dite_eq_left hv]
  exact hv.choose_spec

private structure ProfileState (P : Submodule ℝ X → Prop) (B K : Set X) (r : ℝ) where
  H : Set X
  good : FlatProfileSeed P B r H
  contains : K ⊆ H
  Y : Submodule ℝ X
  finite : FiniteDimensional ℝ Y

/-- H n and Y n describe the state before adjoining x n. -/
structure AdaptiveProfile (P : Submodule ℝ X → Prop) (B K : Set X) (r : ℝ) (u : X) where
  a : ℕ → B
  H : ℕ → Set X
  Y : ℕ → Submodule ℝ X
  q : ℕ → X
  t : ℕ → ℝ
  x : ℕ → X
  chain : FlatProfileChain P B r H x t
  weak : WeakTendsto (fun n => (a n : X)) atTop u
  start : H 0 = K
  initial : Y 0 = Submodule.span ℝ {u}
  succ : ∀ n, Y (n+1) = Y n ⊔ Submodule.span ℝ {x n}
  qmem : ∀ n, q n ∈ K
  positive : ∀ n, 0 < t n
  dist_eq : ∀ n, t n = Metric.infDist (q n) (Y n : Set X)
  maximal : ∀ n, ∀ y ∈ K, Metric.infDist y (Y n : Set X) ≤ t n
  point : ∀ n, x n = profilePoint (q n) (t n) (a n : X)

theorem FlatProfileSeed.adaptive (hP : IsSubspaceProperty P)
    (hK : FlatProfileSeed P B r K) (hp : FlatDistanceProfile B ω r)
    (hb : WeaklyCompact B) (hc : Convex ℝ B)
    (hu : WeakTendsto (fun a : B => (a : X)) (ω : Filter B) u) :
    Nonempty (AdaptiveProfile P B K r u) := by
  let S := ProfileState P B K r
  let p₀ : S := ⟨K, hK, Subset.rfl, Submodule.span ℝ {u}, by infer_instance⟩
  choose q hq hpos hmax using fun p : S => by
    let := p.finite
    exact hK.farthest hP p.Y
  let t (p : S) := Metric.infDist (q p) (p.Y : Set X)
  let z (p : S) (a : B) := profilePoint (q p) (t p) (a : X)
  let R (p : S) (a : B) (v : S) := p.H ⊆ v.H ∧ z p a ∈ v.H ∧
    (∀ y ∈ p.H, (1-t p)*r < dist (z p a) y) ∧ v.Y = p.Y ⊔ Submodule.span ℝ {z p a}
  have hR : ∀ p, ∀ᶠ a : B in (ω : Filter B), ∃ v, R p a v := by
    intro p
    filter_upwards [p.good.step hP hp hb.isBounded hc (p.contains (hq p)) (hpos p)] with a ha
    have hs : p.H ⊆ convexHull ℝ (insert (z p a) p.H) :=
      (subset_insert _ _).trans (subset_convexHull ℝ _)
    let := p.finite
    exact ⟨⟨_, ha.2, p.contains.trans hs, p.Y ⊔ Submodule.span ℝ {z p a}, by infer_instance⟩,
      hs, subset_convexHull ℝ _ (mem_insert _ _), ha.1, rfl⟩
  obtain ⟨a, p, hw, h₀, hr⟩ := adaptive_path hb hu p₀ R hR
  refine ⟨⟨a, fun n => (p n).H, fun n => (p n).Y, q ∘ p, t ∘ p, fun n => z (p n) (a n),
    ⟨fun n => (p n).good, monotone_nat_of_le_succ fun n => (hr n).1,
      fun n => (hr n).2.1, fun n => (hr n).2.2.1⟩, hw, ?_, ?_, fun n => (hr n).2.2.2,
    fun n => hq (p n), fun n => hpos (p n), fun _ => rfl, fun n => hmax (p n), fun _ => rfl⟩⟩
  · rw [h₀]
  · rw [h₀]

end Publication9.Revision20261222
