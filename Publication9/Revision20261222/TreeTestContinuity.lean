module

public import Publication9.Revision20261222.TreePairTests

/-! Lemat 3.5, wiersz 310 w Main-2026-12-22.tex.
Potrzebną małą oscylację uzyskujemy bezpośrednio ze zwartości. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X E : Type} [NormedAddCommGroup X] {C : Set X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

theorem TreeTest.continuous_value (F : TreeTest C E k) :
    Continuous (fun ν => toWeakSpace ℝ E (F.value ν)) := by
  refine continuous_iff_continuousAt.mpr fun ν => ?_
  apply tendsto_def.mpr
  intro V hV
  obtain ⟨W, hw, hwc, hwv⟩ := exists_mem_nhds_isClosed_subset hV
  let H := (fun x => toWeakSpace ℝ E (F.f x)) ⁻¹' W
  have hh : H ∈ ν := (F.limit ν) hw
  refine mem_of_superset ((ultrafilter_isOpen_basic H).mem_nhds hh) ?_
  intro μ hμ
  exact hwv (hwc.mem_of_tendsto (F.limit μ) hμ)

namespace Oscillation

variable {Y : Type} [TopologicalSpace Y] {u : Y → E} {δ : ℝ} {U : Set Y}

/-- Jeśli na żadnym otwartym fragmencie U oscylacja nie jest mała,
można ominąć dowolny normowo zwarty zbiór z ustalonym marginesem. -/
theorem avoid [RegularSpace Y] (hu : Continuous (fun y => toWeakSpace ℝ E (u y)))
    (hδ : 0 < δ) (hlarge : ∀ V ⊆ U, IsOpen V → V.Nonempty →
      ∃ x ∈ V, ∃ y ∈ V, δ < dist (u x) (u y))
    {V : Set Y} (hV : V ⊆ U) (ho : IsOpen V) (hne : V.Nonempty)
    {K : Set E} (hk : IsCompact K) :
    ∃ W : Set Y, W ⊆ V ∧ IsOpen W ∧ W.Nonempty ∧
      ∀ y ∈ closure W, ∀ z ∈ K, δ / 4 ≤ dist (u y) z := by
  classical
  have hcov : K ⊆ ⋃ z : E, Metric.ball z (δ / 4) :=
    fun z _ => mem_iUnion.mpr ⟨z, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨t, ht⟩ := hk.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) hcov
  have clear (s : Finset E) : ∃ W ⊆ V, IsOpen W ∧ W.Nonempty ∧
      ∀ y ∈ W, ∀ z ∈ s, δ / 2 < dist (u y) z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨V, Subset.rfl, ho, hne, by simp⟩
    | @insert z s _ ih =>
      obtain ⟨W, hw, hwo, hwn, ha⟩ := ih
      have outside : ∃ y ∈ W, δ / 2 < dist (u y) z := by
        by_contra! h
        obtain ⟨x, hx, y, hy, hd⟩ := hlarge W (hw.trans hV) hwo hwn
        exact hd.not_ge ((dist_triangle_right _ _ z).trans
          ((add_le_add (h x hx) (h y hy)).trans_eq (add_halves δ)))
      obtain ⟨y, hy, hdy⟩ := outside
      have hop : IsOpen {a | δ / 2 < dist (u a) z} := by
        have h := ((OAI.ReflexiveFixedPoints.weaklyClosed_closedBall z (δ / 2)).preimage hu).isOpen_compl
        convert h using 1
        ext a
        change δ / 2 < dist (u a) z ↔ toWeakSpace ℝ E (u a) ∉
          toWeakSpace ℝ E '' Metric.closedBall z (δ / 2)
        constructor
        · rintro hd ⟨v, hv, he⟩
          have hv' : v = u a := (toWeakSpace ℝ E).injective he
          subst v
          exact hd.not_ge (Metric.mem_closedBall.mp hv)
        · exact fun hn => lt_of_not_ge fun h => hn ⟨u a, Metric.mem_closedBall.mpr h, rfl⟩
      refine ⟨_, (inter_subset_left.trans hw), hwo.inter hop, ⟨y, hy, hdy⟩, ?_⟩
      intro a h'a b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact h'a.2
      · exact ha a h'a.1 b hb
  obtain ⟨W, hw, hwo, ⟨y, hy⟩, ha⟩ := clear t
  obtain ⟨B, hb, hbc, hbw⟩ := exists_mem_nhds_isClosed_subset (hwo.mem_nhds hy)
  refine ⟨interior B, interior_subset.trans (hbw.trans hw), isOpen_interior,
    ⟨y, mem_interior_iff_mem_nhds.mpr hb⟩, ?_⟩
  intro a ha' z hz
  obtain ⟨b, hb', hzb⟩ := mem_iUnion₂.mp (ht hz)
  have he := ha a (hbw (closure_minimal interior_subset hbc ha')) b hb'
  have hl := he.trans_le (dist_triangle (u a) z b)
  have ht' := Metric.mem_ball.mp hzb
  linarith

/-- Słaby punkt skupienia ciągu należy do normowego domknięcia
sumy rosnących zbiorów wypukłych zawierających kolejne wyrazy. -/
theorem cluster_mem {D : ℕ → Set E} (hm : Monotone D) (hc : ∀ n, Convex ℝ (D n))
    {b : ℕ → Y} {y : Y} (hy : MapClusterPt y atTop b)
    (hu : Continuous (fun y => toWeakSpace ℝ E (u y))) (hb : ∀ n, u (b n) ∈ D (n+1)) :
    u y ∈ closure (⋃ n, D n) := by
  have cv : Convex ℝ (⋃ n, D n) := hm.directed_le.convex_iUnion hc
  have hw : toWeakSpace ℝ E (u y) ∈ closure (toWeakSpace ℝ E '' (⋃ n, D n)) := by
    apply isClosed_closure.mem_of_mapClusterPt (hy.continuousAt_comp hu.continuousAt)
    exact Eventually.of_forall fun i => subset_closure ⟨_, mem_iUnion.mpr ⟨i+1, hb i⟩, rfl⟩
  rw [← cv.toWeakSpace_closure ℝ] at hw
  obtain ⟨v, hv, heq⟩ := hw
  exact (toWeakSpace ℝ E).injective heq ▸ hv

variable [CompactSpace Y] [T2Space Y]

theorem small_open (hu : Continuous (fun y => toWeakSpace ℝ E (u y))) (hδ : 0 < δ)
    (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V, ∀ y ∈ V, dist (u x) (u y) ≤ δ := by
  classical
  by_contra! hlarge
  let P := {p : Set Y × Set E // p.1 ⊆ U ∧ IsOpen p.1 ∧ p.1.Nonempty ∧ p.2.Finite}
  let x (p : P) := p.property.2.2.1.choose
  have hx (p : P) : x p ∈ p.val.1 := p.property.2.2.1.choose_spec
  have step (p : P) : ∃ q : P, q.val.1 ⊆ p.val.1 ∧
      q.val.2 = insert (u (x p)) p.val.2 ∧
      ∀ y ∈ closure q.val.1, ∀ z ∈ convexHull ℝ p.val.2, δ / 4 ≤ dist (u y) z := by
    obtain ⟨W, hw, hwo, hwn, ha⟩ := avoid hu hδ hlarge p.property.1 p.property.2.1
      p.property.2.2.1 (p.property.2.2.2.isCompact_convexHull ℝ)
    exact ⟨⟨(W, insert (u (x p)) p.val.2), hw.trans p.property.1, hwo, hwn,
      p.property.2.2.2.insert _⟩, hw, rfl, ha⟩
  choose next hnext using step
  let p : ℕ → P := Nat.rec ⟨(U, ∅), Subset.rfl, ho, hne, finite_empty⟩ (fun _ => next)
  let b (i : ℕ) := x (p i)
  let D (i : ℕ) := convexHull ℝ (p i).val.2
  have hm : Monotone D := by
    apply monotone_nat_of_le_succ
    intro i
    apply convexHull_mono
    rw [show (p (i+1)).val.2 = _ from (hnext (p i)).2.1]
    exact subset_insert _ _
  have hb (i : ℕ) : u (b i) ∈ D (i+1) := by
    apply subset_convexHull
    rw [show (p (i+1)).val.2 = _ from (hnext (p i)).2.1]
    exact mem_insert _ _
  have ha : Antitone (fun i => (p i).val.1) :=
    antitone_nat_of_succ_le fun i => (hnext (p i)).1
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_mapClusterPt
    (show Filter.map b atTop ≤ 𝓟 univ by simp)
  have hmem := cluster_mem hm (fun i => convex_convexHull ℝ _) hy hu hb
  obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hmem (δ / 4) (by positivity)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  have hcl : y ∈ closure (p (i+1)).val.1 := by
    apply isClosed_closure.mem_of_mapClusterPt hy
    exact (eventually_ge_atTop (i+1)).mono fun j hj => subset_closure (ha hj (hx (p j)))
  exact hdist.not_ge ((hnext (p i)).2.2 y hcl z hi)

theorem finite_list {ι : Type} (f : ι → Y → E)
    (hf : ∀ i, Continuous (fun y => toWeakSpace ℝ E (f i y))) (hδ : 0 < δ)
    (l : List ι) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧
      ∀ x ∈ V, ∀ y ∈ V, ∀ i ∈ l, dist (f i x) (f i y) ≤ δ := by
  induction l with
  | nil => exact ⟨U, Subset.rfl, ho, hne, fun _ _ _ _ _ h => False.elim (List.not_mem_nil h)⟩
  | cons i l ih =>
    obtain ⟨V, hv, hvo, hvn, h⟩ := ih
    obtain ⟨W, hw, hwo, hwn, h'⟩ := small_open (hf i) hδ hvo hvn
    refine ⟨W, hw.trans hv, hwo, hwn, ?_⟩
    intro x hx y hy j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h' x hx y hy
    · exact h x (hw hx) y (hw hy) j hj

end Oscillation

theorem exists_treeTest_neighborhood {L : Set (Ultrafilter C)}
    (hc : IsCompact L) (hne : L.Nonempty) (l : List (TreeTest C E k)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ν ∈ L, ∀ᶠ μ in 𝓝[L] ν, ∀ F ∈ l, ‖F.value μ - F.value ν‖ ≤ δ := by
  let : CompactSpace L := isCompact_iff_compactSpace.mp hc
  obtain ⟨ν, hν⟩ := hne
  obtain ⟨V, _, ho, ⟨x, hx⟩, h⟩ := Oscillation.finite_list
    (fun (F : TreeTest C E k) (y : L) => F.value y)
    (fun F => F.continuous_value.comp continuous_subtype_val)
    hδ l isOpen_univ ⟨⟨ν, hν⟩, mem_univ _⟩
  refine ⟨x.val, x.property, ?_⟩
  rw [← map_nhds_subtype_val x, eventually_map]
  filter_upwards [ho.mem_nhds hx] with y hy F hf
  rw [← dist_eq_norm]
  exact h y hy x hx F hf

end Publication9.Revision20261222
