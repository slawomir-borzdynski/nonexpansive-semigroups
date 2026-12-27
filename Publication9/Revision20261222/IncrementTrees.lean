module

public import Publication9.Revision20261222.IncrementHull
public import Publication9.Revision20261222.TreesAlong

/-! Lemat 3.5, początek kroku 3 (Main-2026-12-22.tex, wiersze 326–331). -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {S X E : Type} [Monoid S] [NormedAddCommGroup X] {C : Set X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {A : S → Set X} {L : S → Set (Ultrafilter C)}
  {s : S} {Q : C → E} {g : SliceScore E} {n : ℕ}

namespace IncrementRepresentation

/-- Test nQ z tą samą reprezentacją Q dla całej dziedziny. -/
def treeTest (D : IncrementRepresentation L Q) (n : ℕ) : TreeTest C E n where
  f x := (n : ℝ) • Q x
  lip x y := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (D.nonexpansive_limit x y) (Nat.cast_nonneg _)
  K := (fun z => (n : ℝ) • z) '' D.K
  compact := by
    unfold WeaklyCompact
    rw [image_image]
    have h := (show IsCompact _ from D.compact).image
      (continuous_const.smul continuous_id : Continuous (fun z : WeakSpace ℝ E => (n : ℝ) • z))
    rw [image_image] at h
    change IsCompact ((fun a => (n : ℝ) • toWeakSpace ℝ E a) '' D.K) at h
    simpa only [map_smul] using h
  values x := mem_image_of_mem _ (D.mem_compact x)

def unscale (n : ℕ) : E →L[ℝ] E := (n : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E

def root (D : IncrementRepresentation L Q) (n : ℕ) (ν : Ultrafilter C) : E :=
  unscale n ((D.treeTest n).value ν)

variable (D : IncrementRepresentation L Q)

theorem root_limit (hn : 1 ≤ n) (ν : Ultrafilter C) :
    WeakTendsto Q (ν : Filter C) (D.root n ν) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  have he : Q = unscale n ∘ (D.treeTest n).f := by
    funext x
    exact (inv_smul_smul₀ hn' (Q x)).symm
  have hw : WeakTendsto (unscale n ∘ (D.treeTest n).f) (ν : Filter C) (D.root n ν) :=
    (WeakSpace.map (unscale (E := E) n)).continuous.continuousAt.tendsto.comp
      ((D.treeTest n).limit ν)
  exact (congrArg (fun f => WeakTendsto f (ν : Filter C) (D.root n ν)) he).mpr hw

theorem continuous_score (n : ℕ) (g : SliceScore E) :
    Continuous (fun ν => g (D.root n ν)) := by
  exact g.weak.comp ((WeakSpace.map (unscale (E := E) n)).continuous.comp
    (D.treeTest n).continuous_value)

theorem root_nonpos (he : Escapes L s Q) (hr : 0 < relativeChebyshevRadius C)
    (ht : TreeSlice (incrementHull E A L) (3 * Metric.diam C) (relativeChebyshevRadius C / 2) g n)
    {ν : Ultrafilter C} (hl : ν ∈ L s) (ha : (Subtype.val ⁻¹' A s : Set C) ∈ ν)
    (h : (D.treeTest n).roots n ν) : g (D.root n ν) ≤ 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp ht.positive)
  let z := D.root n ν
  obtain ⟨r, hr', hu⟩ := he ν hl z
  let H := {b : C | (b : X) ∈ A s ∧ relativeChebyshevRadius C / 2 < ‖Q b - z‖}
  have hh : H ∈ ν :=
    inter_mem ha (hu.eventually (lt_mem_nhds ((half_lt_self hr).trans_le hr')))
  have tr : HasTree univ (Q '' H) (3 * Metric.diam C / n) n z := by
    refine ((h H hh).map (unscale n)).mono (subset_univ _) ?_ ?_
    · rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨b, hb, (inv_smul_smul₀ hn (Q b)).symm⟩
    · have hJ : ‖unscale (E := E) n‖ ≤ (n : ℝ)⁻¹ := by
        unfold unscale
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right hJ (by positivity)
  have hc : IsClosed (toWeakSpace ℝ E '' incrementHull E A L) :=
    OAI.ReflexiveFixedPoints.isClosed_toWeakSpace_image_of_closed_convex isClosed_closure
      (convex_convexHull ℝ _).closure
  have hs : Q '' H ⊆ incrementHull E A L := by
    rintro _ ⟨b, hb, rfl⟩
    exact mem_incrementHull (Q := Q) (s := s) ⟨⟨D⟩, he⟩ hb.1
  apply ht.nonpos
  refine (tr.inter_of_leaves hc hs).mono inter_subset_right ?_ le_rfl
  rintro _ ⟨b, hb, rfl⟩
  exact hb.2.le

end IncrementRepresentation

/-- Zwartość przeprowadza równoczesny wybór dla list w wybór dla wszystkich indeksów. -/
theorem exists_nonpos_of_lists {I Y : Type} [TopologicalSpace Y] {K : Set Y}
    (hk : IsCompact K) (f : I → Y → ℝ) (hc : ∀ i, Continuous (f i))
    (hl : ∀ l : List I, ∃ y ∈ K, ∀ i ∈ l, f i y ≤ 0) :
    ∃ y ∈ K, ∀ i, f i y ≤ 0 := by
  classical
  by_contra! h
  let U (i : I) := {y | 0 < f i y}
  have ho : ∀ i, IsOpen (U i) := fun i => isOpen_lt continuous_const (hc i)
  have hcov : K ⊆ ⋃ i, U i := fun y hy => mem_iUnion.mpr (h y hy)
  obtain ⟨t, ht⟩ := hk.elim_finite_subcover U ho hcov
  obtain ⟨y, hy, hall⟩ := hl t.toList
  obtain ⟨i, hi, hgt⟩ := mem_iUnion₂.mp (ht hy)
  exact (hall i (Finset.mem_toList.mpr hi)).not_gt hgt

variable [NormedSpace ℝ X] {T : NonexpansiveAction S C}

theorem TreeSlice.exists_common_ultrafilter
    (ht : TreeSlice (incrementHull E A L) (3 * Metric.diam C) (relativeChebyshevRadius C / 2) g n)
    (hc : Convex ℝ C) (hb : Bornology.IsBounded C) (hd : 0 < Metric.diam C)
    (hr : 0 < relativeChebyshevRadius C) (hA : ClosedConvexFamily T A)
    (hL : minimalProfileUnion T A ≤ L) (s : S) :
    ∃ ν ∈ L s, (Subtype.val ⁻¹' A s : Set C) ∈ ν ∧
      ∀ Q ∈ increments E L s, ∃ z, WeakTendsto Q (ν : Filter C) z ∧ g z ≤ 0 := by
  obtain ⟨M, hM, hm, htrees⟩ := exists_treesAlong E hc hb hd hA n
  have hsub : M s ⊆ L s := fun _ h => hL s ⟨M, hM, hm, h⟩
  let I := increments E L s
  let R (i : I) : IncrementRepresentation L i.val := i.property.1.some
  let f (i : I) (ν : Ultrafilter C) := g ((R i).root n ν)
  have hl (l : List I) : ∃ ν ∈ M s, ∀ i ∈ l, f i ν ≤ 0 := by
    obtain ⟨ν, hν, h⟩ := htrees s (l.map fun i => (R i).treeTest n)
    refine ⟨ν, hν, ?_⟩
    intro i hi
    exact (R i).root_nonpos i.property.2 hr ht (hsub hν) (hM s hν)
      (h _ (List.mem_map_of_mem hi))
  obtain ⟨ν, hν, hall⟩ := exists_nonpos_of_lists (hm.1.compact s) f
    (fun i => (R i).continuous_score n g) hl
  refine ⟨ν, hsub hν, hM s hν, ?_⟩
  intro Q hQ
  exact ⟨_, (R ⟨Q, hQ⟩).root_limit ht.positive ν, hall ⟨Q, hQ⟩⟩

end Publication9.Revision20261222
