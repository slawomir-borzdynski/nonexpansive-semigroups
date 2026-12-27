module

public import Publication9.Revision20261222.ProjectionTails

/-! Lemat 4.8, wiersze 498, 506 i 508 w Main-2026-12-22.tex.
Rzuty na skończone zbiory indeksów. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {ι X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- Rozkład na współrzędne w sumie. HasSum oznacza zbieżność po wszystkich
skończonych podzbiorach indeksów. Warunki na normę sumy podajemy osobno. -/
structure SumCoordinates (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : ι → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] where
  coord : ∀ i, X →L[ℝ] E i
  put : ∀ i, E i →L[ℝ] X
  norm_put : ∀ i x, ‖put i x‖ = ‖x‖
  same : ∀ i x, coord i (put i x) = x
  other : ∀ i j, i ≠ j → ∀ x, coord i (put j x) = 0
  expansion : ∀ x, HasSum (fun i => put i (coord i x)) x

namespace SumCoordinates

variable (p : SumCoordinates X E)

def cut (s : Finset ι) : X →L[ℝ] X where
  toFun x := ∑ i ∈ s, p.put i (p.coord i x)
  map_add' x y := by simp [map_add, Finset.sum_add_distrib]
  map_smul' a x := by simp [map_smul, Finset.smul_sum]
  cont := continuous_finsetSum _ fun i _ => (p.put i).continuous.comp (p.coord i).continuous

theorem coord_cut_mem {s : Finset ι} {i : ι} (hi : i ∈ s) (x : X) :
    p.coord i (p.cut s x) = p.coord i x := by
  change p.coord i (∑ j ∈ s, p.put j (p.coord j x)) = _
  rw [map_sum, Finset.sum_eq_single_of_mem i hi]
  · exact p.same _ _
  · exact fun j _ hj => p.other i j hj.symm _

theorem coord_cut_notMem {s : Finset ι} {i : ι} (hi : i ∉ s) (x : X) :
    p.coord i (p.cut s x) = 0 := by
  change p.coord i (∑ j ∈ s, p.put j (p.coord j x)) = _
  rw [map_sum]
  exact Finset.sum_eq_zero fun j hj => p.other i j (fun h => hi (h.symm ▸ hj)) _

theorem eq_of_coord {x y : X} (h : ∀ i, p.coord i x = p.coord i y) : x = y := by
  have hx := p.expansion x
  simp only [h] at hx
  exact hx.unique (p.expansion y)

theorem cut_idem (s : Finset ι) (x : X) : p.cut s (p.cut s x) = p.cut s x := by
  apply p.eq_of_coord
  intro i
  by_cases hi : i ∈ s
  · exact p.coord_cut_mem hi _
  · rw [p.coord_cut_notMem hi, p.coord_cut_notMem hi]

theorem norming : NormingFamily p.cut := by
  intro x a ha
  have ht : Tendsto (fun s => p.cut s x) atTop (𝓝 x) := p.expansion x
  exact (ht.norm.eventually (lt_mem_nhds ha)).exists

theorem hasStar_cut_range (hs : ∀ i, HasStar (E i)) (s : Finset ι) :
    HasStar (p.cut s).range := by
  let V := (p.cut s).range
  let J : V →L[ℝ] (∀ i : s, E i) :=
    ContinuousLinearMap.pi fun i => (p.coord i.val).domRestrict V
  have hprod := hasStar_pi (fun i : s => E i) (fun i => hs i)
  apply hasStar_of_bounded_below hprod J (c := (s.card : ℝ) + 1) (by positivity)
  intro x
  have he : p.cut s (x : X) = x := by
    obtain ⟨y, hy⟩ := x.property
    rw [← hy]
    exact p.cut_idem s y
  calc
    ‖x‖ = ‖∑ i ∈ s, p.put i (p.coord i (x : X))‖ := congrArg norm he.symm
    _ ≤ ∑ _i ∈ s, ‖J x‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [p.norm_put]
      exact norm_le_pi_norm (J x) (⟨i, hi⟩ : s)
    _ ≤ ((s.card : ℝ) + 1) * ‖J x‖ := by
      rw [Finset.sum_const, nsmul_eq_mul, add_mul, one_mul]
      exact le_add_of_nonneg_right (norm_nonneg _)

theorem hasStar_of_additive (hs : ∀ i, HasStar (E i))
    (ha : ∀ s x, ‖p.cut s x‖ + ‖x - p.cut s x‖ = ‖x‖) : HasStar X := by
  exact p.norming.hasStar_of_additive ha (p.hasStar_cut_range hs)

end SumCoordinates

end Publication9.Revision20261222
