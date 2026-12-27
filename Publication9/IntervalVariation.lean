module
public import Publication9.IntervalCellOrder
public import Publication9.IncrementSeparation

@[expose] public section
noncomputable section
open Set
open scoped BigOperators ENNReal
namespace Publication9
variable {X : Type} [NormedAddCommGroup X]

/-- Disjoint nonempty half-open intervals can be summed in variation without ordered labels. -/
theorem sum_edist_disjoint_Ioc_le_variation {ι : Type*} [DecidableEq ι]
    (f : ℝ → X) (s : Finset ι) (left right : ι → ℝ) (lo hi : ℝ)
    (hpos : ∀ i ∈ s, left i < right i)
    (hbounds : ∀ i ∈ s, lo ≤ left i ∧ right i ≤ hi)
    (hdis : (s : Set ι).Pairwise (fun i j => Disjoint (Ioc (left i) (right i)) (Ioc (left j) (right j)))) :
    ∑ i ∈ s, edist (f (right i)) (f (left i)) ≤ eVariationOn f (Icc lo hi) := by
  induction s using Finset.strongInductionOn generalizing hi with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i, his, hmax⟩ := s.exists_max_image left hs
      have hend (j : ι) (hj : j ∈ s.erase i) : right j ≤ left i := by
        have hj' := Finset.mem_erase.mp hj
        exact right_le_left_of_disjoint_Ioc (hmax j hj'.2) (hpos i his)
          (hdis hj'.2 his hj'.1)
      have hsmall := ih (s.erase i) (Finset.erase_ssubset his) (hi := left i)
        (fun j hj => hpos j (Finset.mem_of_mem_erase hj))
        (fun j hj => ⟨(hbounds j (Finset.mem_of_mem_erase hj)).1, hend j hj⟩)
        (fun j hj k hk hjk => hdis (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk)
      have hlast : edist (f (right i)) (f (left i)) ≤ eVariationOn f (Icc (left i) (right i)) :=
        eVariationOn.edist_le f ⟨(hpos i his).le, le_rfl⟩ ⟨le_rfl, (hpos i his).le⟩
      have hjoin : eVariationOn f (Icc lo (left i)) + eVariationOn f (Icc (left i) (right i)) =
          eVariationOn f (Icc lo (right i)) := by
        simpa only [univ_inter] using eVariationOn.Icc_add_Icc f (s := univ)
          (hbounds i his).1 (hpos i his).le (mem_univ (left i))
      calc
        _ = (∑ j ∈ s.erase i, edist (f (right j)) (f (left j))) + edist (f (right i)) (f (left i)) :=
          (Finset.sum_erase_add s (fun j => edist (f (right j)) (f (left j))) his).symm
        _ ≤ eVariationOn f (Icc lo (left i)) + eVariationOn f (Icc (left i) (right i)) :=
          add_le_add hsmall hlast
        _ = eVariationOn f (Icc lo (right i)) := hjoin
        _ ≤ _ := eVariationOn.mono f (Icc_subset_Icc le_rfl (hbounds i his).2)
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      simp only [he, Finset.sum_empty]
      exact bot_le

/-- Real norm sums on arbitrarily labelled disjoint intervals are bounded by variation. -/
theorem ofReal_sum_norm_disjoint_Ioc_le_variation {ι : Type*} [DecidableEq ι]
    (f : ℝ → X) (s : Finset ι) (left right : ι → ℝ) (lo hi : ℝ)
    (hpos : ∀ i ∈ s, left i < right i)
    (hbounds : ∀ i ∈ s, lo ≤ left i ∧ right i ≤ hi)
    (hdis : (s : Set ι).Pairwise (fun i j => Disjoint (Ioc (left i) (right i)) (Ioc (left j) (right j)))) :
    ENNReal.ofReal (∑ i ∈ s, ‖f (right i) - f (left i)‖) ≤ eVariationOn f (Icc lo hi) := by
  have h := sum_edist_disjoint_Ioc_le_variation f s left right lo hi hpos hbounds hdis
  simpa only [edist_dist, dist_eq_norm, ← ENNReal.ofReal_sum_of_nonneg
    (fun i _ => norm_nonneg (f (right i) - f (left i)))] using h

end Publication9
