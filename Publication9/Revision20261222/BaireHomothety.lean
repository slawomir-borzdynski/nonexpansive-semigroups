module

public import Publication9.GoebelKarlovitz
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! Twierdzenie 4.3, wiersz 427 w Main-2026-12-22.tex.
Krok Baire’a w topologii normowej zbioru minimalnego. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X}

theorem exists_homothety_in_ball (hb : Bornology.IsBounded C) (hc : Convex ℝ C)
    (c : C) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ k ≤ 1 ∧
      MapsTo (AffineMap.homothety (c : X) k) C (C ∩ Metric.ball (c : X) ε) := by
  have hd : 0 < Metric.diam C + ε := add_pos_of_nonneg_of_pos Metric.diam_nonneg hε
  let k := ε / (Metric.diam C + ε)
  have hk : 0 < k := div_pos hε hd
  have hk1 : k ≤ 1 := (div_le_one hd).mpr (le_add_of_nonneg_left Metric.diam_nonneg)
  refine ⟨k, hk, hk1, ?_⟩
  intro x hx
  constructor
  · rw [AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module]
    exact hc c.property hx (sub_nonneg.mpr hk1) hk.le (sub_add_cancel _ _)
  · rw [Metric.mem_ball, dist_homothety_center, Real.norm_of_nonneg hk.le]
    have hlt : dist (c : X) x < Metric.diam C + ε :=
      (Metric.dist_le_diam_of_mem hb c.property hx).trans_lt (lt_add_of_pos_right _ hε)
    exact (mul_lt_mul_of_pos_left hlt hk).trans_eq (div_mul_cancel₀ ε hd.ne')

/-- Ani domkniętość, ani wypukłość części przeliczalnego pokrycia nie są potrzebne. -/
theorem baire_homothety [CompleteSpace X] {ι : Type} [Countable ι]
    (hn : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (A : ι → Set X) (hA : C ⊆ ⋃ i, A i) :
    ∃ (i : ι) (c : C) (k : ℝ), 0 < k ∧ k ≤ 1 ∧
      MapsTo (AffineMap.homothety (c : X) k) C (C ∩ closure (A i)) := by
  have : Nonempty C := hn.to_subtype
  have : CompleteSpace C := hw.isClosed.completeSpace_coe
  let F (i : ι) := (Subtype.val : C → X) ⁻¹' closure (A i)
  have hclosed (i : ι) : IsClosed (F i) := isClosed_closure.preimage continuous_subtype_val
  have hcov : ⋃ i, F i = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hA x.property)
    exact mem_iUnion.mpr ⟨i, subset_closure hi⟩
  obtain ⟨i, c, hci⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcov
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hci)
  obtain ⟨k, hk, hk1, hm⟩ := exists_homothety_in_ball hw.isBounded hc c hε
  refine ⟨i, c, k, hk, hk1, ?_⟩
  intro x hx
  obtain ⟨hy, hd⟩ := hm hx
  exact ⟨hy, hball (show (⟨_, hy⟩ : C) ∈ Metric.ball c ε from hd)⟩

end Publication9.Revision20261222
