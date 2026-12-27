module
public import Publication9.BoundaryApproximation

@[expose] public section
noncomputable section
open Set
namespace Publication9.ColourPartition.WeightedSubdivision
variable {P : ColourPartition} (D : WeightedSubdivision P)

theorem zero_isBoundary : D.IsBoundary 0 := by
  intro i
  exact Or.inl (P.interval_bounds i (D.lt i) (D.interval i)).1

theorem one_isBoundary : D.IsBoundary 1 := by
  intro i
  exact Or.inr (P.interval_bounds i (D.lt i) (D.interval i)).2

/-- Coarse endpoints form a half-mesh net, independently of numerical cell labels. -/
theorem exists_boundary_near (δ : ℝ) (hmesh : ∀ i, D.right i - D.left i ≤ δ)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, D.IsBoundary s ∧ dist t s ≤ δ / 2 := by
  have hδ : 0 ≤ δ := (sub_nonneg.mpr (D.lt (P.index 0)).le).trans (hmesh (P.index 0))
  by_cases ht0 : t = 0
  · subst t
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, D.zero_isBoundary, by simpa only [dist_self] using div_nonneg hδ (show (0 : ℝ) ≤ 2 by norm_num)⟩
  · let i := P.index t
    have hi : t ∈ Ioc (D.left i) (D.right i) := by
      rw [← D.interval i]
      exact ⟨rfl, lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
    have hb := P.interval_bounds i (D.lt i) (D.interval i)
    by_cases hnear : t - D.left i ≤ D.right i - t
    · refine ⟨D.left i, ⟨hb.1, (D.lt i).le.trans hb.2⟩, D.left_isBoundary i, ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hi.1.le)]
      linarith [hmesh i]
    · refine ⟨D.right i, ⟨hb.1.trans (D.lt i).le, hb.2⟩, D.right_isBoundary i, ?_⟩
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hi.2)]
      linarith [hmesh i]

variable {X : Type} [NormedAddCommGroup X]
/-- The manuscript's uniform δ+τ estimate from coarse-cell boundary estimates. -/
theorem norm_sub_le_of_cell_mesh (β γ : ℝ → X) (δ τ : ℝ)
    (hmesh : ∀ i, D.right i - D.left i ≤ δ)
    (hβ : LipschitzOnWith 1 β (Icc (0 : ℝ) 1)) (hγ : LipschitzOnWith 1 γ (Icc (0 : ℝ) 1))
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, D.IsBoundary s → ‖β s - γ s‖ ≤ τ) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖β t - γ t‖ ≤ δ + τ := by
  apply norm_sub_le_of_half_mesh β γ δ τ hβ hγ
  intro t ht
  obtain ⟨s, hs, hbound, hdist⟩ := D.exists_boundary_near δ hmesh t ht
  exact ⟨s, hs, hdist, hb s hs hbound⟩

theorem norm_sub_lt_of_cell_mesh (β γ : ℝ → X) (δ τ ε : ℝ)
    (hmesh : ∀ i, D.right i - D.left i ≤ δ)
    (hβ : LipschitzOnWith 1 β (Icc (0 : ℝ) 1)) (hγ : LipschitzOnWith 1 γ (Icc (0 : ℝ) 1))
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, D.IsBoundary s → ‖β s - γ s‖ ≤ τ) (hε : δ + τ < ε) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖β t - γ t‖ < ε := by
  intro t ht
  exact (D.norm_sub_le_of_cell_mesh β γ δ τ hmesh hβ hγ hb t ht).trans_lt hε

end Publication9.ColourPartition.WeightedSubdivision
