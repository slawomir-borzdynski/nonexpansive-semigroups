module

public import Publication9.SelectedFiniteDeformation

/-! Uniform and variation estimates from the actual adaptive cell endpoints. -/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace Publication9
namespace ColourPartition.WeightedSubdivision
variable {P Q : ColourPartition}

/-- Boundary membership is independent of the chosen interval witnesses. -/
theorem boundaries_of_cell (D : WeightedSubdivision P) (i : Fin P.size) {a b : ℝ}
    (hab : a < b) (hi : P.cell i ∩ Ioc (0 : ℝ) 1 = Ioc a b) :
    D.IsBoundary a ∧ D.IsBoundary b := by
  have he : Ioc (D.left i) (D.right i) = Ioc a b := (D.interval i).symm.trans hi
  have h₁ := (Ioc_subset_Ioc_iff (D.lt i)).mp he.subset
  have h₂ := (Ioc_subset_Ioc_iff hab).mp he.symm.subset
  have ha : D.left i = a := le_antisymm h₂.2 h₁.2
  have hb : D.right i = b := le_antisymm h₁.1 h₂.1
  exact ⟨ha ▸ D.left_isBoundary i, hb ▸ D.right_isBoundary i⟩

/-- A refined cell cannot be wider than its parent. -/
theorem mesh_le_of_refinement (D : WeightedSubdivision Q) (E : WeightedSubdivision P)
    (R : Refinement Q P) (δ : ℝ) (hmesh : ∀ i, E.right i - E.left i ≤ δ) :
    ∀ j, D.right j - D.left j ≤ δ := by
  intro j
  have hs : Ioc (D.left j) (D.right j) ⊆
      Ioc (E.left (R.parent j)) (E.right (R.parent j)) := by
    rw [← D.interval j, ← E.interval (R.parent j)]
    intro t ht
    exact ⟨R.cell_subset j ht, ht.2⟩
  have h := (Ioc_subset_Ioc_iff (D.lt j)).mp hs
  linarith [hmesh (R.parent j), h.1, h.2]
end ColourPartition.WeightedSubdivision

variable {X A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {K : Set X} {O : OrderedColourPartition} {F : ColourFamily K O.partition A}
    {R : ColourResponse K} {hc : Convex ℝ K} {x : K} {ω : Ultrafilter A} {r τ : ℝ}
namespace FamilyDeformationData

/-- Endpoint approximation extends uniformly across the adaptive cells. -/
theorem block_uniform_close (B : FamilyDeformationData F R hc x ω r τ)
    (Q : ColourPartition) (β : ℝ → X) (hβ : LipschitzOnWith 1 β (Icc (0 : ℝ) 1))
    (δ η : ℝ) (hmesh : ∀ i : Fin O.partition.size,
      O.cut (i.val + 1) - O.cut i.val ≤ δ)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1,
      (B.subdivision.partition.blockSubdivision Q).IsBoundary t → ‖β t - B.gamma t‖ ≤ η) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖β t - B.gamma t‖ ≤ δ + η := by
  let D := B.subdivision.partition.blockSubdivision Q
  exact D.norm_sub_le_of_cell_mesh β B.gamma δ η
    (D.mesh_le_of_refinement B.subdivision B.subdivision.refinement δ hmesh)
    hβ B.gamma_lip hb

/-- At most 2|Δ|η is lost in the actual finite sum of increments. -/
theorem block_variation_lower (B : FamilyDeformationData F R hc x ω r τ)
    (Q : ColourPartition) (β Γ : ℝ → X) (η c : ℝ)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1,
      (B.subdivision.partition.blockSubdivision Q).IsBoundary t → ‖β t - B.gamma t‖ ≤ η)
    (hfinite : c ≤ ∑ b : B.Label,
      ‖(B.gamma (B.right b) - Γ (B.right b)) -
        (B.gamma (B.left b) - Γ (B.left b))‖) :
    ENNReal.ofReal (c - 2 * (Fintype.card B.Label : ℝ) * η) ≤
      eVariationOn (fun t => β t - Γ t) (Icc (0 : ℝ) 1) := by
  classical
  let D := B.subdivision.partition.blockSubdivision Q
  have hinc (b : B.Label) :
      ‖(B.gamma (B.right b) - Γ (B.right b)) -
        (B.gamma (B.left b) - Γ (B.left b))‖ ≤
      ‖(β (B.right b) - Γ (B.right b)) -
        (β (B.left b) - Γ (B.left b))‖ + 2 * η := by
    have hl := weightedCut_lt_succ (B.subdivision.lt b.1)
      (B.subdivision.weights b.1) (B.subdivision.pos b.1) b.2
    have hbound := D.boundaries_of_cell (B.subdivision.child b.1 b.2) hl
      (B.subdivision.child_fiber b.1 b.2)
    have hb₁ := hb (B.left b) (B.left_mem b) hbound.1
    have hb₂ := hb (B.right b) (B.right_mem b) hbound.2
    rw [norm_sub_rev] at hb₁ hb₂
    have he : (B.gamma (B.right b) - Γ (B.right b)) -
        (B.gamma (B.left b) - Γ (B.left b)) =
        ((β (B.right b) - Γ (B.right b)) - (β (B.left b) - Γ (B.left b))) +
          (B.gamma (B.right b) - β (B.right b)) -
          (B.gamma (B.left b) - β (B.left b)) := by abel
    rw [he]
    calc
      _ ≤ ‖((β (B.right b) - Γ (B.right b)) - (β (B.left b) - Γ (B.left b))) +
          (B.gamma (B.right b) - β (B.right b))‖ +
          ‖B.gamma (B.left b) - β (B.left b)‖ := norm_sub_le _ _
      _ ≤ (‖(β (B.right b) - Γ (B.right b)) - (β (B.left b) - Γ (B.left b))‖ +
          ‖B.gamma (B.right b) - β (B.right b)‖) +
          ‖B.gamma (B.left b) - β (B.left b)‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := by linarith
  have hsum := Finset.sum_le_sum (fun (b : B.Label) (_ : b ∈ Finset.univ) => hinc b)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hle : c - 2 * (Fintype.card B.Label : ℝ) * η ≤
      ∑ b : B.Label, ‖(β (B.right b) - Γ (B.right b)) -
        (β (B.left b) - Γ (B.left b))‖ := by linarith
  exact (ENNReal.ofReal_le_ofReal hle).trans
    (B.subdivision.child_norm_sum_le_variation (fun t => β t - Γ t))

end FamilyDeformationData
end Publication9
