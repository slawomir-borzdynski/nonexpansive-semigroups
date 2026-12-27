module
public import Publication9.WeightedCuts
public import Publication9.Colourings

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace Publication9

/-- Paste the finitely many labelled cells over a fixed default value. -/
def weightedIndexAux {n : ℕ} (α β : ℝ) (w : Fin n → ℝ) (d : Fin n) :
    List (Fin n) → SimpleFunc ℝ (Fin n)
  | [] => SimpleFunc.const ℝ d
  | i :: l => SimpleFunc.piecewise
      (Ioc (weightedCut α β w i.val) (weightedCut α β w (i.val + 1))) measurableSet_Ioc
      (SimpleFunc.const ℝ i) (weightedIndexAux α β w d l)

theorem weightedIndexAux_step {n : ℕ} (α β : ℝ) (w : Fin n → ℝ) (d : Fin n)
    (l : List (Fin n)) : IntervalStep (weightedIndexAux α β w d l) := by
  induction l with
  | nil => exact .const d
  | cons i l ih => exact .paste _ _ (.const i) ih

theorem weightedIndexAux_outside {n : ℕ} (α β : ℝ) (w : Fin n → ℝ) (d : Fin n)
    (l : List (Fin n)) (t : ℝ)
    (ht : ∀ i : Fin n, t ∉ Ioc (weightedCut α β w i.val) (weightedCut α β w (i.val + 1))) :
    weightedIndexAux α β w d l t = d := by
  induction l with
  | nil => rfl
  | cons i l ih => simpa [weightedIndexAux, SimpleFunc.piecewise_apply, ht i] using ih

def weightedIndex {n : ℕ} (α β : ℝ) (w : Fin n → ℝ) (hsum : ∑ i, w i = 1) :
    SimpleFunc ℝ (Fin n) :=
  weightedIndexAux α β w ⟨0, weighted_size_pos w hsum⟩ (List.finRange n)

theorem weightedIndex_step {n : ℕ} (α β : ℝ) (w : Fin n → ℝ) (hsum : ∑ i, w i = 1) :
    IntervalStep (weightedIndex α β w hsum) :=
  weightedIndexAux_step α β w _ _

theorem weightedIndex_outside {n : ℕ} {α β : ℝ} (hab : α ≤ β) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) {t : ℝ} (ht : t ∉ Ioc α β) :
    weightedIndex α β w hsum t = ⟨0, weighted_size_pos w hsum⟩ := by
  apply weightedIndexAux_outside
  intro i hi
  apply ht
  rw [← weightedCut_cells_cover hab w hw hsum]
  exact mem_iUnion.mpr ⟨i, hi⟩

/-- On a listed cell, disjointness makes every other paste irrelevant. -/
theorem weightedIndexAux_at_cell {n : ℕ} {α β : ℝ} (hab : α ≤ β) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (d : Fin n) (l : List (Fin n)) (i : Fin n) {t : ℝ}
    (ht : t ∈ Ioc (weightedCut α β w i.val) (weightedCut α β w (i.val + 1))) :
    i ∈ l → weightedIndexAux α β w d l t = i := by
  induction l with
  | nil => intro hm; cases hm
  | cons j l ih =>
    intro hm
    by_cases hji : j = i
    · subst j
      simp only [weightedIndexAux, SimpleFunc.piecewise_apply, ht, ite_true, SimpleFunc.const_apply]
    · have htj : t ∉ Ioc (weightedCut α β w j.val) (weightedCut α β w (j.val + 1)) := by
        intro hj
        exact Set.disjoint_left.mp (weightedCut_cells_disjoint hab w hw hji) hj ht
      have hm' : i ∈ l := by
        rcases List.mem_cons.mp hm with he | hl
        · exact False.elim (hji he.symm)
        · exact hl
      simpa only [weightedIndexAux, SimpleFunc.piecewise_apply, htj, ite_false] using ih hm'

theorem weightedIndex_at_cell {n : ℕ} {α β : ℝ} (hab : α ≤ β) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (i : Fin n) {t : ℝ}
    (ht : t ∈ Ioc (weightedCut α β w i.val) (weightedCut α β w (i.val + 1))) :
    weightedIndex α β w hsum t = i := by
  apply weightedIndexAux_at_cell hab w hw _ _ i ht
  simp

theorem weightedIndex_eq_iff {n : ℕ} {α β : ℝ} (hab : α ≤ β) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (i : Fin n) {t : ℝ}
    (ht : t ∈ Ioc α β) : weightedIndex α β w hsum t = i ↔
      t ∈ Ioc (weightedCut α β w i.val) (weightedCut α β w (i.val + 1)) := by
  constructor
  · intro he
    have ht' := ht
    rw [← weightedCut_cells_cover hab w hw hsum] at ht'
    obtain ⟨j, hj⟩ := mem_iUnion.mp ht'
    have hji : j = i := (weightedIndex_at_cell hab w hw hsum j hj).symm.trans he
    exact hji ▸ hj
  · exact weightedIndex_at_cell hab w hw hsum i

/-- The extra default-value fibre is removed by restricting to the original interval. -/
theorem weightedIndex_fiber {n : ℕ} {α β : ℝ} (hab : α ≤ β) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (i : Fin n) :
    ((weightedIndex α β w hsum) ⁻¹' {i}) ∩ Ioc α β =
      Ioc (weightedCut α β w i.val) (weightedCut α β w (i.val + 1)) := by
  ext t
  constructor
  · intro ht
    exact (weightedIndex_eq_iff hab w hw hsum i ht.2).mp ht.1
  · intro hi
    have ht : t ∈ Ioc α β := by
      rw [← weightedCut_cells_cover hab w hw hsum]
      exact mem_iUnion.mpr ⟨i, hi⟩
    exact ⟨(weightedIndex_eq_iff hab w hw hsum i ht).mpr hi, ht⟩

end Publication9
