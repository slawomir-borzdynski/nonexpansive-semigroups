module
public import Publication9.Basic

@[expose] public section
noncomputable section
universe u
namespace Publication9

/-- The dependent data on all cells strictly preceding i. -/
abbrev CellPrefix {N : ℕ} (D : Fin N → Type u) (i : Fin N) :=
  (j : Fin i.val) → D ⟨j.val, j.isLt.trans i.isLt⟩

/-- Choose a datum at each finite position using its entire already chosen prefix. -/
def chooseCellData {N : ℕ} (D : Fin N → Type u)
    (good : (i : Fin N) → CellPrefix D i → D i → Prop)
    (hex : ∀ i p, ∃ d, good i p d) (i : Fin N) : D i :=
  Classical.choose (hex i (fun j => chooseCellData D good hex ⟨j.val, j.isLt.trans i.isLt⟩))
termination_by i.val

theorem chooseCellData_good {N : ℕ} (D : Fin N → Type u)
    (good : (i : Fin N) → CellPrefix D i → D i → Prop)
    (hex : ∀ i p, ∃ d, good i p d) (i : Fin N) :
    good i (fun j => chooseCellData D good hex ⟨j.val, j.isLt.trans i.isLt⟩)
      (chooseCellData D good hex i) := by
  have he := chooseCellData.eq_def D good hex i
  rw [he]
  exact Classical.choose_spec (hex i _)

/-- All local prefix-dependent conditions hold for one simultaneously chosen dependent family. -/
theorem exists_adaptive_cell_choices {N : ℕ} (D : Fin N → Type u)
    (good : (i : Fin N) → CellPrefix D i → D i → Prop)
    (hex : ∀ i p, ∃ d, good i p d) :
    ∃ d : (i : Fin N) → D i, ∀ i,
      good i (fun j => d ⟨j.val, j.isLt.trans i.isLt⟩) (d i) :=
  ⟨chooseCellData D good hex, chooseCellData_good D good hex⟩

end Publication9
