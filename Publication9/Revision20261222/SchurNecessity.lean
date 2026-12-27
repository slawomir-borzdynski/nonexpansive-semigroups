module

public import Publication9.Revision20261222.ExampleRows
public import Publication9.Revision20261222.CZeroBox
public import Publication9.Revision20261222.LoneStar

/-! Przestrzeń c₀(ℓ₁(c₀)) nie spełnia (*) (Main-2026-12-27.tex, wiersze 547–554),
choć spełnia go każdy jej składnik ℓ₁(c₀). Uzupełnianie wierszy zerami zanurza w niej
izometrycznie przestrzeń X z `ExampleRows`. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical ENNReal ZeroAtInfty
namespace Publication9.Revision20261222

section Map
variable {ι : Type} {E F : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]

/-- Suma c₀ rodziny izometrii liniowych. -/
def cZeroSumMap (J : ∀ i, E i →ₗᵢ[ℝ] F i) : CZeroSum E →ₗᵢ[ℝ] CZeroSum F where
  toFun x := cZeroMk (fun i => J i (x.1 i)) (fun i => ‖x.1 i‖) x.2
    fun i => ((J i).norm_map _).le
  map_add' x y := Subtype.ext (lp.ext (funext fun i => (J i).map_add (x.1 i) (y.1 i)))
  map_smul' a x := Subtype.ext (lp.ext (funext fun i => (J i).map_smul a (x.1 i)))
  norm_map' x := by
    refine le_antisymm ((cZeroSum_norm_le_iff (norm_nonneg x)).mpr fun i => ?_)
      ((cZeroSum_norm_le_iff (norm_nonneg _)).mpr fun i => ?_)
    · exact ((J i).norm_map (x.1 i)).trans_le (cZeroSum_norm_coord_le x i)
    · refine ((J i).norm_map (x.1 i)).symm.trans_le ?_
      exact cZeroSum_norm_coord_le
        (cZeroMk (fun i => J i (x.1 i)) (fun i => ‖x.1 i‖) x.2 fun i => ((J i).norm_map _).le) i

end Map

/-- Uzupełnienie wiersza ℓ₁ⁿ(c₀) zerami do elementu ℓ₁(c₀). -/
def loneRowExtend (n : ℕ) : LoneRow n →ₗᵢ[ℝ] LoneCZero where
  toFun x := ∑ i : Fin n, lp.single (E := fun _ : ℕ => C₀(ℕ, ℝ)) 1 (i : ℕ) (x i)
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      lp.single_add (E := fun _ : ℕ => C₀(ℕ, ℝ)) 1 (i : ℕ) (x i) (y i)
  map_smul' a x := by
    rw [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      lp.single_smul (E := fun _ : ℕ => C₀(ℕ, ℝ)) 1 (i : ℕ) a (x i)
  norm_map' x := by
    let f (k : ℕ) : C₀(ℕ, ℝ) := if h : k < n then x ⟨k, h⟩ else 0
    have hf (i : Fin n) : f i = x i := dite_eq_left i.isLt
    change ‖∑ i : Fin n, lp.single (E := fun _ : ℕ => C₀(ℕ, ℝ)) 1 (i : ℕ) (x i)‖ = ‖x‖
    have h1 := lp.norm_sum_single (E := fun _ : ℕ => C₀(ℕ, ℝ)) (p := 1) (by simp) f
      (Finset.range n)
    simp only [ENNReal.toReal_one, Real.rpow_one] at h1
    rw [Finset.sum_range, Finset.sum_range] at h1
    simp only [hf] at h1
    rw [h1, PiLp.norm_eq_of_L1]

/-- Każdy składnik ℓ₁ⁿ(c₀) przestrzeni X spełnia (*). -/
theorem hasStar_loneRow (n : ℕ) : HasStar (LoneRow n) := by
  refine hasStar_of_bounded_below hasStar_lone_cZero (loneRowExtend n).toContinuousLinearMap
    (c := 1) one_pos fun y => ?_
  rw [one_mul]
  exact ((loneRowExtend n).norm_map y).ge

/-- Wiersz 554: przestrzeń c₀(ℓ₁(c₀)) nie spełnia (*). -/
theorem not_hasStar_cZeroSum_lone : ¬ HasStar (CZeroSum fun _ : ℕ => LoneCZero) := by
  intro h
  let J := cZeroSumMap fun m => loneRowExtend (m + 1)
  refine not_hasStar_exampleX (hasStar_of_bounded_below h J.toContinuousLinearMap one_pos fun y => ?_)
  rw [one_mul]
  exact (J.norm_map y).ge

end Publication9.Revision20261222
