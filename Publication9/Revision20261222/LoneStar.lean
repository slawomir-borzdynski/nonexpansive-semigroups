module

public import Publication9.Revision20261222.SumCoordinates
public import Publication9.Revision20261222.CZeroStar
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-! Lemat 4.8 dla sumy ℓ₁ oraz wiersz 513 w Main-2026-12-22.tex. -/

@[expose] public section
noncomputable section
open Set
open scoped Classical ZeroAtInfty
namespace Publication9.Revision20261222

variable {ι : Type} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

def loneCoordinates (E : ι → Type) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] : SumCoordinates (lp E 1) E where
  coord := lp.evalCLM (𝕜 := ℝ) (E := E) (p := 1)
  put := lp.singleContinuousLinearMap (𝕜 := ℝ) (p := 1) (E := E)
  norm_put i x := lp.norm_single (p := 1) zero_lt_one i x
  same i x := lp.single_apply_self 1 i x
  other i j h x := lp.single_apply_ne 1 j x h
  expansion x := lp.hasSum_single (by simp) x

theorem lone_additive (s : Finset ι) (x : lp E 1) :
    ‖(loneCoordinates E).cut s x‖ + ‖x - (loneCoordinates E).cut s x‖ = ‖x‖ := by
  have hp : 0 < (1 : ENNReal).toReal := by simp
  have he := (lp.norm_sum_single hp (fun i => x i) s).trans
    (lp.norm_sub_norm_compl_sub_single hp x s).symm
  simp only [ENNReal.toReal_one, Real.rpow_one] at he
  exact eq_sub_iff_add_eq.mp he

theorem hasStar_lone (hs : ∀ i, HasStar (E i)) : HasStar (lp E 1) := by
  exact (loneCoordinates E).hasStar_of_additive hs lone_additive

/-- Suma przeliczalna przestrzeni c₀ z normą ℓ₁. -/
abbrev LoneCZero := lp (fun _ : ℕ => C₀(ℕ, ℝ)) 1

theorem hasStar_lone_cZero : HasStar LoneCZero := by
  exact hasStar_lone (E := fun _ : ℕ => C₀(ℕ, ℝ)) fun _ => hasStar_cZero

theorem lone_cZero_rf0InvLR {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (e : X ≃L[ℝ] LoneCZero) {D : Set X}
    (hn : D.Nonempty) (hw : WeaklyCompact D) (hc : Convex ℝ D) : HasRF0InvLR D := by
  exact rf0InvLR_of_hasStar hn hw hc (hasStar_lone_cZero.of_equiv e)

end Publication9.Revision20261222
