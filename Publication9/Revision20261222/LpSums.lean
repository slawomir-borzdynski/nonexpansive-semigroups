module

public import Publication9.Revision20261222.ExampleSpans
public import Publication9.Revision20261222.SumNormalStructureRNP

/-! The ℓ_p-sum as an absolute sum. For 1 < p < ∞ this module
assumes uniform convexity of ℓ_p(ι). LpUniformConvex proves
it and gives the unconditional results. For p = 2 it
follows from the inner product. LoneStar treats p = 1. -/

@[expose] public section
noncomputable section
open Set
open scoped Classical ENNReal
namespace Publication9.Revision20261222

variable {ι : Type} (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (E : ι → Type)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- Coordinates in the ℓ_p-sum of a family of spaces for 1 ≤ p < ∞. -/
def lpCoordinates (ht : p ≠ ∞) : SumCoordinates (lp E p) E where
  coord := lp.evalCLM (𝕜 := ℝ) (E := E) (p := p)
  put := lp.singleContinuousLinearMap (𝕜 := ℝ) (p := p) (E := E)
  norm_put i x := lp.norm_single (p := p) (zero_lt_one.trans_le hp.out) i x
  same i x := lp.single_apply_self p i x
  other _ j h x := lp.single_apply_ne p j x h
  expansion x := lp.hasSum_single ht x

/-- The family v(x) of coordinate norms. -/
def lpNorms (x : lp E p) : lp (fun _ : ι => ℝ) p := ⟨fun i => ‖x i‖, (lp.memℓp x).norm⟩

variable {p E}

omit [∀ i, NormedSpace ℝ (E i)] in
theorem lp_norm_eq_of_coord {F : ι → Type} [∀ i, NormedAddCommGroup (F i)] (ht : p ≠ ∞)
    (x : lp E p) (y : lp F p) (h : ∀ i, ‖x i‖ = ‖y i‖) : ‖x‖ = ‖y‖ := by
  have h0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp.out).ne' ht
  rw [lp.norm_eq_tsum_rpow h0, lp.norm_eq_tsum_rpow h0]
  simp only [h]

/-- The ℓ_p-sum is an absolute sum with G = ℓ_p(ι). -/
theorem lp_absoluteSum (ht : p ≠ ∞) :
    AbsoluteSum (lpCoordinates p E ht) (lpCoordinates p (fun _ : ι => ℝ) ht) (lpNorms p E) where
  absolute x y h := lp_norm_eq_of_coord ht x y h
  coord _ _ := rfl
  norm x := lp_norm_eq_of_coord ht _ _ fun i => norm_norm (x i)

section UniformlyConvex

variable [UniformConvexSpace (lp (fun _ : ι => ℝ) p)]

/-- Lemma 4.8 for ℓ_p-sums assuming uniform convexity of ℓ_p(ι). -/
theorem hasStar_lp (ht : p ≠ ∞) (hs : ∀ i, HasStar (E i)) : HasStar (lp E p) :=
  (lp_absoluteSum ht).hasStar hs

variable [∀ i, CompleteSpace (E i)] {A : Set (lp E p)}

/-- Proposition 4.9 for ℓ_p-sums assuming uniform convexity of ℓ_p(ι). -/
theorem normalStructureStar_lp (ht : p ≠ ∞) (hw : WeaklyCompact A) (hc : Convex ℝ A)
    (hs : ∀ i, HasNormalStructureStar ((fun x : lp E p => x i) '' A)) :
    HasNormalStructureStar A :=
  (lp_absoluteSum ht).normalStructureStar hw hc hs

theorem normalStructureStar_lp_of_factors (ht : p ≠ ∞) (hw : WeaklyCompact A)
    (hc : Convex ℝ A) (hs : ∀ i, HasStar (E i) ∨ HasWeakNormalStructure (E i)) :
    HasNormalStructureStar A :=
  (lp_absoluteSum ht).normalStructureStar_of_factors hw hc hs

theorem rf0InvLR_lp (ht : p ≠ ∞) (hn : A.Nonempty) (hw : WeaklyCompact A) (hc : Convex ℝ A)
    (hs : ∀ i, HasNormalStructureStar ((fun x : lp E p => x i) '' A)) : HasRF0InvLR A :=
  (lp_absoluteSum ht).rf0InvLR hn hw hc hs

end UniformlyConvex

/-- The space ℓ₂(ι) is uniformly convex. -/
theorem uniformConvexSpace_ltwo (ι : Type) : UniformConvexSpace (lp (fun _ : ι => ℝ) 2) :=
  inferInstance

/-- Lemma 4.8 for ℓ₂-sums without additional assumptions. -/
theorem hasStar_ltwo (hs : ∀ i, HasStar (E i)) : HasStar (lp E 2) :=
  hasStar_lp (by simp) hs

variable [∀ i, CompleteSpace (E i)] {A : Set (lp E 2)}

/-- Proposition 4.9 for ℓ₂-sums without additional assumptions. -/
theorem normalStructureStar_ltwo (hw : WeaklyCompact A) (hc : Convex ℝ A)
    (hs : ∀ i, HasNormalStructureStar ((fun x : lp E 2 => x i) '' A)) :
    HasNormalStructureStar A :=
  normalStructureStar_lp (by simp) hw hc hs

theorem normalStructureStar_ltwo_of_factors (hw : WeaklyCompact A) (hc : Convex ℝ A)
    (hs : ∀ i, HasStar (E i) ∨ HasWeakNormalStructure (E i)) : HasNormalStructureStar A :=
  normalStructureStar_lp_of_factors (by simp) hw hc hs

theorem rf0InvLR_ltwo (hn : A.Nonempty) (hw : WeaklyCompact A) (hc : Convex ℝ A)
    (hs : ∀ i, HasNormalStructureStar ((fun x : lp E 2 => x i) '' A)) : HasRF0InvLR A :=
  rf0InvLR_lp (by simp) hn hw hc hs

end Publication9.Revision20261222
