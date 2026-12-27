module

public import Publication9.Revision20261222.ExampleSpans
public import Publication9.Revision20261222.SumNormalStructureRNP

/-! Sumy ℓ_p jako przykład sumy względem G, wiersze 36 i 497 w Main-2026-12-22.tex.
Dla 1 < p < ∞ jednostajna wypukłość ℓ_p(ι) jest tu założeniem, a jej dowód
i wersje bez założeń są w LpUniformConvex. Dla p = 2 wynika z iloczynu skalarnego.
Przypadek p = 1 jest w LoneStar. -/

@[expose] public section
noncomputable section
open Set
open scoped Classical ENNReal
namespace Publication9.Revision20261222

variable {ι : Type} (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (E : ι → Type)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- Współrzędne w sumie ℓ_p rodziny przestrzeni, 1 ≤ p < ∞. -/
def lpCoordinates (ht : p ≠ ∞) : SumCoordinates (lp E p) E where
  coord := lp.evalCLM (𝕜 := ℝ) (E := E) (p := p)
  put := lp.singleContinuousLinearMap (𝕜 := ℝ) (p := p) (E := E)
  norm_put i x := lp.norm_single (p := p) (zero_lt_one.trans_le hp.out) i x
  same i x := lp.single_apply_self p i x
  other _ j h x := lp.single_apply_ne p j x h
  expansion x := lp.hasSum_single ht x

/-- Ciąg norm współrzędnych, czyli v(x) z wiersza 498. -/
def lpNorms (x : lp E p) : lp (fun _ : ι => ℝ) p := ⟨fun i => ‖x i‖, (lp.memℓp x).norm⟩

variable {p E}

omit [∀ i, NormedSpace ℝ (E i)] in
theorem lp_norm_eq_of_coord {F : ι → Type} [∀ i, NormedAddCommGroup (F i)] (ht : p ≠ ∞)
    (x : lp E p) (y : lp F p) (h : ∀ i, ‖x i‖ = ‖y i‖) : ‖x‖ = ‖y‖ := by
  have h0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp.out).ne' ht
  rw [lp.norm_eq_tsum_rpow h0, lp.norm_eq_tsum_rpow h0]
  simp only [h]

/-- Suma ℓ_p rodziny przestrzeni jest sumą względem G = ℓ_p(ι). -/
theorem lp_absoluteSum (ht : p ≠ ∞) :
    AbsoluteSum (lpCoordinates p E ht) (lpCoordinates p (fun _ : ι => ℝ) ht) (lpNorms p E) where
  absolute x y h := lp_norm_eq_of_coord ht x y h
  coord _ _ := rfl
  norm x := lp_norm_eq_of_coord ht _ _ fun i => norm_norm (x i)

section UniformlyConvex

variable [UniformConvexSpace (lp (fun _ : ι => ℝ) p)]

/-- Lemat 4.8 dla sum ℓ_p, przy jednostajnej wypukłości ℓ_p(ι). -/
theorem hasStar_lp (ht : p ≠ ∞) (hs : ∀ i, HasStar (E i)) : HasStar (lp E p) :=
  (lp_absoluteSum ht).hasStar hs

variable [∀ i, CompleteSpace (E i)] {A : Set (lp E p)}

/-- Propozycja 4.9 dla sum ℓ_p, przy jednostajnej wypukłości ℓ_p(ι). -/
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

/-- ℓ₂(ι) jest jednostajnie wypukła. -/
theorem uniformConvexSpace_ltwo (ι : Type) : UniformConvexSpace (lp (fun _ : ι => ℝ) 2) :=
  inferInstance

/-- Lemat 4.8 dla sum ℓ₂, bez dodatkowych założeń. -/
theorem hasStar_ltwo (hs : ∀ i, HasStar (E i)) : HasStar (lp E 2) :=
  hasStar_lp (by simp) hs

variable [∀ i, CompleteSpace (E i)] {A : Set (lp E 2)}

/-- Propozycja 4.9 dla sum ℓ₂, bez dodatkowych założeń. -/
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
