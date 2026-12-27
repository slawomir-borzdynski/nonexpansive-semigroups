module

public import Publication9.ActionResponseCurves

/-! Preservation of Main.tex eq:orbit-response under eq:response-update,
for a supplied refinement and supplied factors r_b * ℓ_b = v. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
local infixr:25 " →ₛ " => MeasureTheory.SimpleFunc

namespace Publication9
namespace ColourPartition

/-- The fine cell index determines the coarse index on the actual colouring interval. -/
structure Refinement (Q P : ColourPartition) where
  parent : Fin Q.size → Fin P.size
  index_eq : ∀ t ∈ Ioc (0 : ℝ) 1, parent (Q.index t) = P.index t

theorem Refinement.cell_subset {Q P : ColourPartition} (R : Refinement Q P) (b : Fin Q.size) :
    Q.cell b ∩ Ioc (0 : ℝ) 1 ⊆ P.cell (R.parent b) := by
  intro t ht
  change P.index t = R.parent b
  exact (R.index_eq t ht.2).symm.trans (congrArg R.parent ht.1)

def Refinement.refl (P : ColourPartition) : Refinement P P :=
  ⟨id, fun _ _ => rfl⟩

end ColourPartition

variable {X S : Type} [NormedAddCommGroup X] {K : Set X}

namespace Colouring

/-- Applying local maps commutes with the passage to any simple representative. -/
theorem localMap_ofSimple (Q : ColourPartition) (A : Fin Q.size → X → X)
    (hA : ∀ b, MapsTo (A b) K K) (f : ℝ →ₛ X) (hf : IntervalStep f)
    (hm : ∀ t, f t ∈ K) :
    localMap Q A hA (ofSimple f hf hm) =
      ofSimple (combineSimple A Q.index f) (Q.step.combine hf A)
        (fun t => hA (Q.index t) (hm t)) := by
  apply Subtype.ext
  apply simpleColourL1_congr
  have heq : rep (ofSimple f hf hm) =ᵐ[colouringMeasure] f :=
    (Integrable.toL1_eq_toL1_iff _ _
      (rep (ofSimple f hf hm)).integrable_of_isFiniteMeasure
      f.integrable_of_isFiniteMeasure).mp (rep_L1 (ofSimple f hf hm))
  exact heq.mono (fun t ht => congrArg (A (Q.index t)) ht)

end Colouring

variable [Semigroup S]

/-- Coarse labels describe exactly a coarse-cell-constant orbit colouring. -/
theorem orbitColouring_index (T : NonexpansiveAction S K) (P : ColourPartition)
    (a : Fin P.size → S) (y : K) :
    orbitColouring T (P.index.map a) (P.step.map a) y =
      Colouring.ofSimple (P.index.map (fun i => T.map (a i) y.val)) (P.step.map _)
        (fun t => T.mapsTo (a (P.index t)) y.property) := by
  apply Subtype.ext
  change simpleColourL1 _ = simpleColourL1 _
  congr 1

variable [NormedSpace ℝ X] [CompleteSpace X]

theorem average_orbitColouring_index (hc : Convex ℝ K) (T : NonexpansiveAction S K)
    (P : ColourPartition) (a : Fin P.size → S) (y : K) :
    Colouring.average P hc (orbitColouring T (P.index.map a) (P.step.map a) y) =
      orbitColouring T (P.index.map a) (P.step.map a) y := by
  rw [orbitColouring_index]
  exact Colouring.average_fixes_index P hc (fun i => T.map (a i) y.val)
    (fun i => T.mapsTo (a i) y.property)

omit [NormedSpace ℝ X] [CompleteSpace X] in
/-- M applied to the new orbit colouring equals the old colouring at U_v y. -/
theorem localMap_orbit_refinement (T : NonexpansiveAction S K) (P Q : ColourPartition)
    (R : ColourPartition.Refinement Q P) (a : Fin P.size → S)
    (r ℓ : Fin Q.size → S) (v : S) (hfactor : ∀ b, r b * ℓ b = v) (y : K) :
    Colouring.localMap Q (fun b => T.map (a (R.parent b) * r b))
      (fun b => T.mapsTo (a (R.parent b) * r b))
      (orbitColouring T (Q.index.map ℓ) (Q.step.map ℓ) y) =
      orbitColouring T ((P.index.map a).map (fun s => s * v)) ((P.step.map a).map _) y := by
  apply (Colouring.localMap_ofSimple Q (fun b => T.map (a (R.parent b) * r b))
    (fun b => T.mapsTo (a (R.parent b) * r b))
    ((Q.index.map ℓ).map (fun s => T.map s y.val)) ((Q.step.map ℓ).map _)
    (fun t => T.mapsTo (ℓ (Q.index t)) y.property)).trans
  apply Subtype.ext
  apply simpleColourL1_congr
  have hmem : ∀ᵐ t ∂colouringMeasure, t ∈ Ioc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [hmem] with t ht
  change T.map (a (R.parent (Q.index t)) * r (Q.index t)) (T.map (ℓ (Q.index t)) y.val) =
    T.map (a (P.index t) * v) y.val
  rw [← T.mul_apply _ _ y.val y.property, mul_assoc, hfactor, R.index_eq t ht]

/-- The updated response satisfies the new orbit equation for h⁺=ℓ_b and g⁺=gv.
Existence of the supplied factors and lifting the ultrafilter are separate tasks. -/
theorem OrbitResponse.update_refinement {T : NonexpansiveAction S K} {A : ColourResponse K}
    (hc : Convex ℝ K) (P Q : ColourPartition) (R : ColourPartition.Refinement Q P)
    (a : Fin P.size → S) (r ℓ : Fin Q.size → S) (g v : S)
    (hfactor : ∀ b, r b * ℓ b = v)
    (hA : OrbitResponse T A (P.index.map a) (P.step.map a) g) :
    OrbitResponse T
      (A.update P Q hc (fun b => T.map (a (R.parent b) * r b))
        (fun b => T.mapsTo (a (R.parent b) * r b))
        (fun b => T.nonexpansive (a (R.parent b) * r b)))
      (Q.index.map ℓ) (Q.step.map ℓ) (g * v) := by
  intro y
  change (A.toFun (Colouring.average P hc
    (Colouring.localMap Q (fun b => T.map (a (R.parent b) * r b)) _
      (orbitColouring T (Q.index.map ℓ) (Q.step.map ℓ) y)))).val = T.map (g * v) y.val
  rw [localMap_orbit_refinement T P Q R a r ℓ v hfactor y,
    orbitColouring_mul T (P.index.map a) (P.step.map a) v y, average_orbitColouring_index]
  exact (hA ⟨T.map v y.val, T.mapsTo v y.property⟩).trans
    (T.mul_apply g v y.val y.property).symm

end Publication9
