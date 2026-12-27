module

public import Publication9.Revision20261222.DiametralFlat
public import Publication9.Revision20261222.SubspaceSum
public import Publication9.Revision20261222.NormalStructureEquivalences
public import Publication9.Revision20261222.NormalRetraction

/-! Propozycja 4.9, wiersze 516–518 i 523–528 w Main-2026-12-22.tex. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {ι X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [UniformConvexSpace G]
    {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {p : SumCoordinates X E} {g : SumCoordinates G (fun _ : ι => ℝ)}
    {v : X → G} {A : Set X}

/-- Słaba normalna struktura przestrzeni. -/
def HasWeakNormalStructure (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ D : Set X, WeaklyCompact D → Convex ℝ D → HasNormalStructure D

theorem normalStructureStar_of_star_or_weakNormal (hw : WeaklyCompact A) (hc : Convex ℝ A)
    (hs : HasStar X ∨ HasWeakNormalStructure X) : HasNormalStructureStar A := by
  exact hs.elim (fun h => h.normalStructureStar A) (fun h => (h A hw hc).star hw.isBounded)

variable [CompleteSpace X] [∀ i, CompleteSpace (E i)]

theorem AbsoluteSum.normalStructureStar (h : AbsoluteSum p g v)
    (hw : WeaklyCompact A) (hc : Convex ℝ A) (hs : ∀ i, HasNormalStructureStar (p.coord i '' A)) :
    HasNormalStructureStar A := by
  apply (normalStructureStar_iff_diametralSequence hw hc).mpr
  intro a hu ha
  have hh := h.hasStar_differenceSpan (K := imageHull a) (h.hasStar_coordinate hw hc hs ha hu)
  have hk : range a ⊆ imageHull a := (subset_convexHull ℝ _).trans subset_closure
  have hn := (range_nonempty a).mono hk
  exact ((hasStar_closedSpan_iff_differenceSpan hn).mpr hh).of_submodule_le
    (Submodule.topologicalClosure_mono (Submodule.span_mono hk))

theorem AbsoluteSum.normalStructureStar_of_factors (h : AbsoluteSum p g v)
    (hw : WeaklyCompact A) (hc : Convex ℝ A)
    (hs : ∀ i, HasStar (E i) ∨ HasWeakNormalStructure (E i)) : HasNormalStructureStar A := by
  exact h.normalStructureStar hw hc fun i =>
    normalStructureStar_of_star_or_weakNormal (weaklyCompact_linear_image hw (p.coord i))
      (hc.linear_image (p.coord i).toLinearMap) (hs i)

theorem AbsoluteSum.rf0InvLR (h : AbsoluteSum p g v) (hn : A.Nonempty)
    (hw : WeaklyCompact A) (hc : Convex ℝ A) (hs : ∀ i, HasNormalStructureStar (p.coord i '' A)) :
    HasRF0InvLR A := by
  exact rf0InvLR_of_normalStructureStar hn hw hc (h.normalStructureStar hw hc hs)

end Publication9.Revision20261222
