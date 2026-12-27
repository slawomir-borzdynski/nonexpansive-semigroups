module

public import Publication9.Revision20261222.SumNormalStructure
public import Publication9.Revision20261222.ProductFactors
public import Publication9.Revision20261222.NormalStructureRNP
public import Publication9.Revision20261222.RNPSum

/-! Propozycja 4.9 z NS_RNP w miejsce NS_*, wiersze 516–518, 523–528 i 537
w Main-2026-12-22.tex. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

/-- Zbiór ograniczony z normalną strukturą ma NS_RNP. -/
theorem HasNormalStructure.rnp {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {A : Set X} (h : HasNormalStructure A) (hb : Bornology.IsBounded A) :
    HasNormalStructureRNP A := by
  intro D hd _ hcl hc hall
  by_contra hf
  obtain ⟨x, hx, hn⟩ := h D hd hcl hc (isSubspaceProperty_rnp.diam_pos (hb.subset hd) hf)
  exact hn (hall x hx)

theorem normalStructureRNP_of_rnp_or_weakNormal {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {A : Set X} (hw : WeaklyCompact A) (hc : Convex ℝ A)
    (hs : HasRNP X ∨ HasWeakNormalStructure X) : HasNormalStructureRNP A :=
  hs.elim (fun h => .of_hasRNP h A) (fun h => (h A hw hc).rnp hw.isBounded)

variable {ι X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [UniformConvexSpace G]
    {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {p : SumCoordinates X E} {g : SumCoordinates G (fun _ : ι => ℝ)}
    {v : X → G} {A : Set X} [CompleteSpace X] [∀ i, CompleteSpace (E i)]

/-- Wiersz 527 z RNP: V(K) leży w sumie przestrzeni V(P_i K). -/
theorem AbsoluteSum.hasRNP_differenceSpan (h : AbsoluteSum p g v) {K : Set X}
    (hs : ∀ i, HasRNP (differenceSpan (p.coord i '' K))) : HasRNP (differenceSpan K) := by
  let V (i : ι) := differenceSpan (p.coord i '' K)
  have hV (i : ι) : IsClosed (V i : Set (E i)) := isClosed_differenceSpan _
  have (i : ι) : CompleteSpace (V i) := (hV i).completeSpace_coe
  have hc := p.isClosed_subspaceSum hV
  have : CompleteSpace (p.subspaceSum V) := hc.completeSpace_coe
  exact isSubspaceProperty_rnp.mono (isClosed_differenceSpan K) hc
    (fun x hx i => maps_differenceSpan (p.coord i) (mapsTo_image (p.coord i) K) hx)
    ((h.restrictSum V).hasRNP hs)

/-- Propozycja 4.9 dla NS_RNP. -/
theorem AbsoluteSum.normalStructureRNP (h : AbsoluteSum p g v)
    (hw : WeaklyCompact A) (hc : Convex ℝ A) (hs : ∀ i, HasNormalStructureRNP (p.coord i '' A)) :
    HasNormalStructureRNP A := by
  refine ((flat_profile_equivalences_rnp hw.isBounded hc).2 hw).1.mpr fun a hu ha => ?_
  have hk : range a ⊆ imageHull a := (subset_convexHull ℝ _).trans subset_closure
  have hh := h.hasRNP_differenceSpan (K := imageHull a) fun i =>
    h.differenceSpan_coordinate_rel isSubspaceProperty_rnp hw hc (hs i) ha hu
  exact (hasRNP_closedSpan_iff_differenceSpan (range_nonempty a)).mpr
    (isSubspaceProperty_rnp.differenceSpan_mono hk hh)

theorem AbsoluteSum.normalStructureRNP_of_factors (h : AbsoluteSum p g v)
    (hw : WeaklyCompact A) (hc : Convex ℝ A)
    (hs : ∀ i, HasRNP (E i) ∨ HasWeakNormalStructure (E i)) : HasNormalStructureRNP A :=
  h.normalStructureRNP hw hc fun i =>
    normalStructureRNP_of_rnp_or_weakNormal (weaklyCompact_linear_image hw (p.coord i))
      (hc.linear_image (p.coord i).toLinearMap) (hs i)

/-- Wniosek o retrakcji w propozycji 4.9 dla NS_RNP. -/
theorem AbsoluteSum.rf0InvLR_of_rnp (h : AbsoluteSum p g v) (hn : A.Nonempty)
    (hw : WeaklyCompact A) (hc : Convex ℝ A) (hs : ∀ i, HasNormalStructureRNP (p.coord i '' A)) :
    HasRF0InvLR A :=
  h.rf0InvLR hn hw hc fun i => (hs i).star

/-- Skończone sumy z normą maksimum, wiersze 519 i 534, dla NS_RNP. -/
theorem rf0InvLR_pi_of_rnp {κ : Type} [Fintype κ] {Y : κ → Type}
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)] [∀ j, CompleteSpace (Y j)]
    {K : Set (∀ j, Y j)} (hn : K.Nonempty) (hw : WeaklyCompact K) (hc : Convex ℝ K)
    (hs : ∀ j, HasNormalStructureRNP ((fun y : ∀ j, Y j => y j) '' K)) : HasRF0InvLR K :=
  rf0InvLR_pi hn hw hc fun j => (hs j).star

end Publication9.Revision20261222
