module

public import Publication9.Revision20261222.DiametralCoordinates
public import Publication9.Revision20261222.WeakProducts
public import Publication9.Revision20261222.FlatProfileChain
public import Publication9.ActionReduction

/-! Flat profiles of coordinate images in Proposition 4.9. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The distances have a common limit along any ultrafilter containing the tails
of the sequence. We also specify the map that pushes the filter forward. -/
theorem flat_of_dist_sub {B : Set X} (u : ℕ → B) (hb : Bornology.IsBounded B)
    (ht : ∀ y ∈ B, ∀ z ∈ B, Tendsto (fun n => dist y (u n : X) - dist z (u n : X))
      atTop (𝓝 0)) {ω : Ultrafilter ℕ} (hω : (ω : Filter ℕ) ≤ atTop) :
    ∃ r, FlatDistanceProfile B (ω.map u) r := by
  obtain ⟨F⟩ := exists_ultrafilterDistanceFamily hb (fun n => (u n : X)) (fun n => (u n).property)
  let z : X := u 0
  have hz : z ∈ B := (u 0).property
  have hl := F.tendsto ω z
  refine ⟨F.profile ω z, ge_of_tendsto hl (Eventually.of_forall fun _ => dist_nonneg), ?_⟩
  intro y hy
  rw [Ultrafilter.coe_map, tendsto_map'_iff]
  have hlim := ((ht y hy z hz).mono_left hω).add hl
  simp only [sub_add_cancel, zero_add] at hlim
  exact hlim

variable {ι G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [UniformConvexSpace G]
    {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {p : SumCoordinates X E} {g : SumCoordinates G (fun _ : ι => ℝ)}
    {v : X → G} {a : ℕ → X} {A : Set X}

def SumCoordinates.projectedSeq (p : SumCoordinates X E) (a : ℕ → X) (i : ι) (n : ℕ) :
    p.coord i '' imageHull a :=
  ⟨p.coord i (a n), a n, subset_closure (subset_convexHull ℝ _ (mem_range_self n)), rfl⟩

theorem AbsoluteSum.flat_coordinate (h : AbsoluteSum p g v) (ha : DiametralSequence a)
    (i : ι) {ω : Ultrafilter ℕ} (hω : (ω : Filter ℕ) ≤ atTop) :
    ∃ r, FlatDistanceProfile (p.coord i '' imageHull a) (ω.map (p.projectedSeq a i)) r := by
  have hb : Bornology.IsBounded (imageHull a) := (isBounded_convexHull.mpr ha.bounded).closure
  apply flat_of_dist_sub (p.projectedSeq a i) ((p.coord i).lipschitzWith.isBounded_image hb) _ hω
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
  exact h.tendsto_coordinate_dist_sub ha hy hz i

/-- Lemma 4.2 on the image of the hull for an arbitrary property of subspaces. -/
theorem AbsoluteSum.differenceSpan_coordinate_rel {i : ι} [CompleteSpace (E i)]
    {P : Submodule ℝ (E i) → Prop} (hP : IsSubspaceProperty P)
    (h : AbsoluteSum p g v) (hw : WeaklyCompact A) (hc : Convex ℝ A)
    (hs : HasNormalStructureRel P (p.coord i '' A)) (ha : DiametralSequence a)
    (hu : range a ⊆ A) : P (differenceSpan (p.coord i '' imageHull a)) := by
  obtain ⟨ω, hω⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨r, hr⟩ := h.flat_coordinate ha i hω
  have hk : imageHull a ⊆ A := closure_minimal (convexHull_min hu hc) hw.isClosed
  have hkc : Convex ℝ (imageHull a) := (convex_convexHull ℝ _).closure
  have hkw := hw.of_closed_convex_subset isClosed_closure hkc hk
  have hn : (p.coord i '' imageHull a).Nonempty := ⟨_, (p.projectedSeq a i 0).property⟩
  exact hs.flatProfileCriterion hP (weaklyCompact_linear_image hw (p.coord i)).isBounded
    _ (image_mono hk) hn (weaklyCompact_linear_image hkw (p.coord i)).isClosed
    (hkc.linear_image (p.coord i).toLinearMap) _ r hr

theorem AbsoluteSum.hasStar_coordinate [∀ i, CompleteSpace (E i)]
    (h : AbsoluteSum p g v) (hw : WeaklyCompact A) (hc : Convex ℝ A)
    (hs : ∀ i, HasNormalStructureStar (p.coord i '' A)) (ha : DiametralSequence a)
    (hu : range a ⊆ A) (i : ι) :
    HasStar (differenceSpan (p.coord i '' imageHull a)) :=
  h.differenceSpan_coordinate_rel isSubspaceProperty_star hw hc (hs i) ha hu

end Publication9.Revision20261222
