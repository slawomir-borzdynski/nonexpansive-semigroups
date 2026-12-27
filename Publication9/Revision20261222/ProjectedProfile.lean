module

public import Publication9.ActionReduction
public import Publication9.Revision20261222.StarProjection
public import Publication9.Revision20261222.CoordinateProfile
public import Publication9.Revision20261222.TreesOfIncrements

/-! Twierdzenie 4.3, wiersze 435–436 w Main-2026-12-22.tex. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace Publication9.Revision20261222

variable {X Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem imageHull_linear_subset {I : Type} {U : I → Y} (hw : WeaklyCompact (imageHull U))
    (P : Y →L[ℝ] Z) : imageHull (P ∘ U) ⊆ P '' imageHull U := by
  have hs : range (P ∘ U) ⊆ P '' imageHull U := by
    rintro _ ⟨i, rfl⟩
    exact ⟨U i, subset_closure (subset_convexHull ℝ _ (mem_range_self i)), rfl⟩
  have hc : Convex ℝ (imageHull U) := (convex_convexHull ℝ _).closure
  exact closure_minimal (convexHull_min hs (hc.linear_image P.toLinearMap))
    (weaklyCompact_linear_image hw P).isClosed

variable {S ι : Type} [Monoid S] [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X} {T : NonexpansiveAction S C}
    {A : S → Set X} {L : S → Set (Ultrafilter C)} {d : S} {k : ℝ}
    {U : C → ι → Y} {D : ι → Set Y}

omit [NormedSpace ℝ X] in
theorem ProfileFamily.subsingleton_of_radius_nonpos (hL : ProfileFamily T A L)
    (hr : relativeChebyshevRadius C ≤ 0) : C.Subsingleton := by
  intro x hx y hy
  obtain ⟨ν, hν⟩ := hL.nonempty 1
  have he : dist x y ≤ relativeChebyshevRadius C + relativeChebyshevRadius C := by
    apply ge_of_tendsto ((hL.profile 1 ν hν x hx).add (hL.profile 1 ν hν y hy))
    refine Eventually.of_forall fun z => ?_
    simpa only [dist_eq_norm] using dist_triangle_left x y (z : X)
  exact dist_le_zero.mp (he.trans (add_nonpos hr hr))

omit [NormedSpace ℝ X] [Monoid S] in
theorem HasImageProfile.starProjection_profile [CompleteSpace Y]
    (hU : HasImageProfile L d k U) (hd : ∀ i, WeaklyCompact (D i))
    (hs : ∀ i, HasNormalStructureStar (D i)) (hk : imageHull U ⊆ univ.pi D) :
    HasImageProfile L d k (starProjection (imageHull U) ∘ U) ∧
      HasStar (differenceSpan (imageHull (starProjection (imageHull U) ∘ U))) := by
  let K := imageHull U
  let P := starProjection K
  have hsub : imageHull (P ∘ U) ⊆ P '' K := imageHull_linear_subset hU.compact P
  have hle (b : C) (y : ι → Y) : ‖P (U b) - P y‖ ≤ ‖U b - y‖ :=
    pi_norm_comp_le (U b - y) (fun i : starIndices K => i.val)
  refine ⟨⟨hU.pos, hU.le_one, fun b x => (hle b (U x)).trans (hU.lipschitz b x),
    (weaklyCompact_linear_image hU.compact P).of_closed_convex_subset isClosed_closure
      (convex_convexHull ℝ _).closure hsub, ?_⟩,
    (hasStar_starProjection K).of_submodule_le (differenceSpan_mono hsub)⟩
  intro ν hν z hz
  obtain ⟨y, hy, rfl⟩ := hsub hz
  have hu : range U ⊆ K := (subset_convexHull ℝ _).trans subset_closure
  obtain ⟨i, hi, ht⟩ := exists_star_coordinate hd hs hU.compact
    (convex_convexHull ℝ _).closure hk hu (hU.profile ν hν)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (ht y hy) (hU.profile ν hν y hy)
    (fun b => norm_le_pi_norm (P (U b) - P y) (⟨i, hi⟩ : starIndices K)) (fun b => hle b y)

theorem subsingleton_of_product_profile [CompleteSpace Y] (hLR : LeftReversible S)
    (hn : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hmin : MinimalInvariant T) (h1 : ∀ x ∈ C, T.map 1 x = x)
    (hA : Minimal (ClosedConvexFamily T) A)
    (hU : HasImageProfile (minimalProfileUnion T A) d k U)
    (hd : ∀ i, WeaklyCompact (D i)) (hs : ∀ i, HasNormalStructureStar (D i))
    (hk : imageHull U ⊆ univ.pi D) : C.Subsingleton := by
  have hL := minimalProfileUnion_profiles hLR hn hw hc hmin h1 hA.1
  apply hL.subsingleton_of_radius_nonpos
  obtain ⟨hp, hstar⟩ := hU.starProjection_profile hd hs hk
  exact le_of_not_gt fun hr => trees_of_increments hLR hn hw hc hmin h1 hA hp hr hstar

end Publication9.Revision20261222
