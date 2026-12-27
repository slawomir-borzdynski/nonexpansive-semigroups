module

public import Publication9.Revision20261222.MinimalConvexFamilies
import Publication9.UltrafilterDistanceProfiles
import Publication9.ActionReduction

/-! The image profile and the homothety
example preceding Definition 3.2. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {S X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {C : Set X}

/-- The set B in the target space of U. -/
def imageHull {I : Type} (U : I → Y) : Set Y := closure (convexHull ℝ (range U))

/-- The hypotheses on U in Section 3, including equality (3.3). -/
structure HasImageProfile (L : S → Set (Ultrafilter C)) (d : S) (k : ℝ) (U : C → Y) : Prop where
  pos : 0 < k
  le_one : k ≤ 1
  lipschitz : ∀ b x : C, ‖U b - U x‖ ≤ k * ‖(b : X) - x‖
  compact : WeaklyCompact (imageHull U)
  profile : ∀ ν ∈ L d, ∀ y ∈ imageHull U,
    Tendsto (fun b => ‖U b - y‖) (ν : Filter C) (𝓝 (k * relativeChebyshevRadius C))

section
variable [Monoid S] {T : NonexpansiveAction S C} {A : S → Set X}
    {L : S → Set (Ultrafilter C)} {d : S} {k : ℝ}

omit [NormedSpace ℝ X] in
/-- The upper bound in (3.3) and existence of the limit.
A bounded image suffices to construct the profile. -/
theorem image_profile_le (hL : ProfileFamily T A L) (U : C → Y)
    (hlip : ∀ b x : C, ‖U b - U x‖ ≤ k * ‖(b : X) - x‖)
    (hb : Bornology.IsBounded (range U)) {ν : Ultrafilter C} (hν : ν ∈ L d)
    {y : Y} (hy : y ∈ imageHull U) :
    ∃ R ≤ k * relativeChebyshevRadius C,
      Tendsto (fun b => ‖U b - y‖) (ν : Filter C) (𝓝 R) := by
  let : Nonempty C := nonempty_of_neBot (ν : Filter C)
  obtain ⟨F⟩ := exists_ultrafilterDistanceFamily hb U (fun b => mem_range_self b)
  have ht (z : Y) : Tendsto (fun b => ‖U b - z‖) (ν : Filter C) (𝓝 (F.profile ν z)) := by
    simpa only [dist_eq_norm, norm_sub_rev] using F.tendsto ν z
  refine ⟨F.profile ν y, ?_, ht y⟩
  let R := k * relativeChebyshevRadius C
  have hsub : range U ⊆ {z | F.profile ν z ≤ R} := by
    rintro _ ⟨x, rfl⟩
    exact le_of_tendsto_of_tendsto (ht (U x))
      ((hL.profile d ν hν x x.property).const_mul k) (Eventually.of_forall fun b => hlip b x)
  have hc : Convex ℝ {z | F.profile ν z ≤ R} := by
    simpa only [mem_univ, true_and] using (F.convex ν).convex_le R
  exact closure_minimal (convexHull_min hsub hc)
    (isClosed_le (F.lipschitz ν).continuous continuous_const) hy

/-- Compose the action map with the homothety of center c and ratio k. -/
def homothetyImage (T : NonexpansiveAction S C) (d : S) (c : C) (k : ℝ) (b : C) : X :=
  T.map d (AffineMap.homothety (c : X) k (b : X))

/-- The example following (3.3), including the domain conditions and weak compactness of B. -/
theorem homothety_image_profile (hL : ProfileFamily T A L) (hw : WeaklyCompact C)
    (hc : Convex ℝ C) (c : C) (hk : 0 < k) (hk1 : k ≤ 1) (d : S) :
    imageHull (homothetyImage T d c k) ⊆ C ∧
      HasImageProfile L d k (homothetyImage T d c k) := by
  let U := homothetyImage T d c k
  have hh (b : C) : AffineMap.homothety (c : X) k (b : X) ∈ C := by
    rw [AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module]
    exact hc c.property b.property (sub_nonneg.mpr hk1) hk.le (sub_add_cancel _ _)
  have hu : range U ⊆ C := by
    rintro _ ⟨b, rfl⟩
    exact T.mapsTo d (hh b)
  have hB : imageHull U ⊆ C := closure_minimal (convexHull_min hu hc) hw.isClosed
  have hlip (b x : C) : ‖U b - U x‖ ≤ k * ‖(b : X) - x‖ := by
    refine (T.nonexpansive d _ (hh b) _ (hh x)).trans ?_
    rw [← dist_eq_norm, dist_homothety, Real.norm_of_nonneg hk.le, dist_eq_norm]
  refine ⟨hB, hk, hk1, hlip, hw.of_closed_convex_subset isClosed_closure
    (convex_convexHull ℝ (range U)).closure hB, ?_⟩
  intro ν hν y hy
  obtain ⟨R, hR, ht⟩ := image_profile_le hL U hlip (hw.isBounded.subset hu) hν hy
  -- Express the profile at dν as a limit along ν.
  have hdν : liftAction (onDomain T) d ν ∈ L 1 :=
    hL.maps 1 d (by rwa [one_mul])
  have hd : Tendsto (fun b : C => ‖T.map d b - y‖) (ν : Filter C)
      (𝓝 (relativeChebyshevRadius C)) := by
    have h := hL.profile 1 _ hdν y (hB hy)
    rw [liftAction, Ultrafilter.coe_map, Tendsto, Filter.map_map] at h
    exact h
  have hlo : relativeChebyshevRadius C - (1 - k) * relativeChebyshevRadius C ≤ R := by
    refine le_of_tendsto_of_tendsto
      (hd.sub ((hL.profile d ν hν c c.property).const_mul (1 - k))) ht ?_
    refine Eventually.of_forall fun b => ?_
    have hdist : ‖T.map d b - U b‖ ≤ (1 - k) * ‖(b : X) - c‖ := by
      refine (T.nonexpansive d _ b.property _ (hh b)).trans ?_
      rw [← dist_eq_norm, dist_self_homothety, Real.norm_of_nonneg (sub_nonneg.mpr hk1),
        dist_comm, dist_eq_norm]
    exact sub_le_iff_le_add'.mpr ((norm_sub_le_norm_sub_add_norm_sub _ (U b) _).trans
      (add_le_add hdist le_rfl))
  have heq : R = k * relativeChebyshevRadius C := le_antisymm hR (by
    rwa [sub_mul, one_mul, sub_sub_cancel] at hlo)
  rw [← heq]
  exact ht

end

end Publication9.Revision20261222
