module

public import Publication9.Revision20261222.ImageProfiles
public import Publication9.GoebelKarlovitz
public import Publication9.ActionReduction

/-! Distance profiles in the factorization of Theorem 4.3. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X Y S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : Set Y} {P : Y → X}

/-- Affinity on the domain of the map L in Theorem 4.3. -/
def IsAffineOn (D : Set Y) (P : Y → X) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    P (a • x + b • y) = a • P x + b • P y

theorem IsAffineOn.maps_imageHull {I : Type} {U : I → Y}
    (hp : IsAffineOn D P) (hcont : ContinuousOn P D) (hc : Convex ℝ D)
    (hd : IsClosed D) (hu : range U ⊆ D) :
    MapsTo P (imageHull U) (imageHull (P ∘ U)) := by
  let K := convexHull ℝ (range (P ∘ U))
  have hs : range U ⊆ D ∩ P ⁻¹' K := by
    rintro _ ⟨i, rfl⟩
    exact ⟨hu (mem_range_self i), subset_convexHull ℝ _ (mem_range_self i)⟩
  have hv : Convex ℝ (D ∩ P ⁻¹' K) := by
    intro x hx y hy a b ha hb hab
    refine ⟨hc hx.1 hy.1 ha hb hab, ?_⟩
    change P (a • x + b • y) ∈ K
    rw [hp x hx.1 y hy.1 a b ha hb hab]
    exact convex_convexHull ℝ _ hx.2 hy.2 ha hb hab
  have hm : MapsTo P (convexHull ℝ (range U)) K :=
    fun _ hx => (convexHull_min hs hv hx).2
  exact hm.closure_of_continuousOn
    (hcont.mono (closure_minimal (convexHull_min hu hc) hd))

variable [Monoid S] {C : Set X} {T : NonexpansiveAction S C}
    {A : S → Set X} {L : S → Set (Ultrafilter C)} {d : S} {k : ℝ}

/-- Section 3 gives the upper bound and the profile of the composite gives the lower bound. -/
theorem HasImageProfile.of_affine_factor (hL : ProfileFamily T A L)
    (hw : WeaklyCompact D) (hc : Convex ℝ D) (hp : IsAffineOn D P)
    (hl : LipschitzOnWith 1 P D) {U : C → Y} (hu : range U ⊆ D)
    (hlip : ∀ b x : C, ‖U b - U x‖ ≤ k * ‖(b : X) - x‖)
    (hv : HasImageProfile L d k (P ∘ U)) :
    imageHull U ⊆ D ∧ HasImageProfile L d k U := by
  have hs : imageHull U ⊆ D := closure_minimal (convexHull_min hu hc) hw.isClosed
  refine ⟨hs, hv.pos, hv.le_one, hlip, hw.of_closed_convex_subset isClosed_closure
    (convex_convexHull ℝ _).closure hs, ?_⟩
  intro ν hν y hy
  obtain ⟨R, hR, ht⟩ := image_profile_le hL U hlip (hw.isBounded.subset hu) hν hy
  have hpy := hp.maps_imageHull hl.continuousOn hc hw.isClosed hu hy
  have hlo : k * relativeChebyshevRadius C ≤ R := by
    apply le_of_tendsto_of_tendsto (hv.profile ν hν _ hpy) ht
    refine Eventually.of_forall fun b => ?_
    simpa [dist_eq_norm] using hl.dist_le_mul _ (hu (mem_range_self b)) y (hs hy)
  exact (le_antisymm hR hlo) ▸ ht

/-- U = Wh on the minimal set. E may be the closure of a piece of the cover. -/
theorem factor_homothety_profile (hL : ProfileFamily T A L)
    (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hd : WeaklyCompact D) (hcv : Convex ℝ D)
    {E : Set X} {W : X → Y} (hW : LipschitzOnWith 1 W E) (hm : MapsTo W E D)
    (hp : IsAffineOn D P) (hl : LipschitzOnWith 1 P D) (he : EqOn (T.map d) (P ∘ W) E)
    (c : C) (hk : 0 < k) (hk1 : k ≤ 1) (hh : MapsTo (AffineMap.homothety (c : X) k) C E) :
    ∃ U : C → Y, (∀ b, U b = W (AffineMap.homothety (c : X) k (b : X))) ∧
      imageHull U ⊆ D ∧ HasImageProfile L d k U := by
  let U (b : C) := W (AffineMap.homothety (c : X) k (b : X))
  have hu : range U ⊆ D := range_subset_iff.mpr fun b => hm (hh b.property)
  have hlip (b x : C) : ‖U b - U x‖ ≤ k * ‖(b : X) - x‖ := by
    have h := hW.dist_le_mul _ (hh b.property) _ (hh x.property)
    rw [dist_homothety, Real.norm_of_nonneg hk.le] at h
    simpa [U, dist_eq_norm] using h
  have hv : HasImageProfile L d k (P ∘ U) := by
    have heq : P ∘ U = homothetyImage T d c k := funext fun b => (he (hh b.property)).symm
    rw [heq]
    exact (homothety_image_profile hL hw hc c hk hk1 d).2
  exact ⟨U, fun _ => rfl, HasImageProfile.of_affine_factor hL hd hcv hp hl hu hlip hv⟩

end Publication9.Revision20261222
