module

public import Publication9.Revision20261222.WeakProducts
public import Publication9.Revision20261222.StarDifferenceSpan

/-! Coordinate projections in Theorem 4.3. -/

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace Publication9.Revision20261222

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem maps_differenceSpan (P : X →L[ℝ] Y) {B : Set X} {D : Set Y} (h : MapsTo P B D) :
    MapsTo P (differenceSpan B : Set X) (differenceSpan D : Set Y) := by
  have hs : differenceSpan B ≤ (differenceSpan D).comap P.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, y, hy, rfl⟩
      change P (x - y) ∈ differenceSpan D
      rw [map_sub]
      exact sub_mem_differenceSpan (h hx) (h hy)
    · exact (Submodule.isClosed_topologicalClosure _).preimage P.continuous
  exact fun _ hx => hs hx

variable {ι κ : Type} [Fintype ι] [Fintype κ] {K : Set (ι → Y)}

/-- Read off the coordinates specified by j. -/
def coordinateProjection (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (j : κ → ι) :
    (ι → Y) →L[ℝ] (κ → Y) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (j i)

omit [Fintype ι] in
theorem hasStar_projected_differenceSpan (j : κ → ι)
    (h : ∀ i, HasStar (differenceSpan (coordinateImage K (j i)))) :
    HasStar (differenceSpan (coordinateProjection Y j '' K)) := by
  let V := differenceSpan (coordinateProjection Y j '' K)
  let E (i : κ) := differenceSpan (coordinateImage K (j i))
  let p (i : κ) : (κ → Y) →L[ℝ] Y := ContinuousLinearMap.proj i
  have hm (i : κ) : MapsTo (p i) (coordinateProjection Y j '' K) (coordinateImage K (j i)) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  let J : V →L[ℝ] (∀ i, E i) := ContinuousLinearMap.pi fun i =>
    ((p i).domRestrict V).codRestrict (E i) fun x => maps_differenceSpan (p i) (hm i) x.property
  apply hasStar_of_bounded_below (hasStar_pi (fun i => ↥(E i)) h) J (c := 1) zero_lt_one
  intro x
  rw [one_mul]
  change ‖(x : κ → Y)‖ ≤ ‖J x‖
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm (J x) i

/-- The index set depends only on K and is independent of the ultrafilter. -/
def starIndices (K : Set (ι → Y)) : Set ι :=
  {i | HasStar (differenceSpan (coordinateImage K i))}

def starProjection (K : Set (ι → Y)) : (ι → Y) →L[ℝ] (starIndices K → Y) :=
  coordinateProjection Y Subtype.val

theorem hasStar_starProjection (K : Set (ι → Y)) :
    HasStar (differenceSpan (starProjection K '' K)) := by
  exact hasStar_projected_differenceSpan (K := K) (fun i : starIndices K => i.val)
    (fun i => i.property)

end Publication9.Revision20261222
