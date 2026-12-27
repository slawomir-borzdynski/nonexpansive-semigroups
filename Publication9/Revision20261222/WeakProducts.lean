module

public import Publication9.GoebelKarlovitz

/-! Weak topologies on finite products in Theorem 4.3. -/

@[expose] public section
noncomputable section
open Set
namespace Publication9.Revision20261222

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem weaklyCompact_linear_image {C : Set X} (hw : WeaklyCompact C) (P : X →L[ℝ] Y) :
    WeaklyCompact (P '' C) := by
  unfold WeaklyCompact at *
  rw [image_image]
  have h := hw.image (WeakSpace.map P).continuous
  rw [image_image] at h
  exact h

variable {ι : Type} [Fintype ι] {D : ι → Set Y} {K : Set (ι → Y)}

/-- The sum of the coordinate injections gives a continuous map from the
product of the weak topologies to the weak topology on the finite product. -/
theorem weaklyCompact_pi (hw : ∀ i, WeaklyCompact (D i)) :
    WeaklyCompact (univ.pi D) := by
  classical
  let e (i : ι) : Y →L[ℝ] (ι → Y) := ContinuousLinearMap.single ℝ (fun _ : ι => Y) i
  let F (z : ι → WeakSpace ℝ Y) := ∑ i, WeakSpace.map (e i) (z i)
  have hc : Continuous F :=
    continuous_finsetSum _ fun i _ => (WeakSpace.map (e i)).continuous.comp (continuous_apply i)
  have he (y : ι → Y) : F (fun i => toWeakSpace ℝ Y (y i)) = toWeakSpace ℝ (ι → Y) y := by
    change (∑ i, toWeakSpace ℝ (ι → Y) (Pi.single i (y i))) = _
    rw [← map_sum]
    congr 1
    ext i
    simp
  let W (i : ι) := toWeakSpace ℝ Y '' D i
  have hk : IsCompact {z : ι → WeakSpace ℝ Y | ∀ i, z i ∈ W i} :=
    isCompact_pi_infinite (s := W) hw
  have him : toWeakSpace ℝ (ι → Y) '' univ.pi D =
      F '' {z : ι → WeakSpace ℝ Y | ∀ i, z i ∈ W i} := by
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, fun i => ⟨y i, mem_univ_pi.mp hy i, rfl⟩, he y⟩
    · rintro ⟨z, hz, rfl⟩
      change ∀ i, ∃ y ∈ D i, toWeakSpace ℝ Y y = z i at hz
      choose y hy heq using hz
      exact ⟨y, mem_univ_pi.mpr hy, (he y).symm.trans (congrArg F (funext heq))⟩
  unfold WeaklyCompact
  rw [him]
  exact hk.image hc

theorem weaklyCompact_convex_pi (hw : ∀ i, WeaklyCompact (D i)) (hc : ∀ i, Convex ℝ (D i)) :
    WeaklyCompact (univ.pi D) ∧ Convex ℝ (univ.pi D) := by
  exact ⟨weaklyCompact_pi hw, convex_pi fun i _ => hc i⟩

def coordinateImage (K : Set (ι → Y)) (i : ι) : Set Y := (fun z => z i) '' K

theorem coordinateImage_properties (hw : WeaklyCompact K) (hc : Convex ℝ K)
    (hs : K ⊆ univ.pi D) (i : ι) :
    coordinateImage K i ⊆ D i ∧ WeaklyCompact (coordinateImage K i) ∧
      Convex ℝ (coordinateImage K i) := by
  let P : (ι → Y) →L[ℝ] Y := ContinuousLinearMap.proj i
  refine ⟨?_, weaklyCompact_linear_image hw P, hc.linear_image P.toLinearMap⟩
  rintro _ ⟨z, hz, rfl⟩
  exact mem_univ_pi.mp (hs hz) i

end Publication9.Revision20261222
