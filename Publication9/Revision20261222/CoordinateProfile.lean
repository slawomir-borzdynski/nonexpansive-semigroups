module

public import Publication9.Revision20261222.WeakProducts
public import Publication9.Revision20261222.FlatProfileChain

/-! Twierdzenie 4.3, wiersze 433–434 w Main-2026-12-22.tex. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {ι I Y : Type} [Fintype ι] [NormedAddCommGroup Y]

theorem exists_eventually_norm_coordinate [Nonempty ι] (ν : Ultrafilter I) (v : I → ι → Y) :
    ∃ i, ∀ᶠ b in (ν : Filter I), ‖v b i‖ = ‖v b‖ := by
  let E (i : ι) := {b | ‖v b i‖ = ‖v b‖}
  have hm : (⋃ i ∈ (univ : Set ι), E i) ∈ ν := by
    apply Filter.Eventually.of_forall
    intro b
    obtain ⟨i, hi⟩ := (IsGreatest.pi_norm (v b)).1
    exact mem_iUnion₂.mpr ⟨i, mem_univ _, hi⟩
  obtain ⟨i, _, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff finite_univ).mp hm
  exact ⟨i, hi⟩

variable [NormedSpace ℝ Y] {U : I → ι → Y} {K : Set (ι → Y)} {ν : Ultrafilter I} {r : ℝ}

/-- Przy ustalonym ν jedna współrzędna działa równocześnie dla wszystkich y. -/
theorem exists_constant_coordinate [Nonempty ι] (hw : WeaklyCompact K) (hc : Convex ℝ K)
    (hu : range U ⊆ K)
    (hp : ∀ y ∈ K, Tendsto (fun b => ‖U b - y‖) (ν : Filter I) (𝓝 r)) :
    ∃ i, ∀ y ∈ K, Tendsto (fun b => ‖U b i - y i‖) (ν : Filter I) (𝓝 r) := by
  classical
  let : Nonempty I := nonempty_of_neBot (ν : Filter I)
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  let P (i : ι) : (ι → Y) →L[ℝ] Y := ContinuousLinearMap.proj i
  let F (i : ι) := Classical.choice (exists_ultrafilterDistanceFamily
    (weaklyCompact_linear_image hw (P i)).isBounded (fun b => U b i)
    (fun b => ⟨U b, hu (mem_range_self b), rfl⟩))
  let f (i : ι) (y : ι → Y) := (F i).profile ν (y i)
  have ht (i : ι) (y : ι → Y) :
      Tendsto (fun b => ‖U b i - y i‖) (ν : Filter I) (𝓝 (f i y)) := by
    simpa only [dist_eq_norm, norm_sub_rev] using (F i).tendsto ν (y i)
  have hconv (i : ι) : ConvexOn ℝ K (f i) := by
    refine ⟨hc, ?_⟩
    intro x _ y _ a b ha hb hab
    exact ((F i).convex ν).2 (mem_univ (x i)) (mem_univ (y i)) ha hb hab
  have he (y : ι → Y) (hy : y ∈ K) : ∃ i ∈ (univ : Set ι), f i y = r := by
    obtain ⟨i, hi⟩ := exists_eventually_norm_coordinate ν (fun b => U b - y)
    exact ⟨i, mem_univ _, tendsto_nhds_unique ((ht i y).congr' hi) (hp y hy)⟩
  have hub (i : ι) (y : ι → Y) (hy : y ∈ K) : f i y ≤ r :=
    le_of_tendsto_of_tendsto (ht i y) (hp y hy)
      (Eventually.of_forall fun b => norm_le_pi_norm (U b - y) i)
  obtain ⟨i, _, hi⟩ := exists_constant_of_compact_max ((range_nonempty U).mono hu)
    finite_univ.isCompact f r (fun _ _ => continuous_of_discreteTopology.continuousOn)
    (fun i _ => hconv i) (fun i _ => hub i) he
  exact ⟨i, fun y hy => (hi y hy) ▸ ht i y⟩

omit [NormedSpace ℝ Y] [Fintype ι] in
theorem coordinate_flat_profile (hu : range U ⊆ K) {i : ι}
    (hi : ∀ y ∈ K, Tendsto (fun b => ‖U b i - y i‖) (ν : Filter I) (𝓝 r)) :
    ∃ ω : Ultrafilter (coordinateImage K i), FlatDistanceProfile (coordinateImage K i) ω r := by
  let v (b : I) : coordinateImage K i := ⟨U b i, U b, hu (mem_range_self b), rfl⟩
  obtain ⟨b⟩ := nonempty_of_neBot (ν : Filter I)
  refine ⟨ν.map v, ge_of_tendsto (hi (U b) (hu (mem_range_self b)))
    (Eventually.of_forall fun _ => norm_nonneg _), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [Ultrafilter.coe_map, tendsto_map'_iff]
  change Tendsto (fun b => dist (y i) (U b i)) (ν : Filter I) (𝓝 r)
  exact (hi y hy).congr' (Eventually.of_forall fun b =>
    (dist_eq_norm (U b i) (y i)).symm.trans (dist_comm _ _))

/-- Każdy ultrafiltr ma przynajmniej jedną współrzędną zachowaną przez P. -/
theorem exists_star_coordinate [Nonempty ι] [CompleteSpace Y] {D : ι → Set Y}
    (hd : ∀ i, WeaklyCompact (D i)) (hs : ∀ i, HasNormalStructureStar (D i))
    (hw : WeaklyCompact K) (hc : Convex ℝ K) (hk : K ⊆ univ.pi D) (hu : range U ⊆ K)
    (hp : ∀ y ∈ K, Tendsto (fun b => ‖U b - y‖) (ν : Filter I) (𝓝 r)) :
    ∃ i, HasStar (differenceSpan (coordinateImage K i)) ∧
      ∀ y ∈ K, Tendsto (fun b => ‖U b i - y i‖) (ν : Filter I) (𝓝 r) := by
  obtain ⟨i, hi⟩ := exists_constant_coordinate hw hc hu hp
  obtain ⟨ω, hω⟩ := coordinate_flat_profile hu hi
  obtain ⟨hsub, hwi, hci⟩ := coordinateImage_properties hw hc hk i
  let : Nonempty I := nonempty_of_neBot (ν : Filter I)
  have hn : (coordinateImage K i).Nonempty := ((range_nonempty U).mono hu).image _
  exact ⟨i, (hs i).flatProfileCriterion (hd i).isBounded _ hsub hn hwi.isClosed hci ω r hω, hi⟩

end Publication9.Revision20261222
