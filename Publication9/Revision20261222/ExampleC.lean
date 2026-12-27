module

public import Publication9.Revision20261222.ExampleSpans
public import Publication9.Revision20261222.PairSums

/-! Przykład 4.10 w Main-2026-12-22.tex, wiersze 568–569: zbiór C = H × H
w sumach Y ⊕₂ Z i Y ⊕_∞ Z. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Pointwise
namespace Publication9.Revision20261222

/-- C = H × H jako podzbiór Y ⊕₂ Z. -/
def exampleC : Set (WithLp 2 (ExampleY × ExampleZ)) := pairSet exampleHY exampleHZ

/-- C = H × H jako podzbiór Y ⊕_∞ Z. -/
def exampleCMax : Set (ExampleY × ExampleZ) := exampleHY ×ˢ exampleHZ

theorem weaklyCompact_exampleC : WeaklyCompact exampleC :=
  weaklyCompact_pairSet weaklyCompact_exampleHY weaklyCompact_exampleHZ

theorem convex_exampleC : Convex ℝ exampleC :=
  convex_pairSet (convex_nullSimplex _) (convex_nullSimplex _)

theorem zero_mem_exampleC : 0 ∈ exampleC := ⟨zero_mem_nullSimplex _, zero_mem_nullSimplex _⟩

theorem weaklyCompact_exampleCMax : WeaklyCompact exampleCMax :=
  weaklyCompact_prod weaklyCompact_exampleHY weaklyCompact_exampleHZ

theorem convex_exampleCMax : Convex ℝ exampleCMax :=
  (convex_nullSimplex _).prod (convex_nullSimplex _)

/-- C ma NS_* w Y ⊕₂ Z (wiersz 568). -/
theorem hasNormalStructureStar_exampleC : HasNormalStructureStar exampleC :=
  normalStructureStar_pair weaklyCompact_exampleC convex_exampleC (.inl hasStar_exampleY)
    (.inr hasWeakNormalStructure_exampleZ)

theorem rf0InvLR_exampleC : HasRF0InvLR exampleC :=
  rf0InvLR_of_normalStructureStar ⟨0, zero_mem_exampleC⟩ weaklyCompact_exampleC convex_exampleC
    hasNormalStructureStar_exampleC

/-- Diametralność przenosi się przez izometryczne włożenie. -/
theorem IsDiametral.image {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {J : E → F} (hJ : Isometry J) {A : Set E} {x : E}
    (h : IsDiametral A x) : IsDiametral (J '' A) (J x) := by
  refine ⟨mem_image_of_mem J h.1, ?_⟩
  rw [hJ.diam_image, image_image]
  simpa only [hJ.dist_eq] using h.2

/-- Zbiór H × {0} jest diametralny, więc C nie ma normalnej struktury (wiersz 568). -/
theorem not_hasNormalStructure_exampleC : ¬ HasNormalStructure exampleC := by
  intro h
  have hJ : Isometry (pairInl ExampleY ExampleZ) :=
    AddMonoidHomClass.isometry_of_norm _ norm_pairInl
  have hsub : pairInl ExampleY ExampleZ '' exampleHY ⊆ exampleC := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨hy, zero_mem_nullSimplex _⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hn⟩ := h _ hsub
    (weaklyCompact_linear_image weaklyCompact_exampleHY _).isClosed
    ((convex_nullSimplex _).linear_image (pairInl ExampleY ExampleZ).toLinearMap)
    (by rw [hJ.diam_image, diam_exampleHY]; exact zero_lt_one)
  exact hn ((isDiametral_exampleHY hy).image hJ)

/-- V(C) = Y ⊕₂ Z (wiersz 568). -/
theorem differenceSpan_exampleC : differenceSpan exampleC = ⊤ := by
  have hcl := isClosed_differenceSpan exampleC
  have hY : (differenceSpan exampleC).comap (pairInl ExampleY ExampleZ).toLinearMap = ⊤ := by
    refine eq_top_of_exampleYUnit_mem (hcl.preimage (pairInl ExampleY ExampleZ).continuous)
      fun n => ?_
    have h := sub_mem_differenceSpan (B := exampleC) (x := pairInl _ _ (exampleYUnit n))
      ⟨mem_nullSimplex_self _ n, zero_mem_nullSimplex _⟩ zero_mem_exampleC
    rwa [sub_zero] at h
  have hZ : (differenceSpan exampleC).comap (pairInr ExampleY ExampleZ).toLinearMap = ⊤ := by
    refine eq_top_of_exampleZUnit_mem (hcl.preimage (pairInr ExampleY ExampleZ).continuous)
      fun n => ?_
    have h := sub_mem_differenceSpan (B := exampleC) (x := pairInr _ _ (exampleZUnit n))
      ⟨zero_mem_nullSimplex _, mem_nullSimplex_self _ n⟩ zero_mem_exampleC
    rwa [sub_zero] at h
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  rw [← pairInl_add_pairInr x]
  exact Submodule.add_mem _ (Submodule.eq_top_iff'.mp hY x.fst)
    (Submodule.eq_top_iff'.mp hZ x.snd)

/-- V(C) nie spełnia (*) (wiersz 568). -/
theorem not_hasStar_differenceSpan_exampleC : ¬ HasStar (differenceSpan exampleC) := by
  intro h
  let J : ExampleZ →L[ℝ] differenceSpan exampleC :=
    (pairInr ExampleY ExampleZ).codRestrict _ fun z => by
      rw [differenceSpan_exampleC]
      exact Submodule.mem_top
  refine not_hasStar_exampleZ (hasStar_of_bounded_below h J (c := 1) zero_lt_one fun z => ?_)
  rw [one_mul]
  exact (norm_pairInr z).ge

/-- Zbiór H × ⅓H z wiersza 569. -/
def exampleThird : Set (ExampleY × ExampleZ) := exampleHY ×ˢ ((1 / 3 : ℝ) • exampleHZ)

theorem exampleThird_subset : exampleThird ⊆ exampleCMax := by
  rintro ⟨y, _⟩ ⟨hy, z, hz, rfl⟩
  exact ⟨hy, (convex_nullSimplex _).smul_mem_of_zero_mem (zero_mem_nullSimplex _) hz
    ⟨by norm_num, by norm_num⟩⟩

theorem zero_mem_exampleThird : 0 ∈ exampleThird :=
  ⟨zero_mem_nullSimplex _, 0, zero_mem_nullSimplex _, smul_zero _⟩

theorem convex_exampleThird : Convex ℝ exampleThird :=
  (convex_nullSimplex _).prod ((convex_nullSimplex _).smul _)

theorem isClosed_exampleThird : IsClosed exampleThird :=
  (isClosed_nullSimplex _).prod ((isClosed_nullSimplex _).smul_of_ne_zero (by norm_num))

theorem exampleThird_dist_le {x x' : ExampleY × ExampleZ} (hx : x ∈ exampleThird)
    (hx' : x' ∈ exampleThird) : dist x x' ≤ 1 := by
  obtain ⟨hy, z, hz, hzx⟩ := hx
  obtain ⟨hy', z', hz', hzx'⟩ := hx'
  refine max_le (exampleHY_dist_le hy hy') ?_
  rw [← hzx, ← hzx']
  change dist ((1 / 3 : ℝ) • z) ((1 / 3 : ℝ) • z') ≤ 1
  rw [dist_smul₀, Real.norm_of_nonneg (by norm_num)]
  have h2 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr (by norm_num)
  linarith [exampleHZ_dist_le hz hz']

theorem isLUB_dist_exampleThird {x : ExampleY × ExampleZ} (hx : x ∈ exampleThird) :
    IsLUB (dist x '' exampleThird) 1 := by
  refine ⟨?_, fun b hb => (isLUB_dist_exampleHY hx.1).2 ?_⟩
  · rintro _ ⟨x', hx', rfl⟩
    exact exampleThird_dist_le hx hx'
  · rintro _ ⟨y, hy, rfl⟩
    have hm : (y, x.2) ∈ exampleThird := ⟨hy, hx.2⟩
    have h := hb (mem_image_of_mem (dist x) hm)
    rw [Prod.dist_eq] at h
    exact (le_max_left _ _).trans h

theorem diam_exampleThird : Metric.diam exampleThird = 1 := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one
    fun x hx y hy => exampleThird_dist_le hx hy) ?_
  refine (isLUB_dist_exampleThird zero_mem_exampleThird).2 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact Metric.dist_le_diam_of_mem (weaklyCompact_exampleCMax.isBounded.subset exampleThird_subset)
    zero_mem_exampleThird hx

/-- Każdy punkt H × ⅓H jest diametralny w Y ⊕_∞ Z (wiersz 569). -/
theorem isDiametral_exampleThird {x : ExampleY × ExampleZ} (hx : x ∈ exampleThird) :
    IsDiametral exampleThird x :=
  ⟨hx, diam_exampleThird ▸ isLUB_dist_exampleThird hx⟩

theorem not_hasStar_differenceSpan_exampleThird : ¬ HasStar (differenceSpan exampleThird) := by
  have hZ : (differenceSpan exampleThird).comap
      (ContinuousLinearMap.inr ℝ ExampleY ExampleZ).toLinearMap = ⊤ := by
    refine eq_top_of_exampleZUnit_mem ((isClosed_differenceSpan exampleThird).preimage
      (ContinuousLinearMap.inr ℝ ExampleY ExampleZ).continuous) fun n => ?_
    have h := sub_mem_differenceSpan (B := exampleThird)
      (x := (0, (1 / 3 : ℝ) • exampleZUnit n))
      ⟨zero_mem_nullSimplex _, _, mem_nullSimplex_self _ n, rfl⟩ zero_mem_exampleThird
    have h3 := (differenceSpan exampleThird).smul_mem 3 h
    rw [sub_zero, Prod.smul_mk, smul_zero, smul_smul] at h3
    norm_num at h3
    exact h3
  intro h
  let J : ExampleZ →L[ℝ] differenceSpan exampleThird :=
    (ContinuousLinearMap.inr ℝ ExampleY ExampleZ).codRestrict _ (Submodule.eq_top_iff'.mp hZ)
  refine not_hasStar_exampleZ (hasStar_of_bounded_below h J (c := 1) zero_lt_one fun z => ?_)
  rw [one_mul]
  exact le_max_right ‖(0 : ExampleY)‖ ‖z‖

/-- C traci NS_* w Y ⊕_∞ Z (wiersz 569). -/
theorem not_hasNormalStructureStar_exampleCMax : ¬ HasNormalStructureStar exampleCMax :=
  fun h => not_hasStar_differenceSpan_exampleThird
    (h _ exampleThird_subset ⟨0, zero_mem_exampleThird⟩ isClosed_exampleThird convex_exampleThird
      fun _ => isDiametral_exampleThird)

/-- C zachowuje RF₀ z niezmienniczością dla LR w Y ⊕_∞ Z (wiersz 569). -/
theorem rf0InvLR_exampleCMax : HasRF0InvLR exampleCMax :=
  rf0InvLR_prod ⟨0, exampleThird_subset zero_mem_exampleThird⟩ weaklyCompact_exampleCMax
    convex_exampleCMax (.inl hasStar_exampleY) (.inr hasWeakNormalStructure_exampleZ)

end Publication9.Revision20261222
