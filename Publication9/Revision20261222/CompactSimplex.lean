module

public import Publication9.Revision20261222.NullSimplex
public import Publication9.Revision20261222.NormalRetraction
public import Publication9.Revision20261222.ExampleShift
public import Publication9.Revision20261222.ExampleSpans
public import Mathlib.Analysis.Convex.TotallyBounded

/-! Zbiór K z przykładu 4.10 (Main-2026-12-27.tex, wiersze 583–584): domknięta otoczka
wypukła zera i ciągu zbieżnego do zera w normie, o gęstym rozpięciu liniowym. Zbiór jest
zwarty w normie, więc ma normalną strukturę. -/

@[expose] public section
noncomputable section
open Set Filter Topology TopologicalSpace
namespace Publication9.Revision20261222

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Zbiory zwarte w normie mają normalną strukturę (wiersz 584). Profil płaski
wzdłuż ultrafiltru zbieżnego do a ∈ D ma w punkcie a wartość zero. -/
theorem hasNormalStructure_of_isCompact {K : Set E} (hK : IsCompact K) :
    HasNormalStructure K := by
  intro D hD hcl hc hd
  by_contra h
  push Not at h
  have hDc : IsCompact D := hK.of_isClosed_subset hcl hD
  have hne : D.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, Metric.diam_empty] at hd
    exact lt_irrefl _ hd
  obtain ⟨ω, -, hω⟩ := exists_flat_profile_of_diametral hne hDc.isBounded hc h
  have : CompactSpace D := isCompact_iff_compactSpace.mp hDc
  obtain ⟨a, -, ha⟩ := isCompact_univ.ultrafilter_le_nhds ω (by simp)
  have h1 : Tendsto (fun b : D => dist (a : E) (b : E)) (ω : Filter D) (𝓝 (dist (a : E) a)) :=
    ((continuous_const.dist continuous_subtype_val).tendsto a).mono_left ha
  have h2 := tendsto_nhds_unique h1 (hω a a.2)
  rw [dist_self] at h2
  exact hd.ne h2

theorem HasNormalStructureStar.mono {A B : Set E} (h : HasNormalStructureStar B) (hAB : A ⊆ B) :
    HasNormalStructureStar A :=
  fun D hD hn hcl hc hd => h D (hD.trans hAB) hn hcl hc hd

theorem hasNormalStructureStar_of_isCompact {K : Set E} (hK : IsCompact K) :
    HasNormalStructureStar K :=
  (hasNormalStructure_of_isCompact hK).star hK.isBounded

theorem isCompact_nullSimplex [CompleteSpace E] {u : ℕ → E} (hu : Tendsto u atTop (𝓝 0)) :
    IsCompact (nullSimplex u) := by
  unfold nullSimplex
  rw [closedConvexHull_eq_closure_convexHull]
  exact ((hu.isCompact_insert_range.totallyBounded.convexHull).closure).isCompact_of_isClosed
    isClosed_closure

/-- Oszacowanie normy na otoczce. -/
theorem norm_le_of_mem_nullSimplex {u : ℕ → E} {r : ℝ} (hr : 0 ≤ r) (hu : ∀ n, ‖u n‖ ≤ r)
    {x : E} (hx : x ∈ nullSimplex u) : ‖x‖ ≤ r := by
  have h : nullSimplex u ⊆ Metric.closedBall 0 r := by
    refine closedConvexHull_min ?_ (convex_closedBall _ _) Metric.isClosed_closedBall
    rintro _ (rfl | ⟨n, rfl⟩)
    · simpa using hr
    · simpa using hu n
  simpa using h hx

theorem dist_le_one_of_mem_nullSimplex {u : ℕ → E} (hu : ∀ n, ‖u n‖ ≤ 1 / 2)
    {x y : E} (hx : x ∈ nullSimplex u) (hy : y ∈ nullSimplex u) : dist x y ≤ 1 := by
  rw [dist_eq_norm]
  have h1 := norm_le_of_mem_nullSimplex (by norm_num) hu hx
  have h2 := norm_le_of_mem_nullSimplex (by norm_num) hu hy
  linarith [norm_sub_le x y]

theorem diam_nullSimplex_le {u : ℕ → E} (hu : ∀ n, ‖u n‖ ≤ 1 / 2) :
    Metric.diam (nullSimplex u) ≤ 1 :=
  Metric.diam_le_of_forall_dist_le zero_le_one fun _ hx _ hy =>
    dist_le_one_of_mem_nullSimplex hu hx hy

/-- Domknięta podprzestrzeń różnic otoczki zawiera wyrazy ciągu. -/
theorem differenceSpan_nullSimplex_eq_top {u : ℕ → E}
    (hd : (Submodule.span ℝ (range u)).topologicalClosure = ⊤) :
    differenceSpan (nullSimplex u) = ⊤ := by
  refine top_le_iff.mp (hd.ge.trans ?_)
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (isClosed_differenceSpan _)
  rintro _ ⟨n, rfl⟩
  have h := sub_mem_differenceSpan (mem_nullSimplex_self u n) (zero_mem_nullSimplex u)
  rwa [sub_zero] at h

/-- W każdej ośrodkowej przestrzeni jest ciąg zbieżny do zera w normie, zawarty w kuli
o promieniu 1/2, o gęstym rozpięciu liniowym (wiersz 583). -/
theorem exists_null_sequence_dense_span (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeparableSpace E] : ∃ u : ℕ → E, Tendsto u atTop (𝓝 0) ∧ (∀ n, ‖u n‖ ≤ 1 / 2) ∧
      (Submodule.span ℝ (range u)).topologicalClosure = ⊤ := by
  let d := denseSeq E
  let c (n : ℕ) : ℝ := (2 ^ (n + 1) * (1 + ‖d n‖))⁻¹
  have hc (n : ℕ) : 0 < c n := by positivity
  have hn (n : ℕ) : ‖c n • d n‖ ≤ (1 / 2) ^ (n + 1) := by
    rw [norm_smul, Real.norm_of_nonneg (hc n).le]
    change (2 ^ (n + 1) * (1 + ‖d n‖))⁻¹ * ‖d n‖ ≤ _
    rw [mul_inv, mul_assoc, one_div, inv_pow]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  refine ⟨fun n => c n • d n, ?_, fun n => (hn n).trans ?_, ?_⟩
  · refine squeeze_zero_norm hn ?_
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  · rw [pow_succ]
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  · let V := (Submodule.span ℝ (range fun n => c n • d n)).topologicalClosure
    refine Submodule.eq_top_iff'.mpr fun x => ?_
    have hcl : IsClosed (V : Set E) := Submodule.isClosed_topologicalClosure _
    have hsub : range d ⊆ (V : Set E) := by
      rintro _ ⟨n, rfl⟩
      have h1 : c n • d n ∈ V :=
        subset_closure (Submodule.subset_span (mem_range_self n))
      have h2 := V.smul_mem (c n)⁻¹ h1
      rwa [inv_smul_smul₀ (hc n).ne'] at h2
    exact hcl.closure_subset_iff.mpr hsub (denseRange_denseSeq E x)

end Publication9.Revision20261222
