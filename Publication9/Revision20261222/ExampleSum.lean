module

public import Publication9.Revision20261222.CompactSimplex
public import Publication9.Revision20261222.ExampleC
public import Publication9.Revision20261222.ExampleSimplex
public import Publication9.Revision20261222.PowerAction

/-! Przykład 4.10 w Main-2026-12-27.tex, wiersze 576–587, z parametrem E zamiast L₁[0,1].
Zbiór C = H × K w sumach c₀ ⊕₂ E i c₀ ⊕_∞ E, gdzie K jest domkniętą otoczką wypukłą zera
i ciągu u zbieżnego do zera w normie, o gęstym rozpięciu w E. Założenie o E to brak (*). -/

@[expose] public section
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty
namespace Publication9.Revision20261222

/-- Ostatnie zdanie propozycji 4.9 dla dwóch składników, z warunkiem NS_* tylko dla
rzutów zbioru. -/
theorem rf0InvLR_prod_of_projections {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    {K : Set (E × F)} (hn : K.Nonempty) (hw : WeaklyCompact K) (hc : Convex ℝ K)
    (hE : HasNormalStructureStar (Prod.fst '' K)) (hF : HasNormalStructureStar (Prod.snd '' K)) :
    HasRF0InvLR K := by
  intro S _ hne hLR T
  obtain ⟨d⟩ := hne
  let P : ∀ b, (E × F) →L[ℝ] PairFamily E F b
    | false => ContinuousLinearMap.fst ℝ E F
    | true => ContinuousLinearMap.snd ℝ E F
  have hs : ∀ b, HasNormalStructureStar (P b '' K)
    | false => hE
    | true => hF
  have hwP (b) := weaklyCompact_linear_image hw (P b)
  have hcP (b) := hc.linear_image (P b).toLinearMap
  refine (product_factor_retraction (ι := Unit) (κ := fun _ => Bool)
    (Y := fun _ => PairFamily E F) (B := fun _ b => P b '' K) T hLR hn hw hc
    (fun _ => hwP) (fun _ => hcP) (fun _ => hs)
    (fun _ => K) (iUnion_const K).symm fun _ => ?_).2
  refine ⟨d, fun x b => P b (T.map d x), fun y => (y false, y true), ?_, ?_, ?_,
    fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have h := T.nonexpansive d _ hx _ hy
    rw [NNReal.coe_one, one_mul, dist_eq_norm x y]
    refine ((dist_pi_le_iff (norm_nonneg _)).mpr fun b => ?_).trans le_rfl
    rw [dist_eq_norm, ← map_sub]
    refine le_trans ?_ h
    cases b
    · exact norm_fst_le (T.map d x - T.map d y)
    · exact norm_snd_le (T.map d x - T.map d y)
  · exact fun x hx b _ => mem_image_of_mem (P b) (T.mapsTo d hx)
  · refine (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith
    rw [NNReal.coe_one, one_mul, Prod.dist_eq]
    exact max_le (dist_le_pi_dist x y false) (dist_le_pi_dist x y true)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℕ → E}

/-- C = H × K jako podzbiór c₀ ⊕₂ E. -/
def exampleSum (u : ℕ → E) : Set (WithLp 2 (C₀(ℕ, ℝ) × E)) :=
  pairSet exampleHZero (nullSimplex u)

/-- C = H × K jako podzbiór c₀ ⊕_∞ E. -/
def exampleSumMax (u : ℕ → E) : Set (C₀(ℕ, ℝ) × E) := exampleHZero ×ˢ nullSimplex u

theorem zero_mem_exampleSum (u : ℕ → E) : 0 ∈ exampleSum u :=
  ⟨zero_mem_nullSimplex _, zero_mem_nullSimplex _⟩

theorem zero_mem_exampleSumMax (u : ℕ → E) : 0 ∈ exampleSumMax u :=
  ⟨zero_mem_nullSimplex _, zero_mem_nullSimplex _⟩

theorem convex_exampleSum (u : ℕ → E) : Convex ℝ (exampleSum u) :=
  convex_pairSet (convex_nullSimplex _) (convex_nullSimplex _)

theorem convex_exampleSumMax (u : ℕ → E) : Convex ℝ (exampleSumMax u) :=
  (convex_nullSimplex _).prod (convex_nullSimplex _)

theorem weakTendsto_of_tendsto {u : ℕ → E} {x : E} (hu : Tendsto u atTop (𝓝 x)) :
    WeakTendsto u atTop x :=
  weakTendsto_of_dual fun f => (f.continuous.tendsto x).comp hu

/-- Zbiór H × {0} jest diametralny, więc C nie ma normalnej struktury (wiersz 586). -/
theorem not_hasNormalStructure_exampleSum (u : ℕ → E) :
    ¬ HasNormalStructure (exampleSum u) := by
  intro h
  have hJ : Isometry (pairInl C₀(ℕ, ℝ) E) := AddMonoidHomClass.isometry_of_norm _ norm_pairInl
  have hsub : pairInl C₀(ℕ, ℝ) E '' exampleHZero ⊆ exampleSum u := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨hy, zero_mem_nullSimplex _⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hn⟩ := h _ hsub
    (weaklyCompact_linear_image weaklyCompact_exampleHZero _).isClosed
    ((convex_nullSimplex _).linear_image (pairInl C₀(ℕ, ℝ) E).toLinearMap)
    (by rw [hJ.diam_image, diam_exampleHZero]; exact zero_lt_one)
  exact hn ((isDiametral_exampleHZero hy).image hJ)

/-- V(C) = c₀ ⊕₂ E (wiersz 586). -/
theorem differenceSpan_exampleSum (hd : (Submodule.span ℝ (range u)).topologicalClosure = ⊤) :
    differenceSpan (exampleSum u) = ⊤ := by
  have hcl := isClosed_differenceSpan (exampleSum u)
  have hY : (differenceSpan (exampleSum u)).comap (pairInl C₀(ℕ, ℝ) E).toLinearMap = ⊤ := by
    refine eq_top_of_cZeroUnit_mem (hcl.preimage (pairInl C₀(ℕ, ℝ) E).continuous) fun n => ?_
    have h := sub_mem_differenceSpan (B := exampleSum u) (x := pairInl _ _ (cZeroUnit n))
      ⟨mem_nullSimplex_self _ n, zero_mem_nullSimplex _⟩ (zero_mem_exampleSum u)
    rwa [sub_zero] at h
  have hZ : (differenceSpan (exampleSum u)).comap (pairInr C₀(ℕ, ℝ) E).toLinearMap = ⊤ := by
    refine top_le_iff.mp (hd.ge.trans ?_)
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (hcl.preimage (pairInr C₀(ℕ, ℝ) E).continuous)
    rintro _ ⟨n, rfl⟩
    have h := sub_mem_differenceSpan (B := exampleSum u) (x := pairInr _ _ (u n))
      ⟨zero_mem_nullSimplex _, mem_nullSimplex_self _ n⟩ (zero_mem_exampleSum u)
    rwa [sub_zero] at h
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  rw [← pairInl_add_pairInr x]
  exact Submodule.add_mem _ (Submodule.eq_top_iff'.mp hY x.fst)
    (Submodule.eq_top_iff'.mp hZ x.snd)

/-- Składnik E bez (*) wyklucza (*) dla c₀ ⊕₂ E. -/
theorem not_hasStar_cZero_pair (hE : ¬ HasStar E) : ¬ HasStar (WithLp 2 (C₀(ℕ, ℝ) × E)) := by
  intro h
  refine hE (hasStar_of_bounded_below h (pairInr C₀(ℕ, ℝ) E) (c := 1) one_pos fun z => ?_)
  rw [one_mul]
  exact (norm_pairInr z).ge

/-- V(C) nie spełnia (*) (wiersz 586). -/
theorem not_hasStar_differenceSpan_exampleSum (hE : ¬ HasStar E)
    (hd : (Submodule.span ℝ (range u)).topologicalClosure = ⊤) :
    ¬ HasStar (differenceSpan (exampleSum u)) := by
  intro h
  let J : E →L[ℝ] differenceSpan (exampleSum u) :=
    (pairInr C₀(ℕ, ℝ) E).codRestrict _ fun z => by
      rw [differenceSpan_exampleSum hd]
      exact Submodule.mem_top
  refine hE (hasStar_of_bounded_below h J (c := 1) one_pos fun z => ?_)
  rw [one_mul]
  exact (norm_pairInr z).ge

/-! ### Norma maksimum -/

theorem exampleSumMax_dist_le (hu : ∀ n, ‖u n‖ ≤ 1 / 2) {x y : C₀(ℕ, ℝ) × E}
    (hx : x ∈ exampleSumMax u) (hy : y ∈ exampleSumMax u) : dist x y ≤ 1 :=
  max_le (exampleHZero_dist_le hx.1 hy.1) (dist_le_one_of_mem_nullSimplex hu hx.2 hy.2)

theorem isLUB_dist_exampleSumMax (hu : ∀ n, ‖u n‖ ≤ 1 / 2) {x : C₀(ℕ, ℝ) × E}
    (hx : x ∈ exampleSumMax u) : IsLUB (dist x '' exampleSumMax u) 1 := by
  refine ⟨?_, fun b hb => (isLUB_dist_exampleHZero hx.1).2 ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact exampleSumMax_dist_le hu hx hy
  · rintro _ ⟨y, hy, rfl⟩
    have h := hb (mem_image_of_mem (dist x) (show (y, x.2) ∈ exampleSumMax u from ⟨hy, hx.2⟩))
    rw [Prod.dist_eq] at h
    exact (le_max_left _ _).trans h

theorem diam_exampleSumMax (hu : ∀ n, ‖u n‖ ≤ 1 / 2) : Metric.diam (exampleSumMax u) = 1 := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one
    fun x hx y hy => exampleSumMax_dist_le hu hx hy) ?_
  refine (isLUB_dist_exampleSumMax hu (zero_mem_exampleSumMax u)).2 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact Metric.dist_le_diam_of_mem (Metric.isBounded_iff.mpr ⟨1, fun x hx y hy =>
    exampleSumMax_dist_le hu hx hy⟩) (zero_mem_exampleSumMax u) hx

/-- Każdy punkt C jest diametralny w c₀ ⊕_∞ E (wiersz 587). -/
theorem isDiametral_exampleSumMax (hu : ∀ n, ‖u n‖ ≤ 1 / 2) {x : C₀(ℕ, ℝ) × E}
    (hx : x ∈ exampleSumMax u) : IsDiametral (exampleSumMax u) x :=
  ⟨hx, diam_exampleSumMax hu ▸ isLUB_dist_exampleSumMax hu hx⟩

variable [CompleteSpace E]

theorem weaklyCompact_exampleSum (h0 : Tendsto u atTop (𝓝 0)) : WeaklyCompact (exampleSum u) :=
  weaklyCompact_pairSet weaklyCompact_exampleHZero
    (weaklyCompact_nullSimplex (weakTendsto_of_tendsto h0))

theorem weaklyCompact_exampleSumMax (h0 : Tendsto u atTop (𝓝 0)) :
    WeaklyCompact (exampleSumMax u) :=
  weaklyCompact_prod weaklyCompact_exampleHZero
    (weaklyCompact_nullSimplex (weakTendsto_of_tendsto h0))

/-- C ma NS_* w c₀ ⊕₂ E (wiersz 586). -/
theorem hasNormalStructureStar_exampleSum (h0 : Tendsto u atTop (𝓝 0)) :
    HasNormalStructureStar (exampleSum u) := by
  refine pair_absoluteSum.normalStructureStar (weaklyCompact_exampleSum h0)
    (convex_exampleSum u) fun b => ?_
  cases b
  · exact hasStar_cZero.normalStructureStar _
  · refine (hasNormalStructureStar_of_isCompact (isCompact_nullSimplex h0)).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2

/-- C traci NS_* w c₀ ⊕_∞ E (wiersz 587). -/
theorem not_hasNormalStructureStar_exampleSumMax (hE : ¬ HasStar E) (h0 : Tendsto u atTop (𝓝 0))
    (hu : ∀ n, ‖u n‖ ≤ 1 / 2) (hd : (Submodule.span ℝ (range u)).topologicalClosure = ⊤) :
    ¬ HasNormalStructureStar (exampleSumMax u) := by
  intro h
  have hs := h _ Subset.rfl ⟨0, zero_mem_exampleSumMax u⟩ (weaklyCompact_exampleSumMax h0).isClosed
    (convex_exampleSumMax u) fun _ => isDiametral_exampleSumMax hu
  have hZ : (differenceSpan (exampleSumMax u)).comap
      (ContinuousLinearMap.inr ℝ C₀(ℕ, ℝ) E).toLinearMap = ⊤ := by
    refine top_le_iff.mp (hd.ge.trans ?_)
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((isClosed_differenceSpan _).preimage (ContinuousLinearMap.inr ℝ C₀(ℕ, ℝ) E).continuous)
    rintro _ ⟨n, rfl⟩
    have h := sub_mem_differenceSpan (B := exampleSumMax u) (x := ((0 : C₀(ℕ, ℝ)), u n))
      ⟨zero_mem_nullSimplex _, mem_nullSimplex_self _ n⟩ (zero_mem_exampleSumMax u)
    rwa [sub_zero] at h
  let J : E →L[ℝ] differenceSpan (exampleSumMax u) :=
    (ContinuousLinearMap.inr ℝ C₀(ℕ, ℝ) E).codRestrict _ (Submodule.eq_top_iff'.mp hZ)
  refine hE (hasStar_of_bounded_below hs J (c := 1) one_pos fun z => ?_)
  rw [one_mul]
  exact le_max_right ‖(0 : C₀(ℕ, ℝ))‖ ‖z‖

/-- C zachowuje RF₀ z niezmienniczością dla LR w c₀ ⊕_∞ E (wiersz 587). -/
theorem rf0InvLR_exampleSumMax (h0 : Tendsto u atTop (𝓝 0)) : HasRF0InvLR (exampleSumMax u) := by
  refine rf0InvLR_prod_of_projections ⟨0, zero_mem_exampleSumMax u⟩
    (weaklyCompact_exampleSumMax h0) (convex_exampleSumMax u)
    (hasStar_cZero.normalStructureStar _) ?_
  refine (hasNormalStructureStar_of_isCompact (isCompact_nullSimplex h0)).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hx.2

/-- Przykład 4.10 w całości, dla dowolnej ośrodkowej przestrzeni Banacha E zawierającej
niepusty słabo zwarty zbiór wypukły K₀ z nieoddalającym odwzorowaniem bez punktu stałego. -/
theorem example_sum_of_fixedPointFree [SeparableSpace E] {K₀ : Set E} {f : E → E}
    (h : FixedPointFree K₀ f) :
    ¬ HasStar E ∧ ∃ u : ℕ → E, Tendsto u atTop (𝓝 0) ∧
      (Submodule.span ℝ (range u)).topologicalClosure = ⊤ ∧ IsCompact (nullSimplex u) ∧
      Metric.diam (nullSimplex u) ≤ 1 ∧ HasNormalStructure (nullSimplex u) ∧
      WeaklyCompact (exampleSum u) ∧ HasNormalStructureStar (exampleSum u) ∧
      ¬ HasNormalStructure (exampleSum u) ∧ differenceSpan (exampleSum u) = ⊤ ∧
      ¬ HasStar (WithLp 2 (C₀(ℕ, ℝ) × E)) ∧
      (∀ x ∈ exampleSumMax u, IsDiametral (exampleSumMax u) x) ∧
      ¬ HasNormalStructureStar (exampleSumMax u) ∧ HasRF0InvLR (exampleSumMax u) := by
  obtain ⟨u, h0, hu, hd⟩ := exists_null_sequence_dense_span E
  have hE := h.not_hasStar
  exact ⟨hE, u, h0, hd, isCompact_nullSimplex h0, diam_nullSimplex_le hu,
    hasNormalStructure_of_isCompact (isCompact_nullSimplex h0), weaklyCompact_exampleSum h0,
    hasNormalStructureStar_exampleSum h0, not_hasNormalStructure_exampleSum u,
    differenceSpan_exampleSum hd, not_hasStar_cZero_pair hE,
    fun _ => isDiametral_exampleSumMax hu, not_hasNormalStructureStar_exampleSumMax hE h0 hu hd,
    rf0InvLR_exampleSumMax h0⟩

end Publication9.Revision20261222
