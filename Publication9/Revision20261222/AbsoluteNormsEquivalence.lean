module

public import Publication9.Revision20261222.ConverseProjections

/-! Propozycja 4.12 (Main-2026-12-27.tex, wiersze 614–617) w całości.
W kierunku odwrotnym tekst bierze L₁[0,1] z przykładu Alspacha. Tutaj wystarcza
L = X ⊕_∞ ℝ, gdzie X z `ExampleRows` nie spełnia (*), a τ jest drugą współrzędną.
Zbiór K jest domkniętą otoczką wypukłą zera i ciągu 2^{-(n+1)}(xₙ, 1). Dowód nie ma więc
żadnych założeń ponad treść propozycji. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

namespace AbsoluteConverse

/-- Punkty xₙ: zero i wektory jednostkowe rozpinające X. -/
def conePoint : ℕ → ExampleX
  | 0 => 0
  | n + 1 => exampleXUnit n

theorem norm_conePoint_le : ∀ n, ‖conePoint n‖ ≤ 1
  | 0 => by rw [conePoint, norm_zero]; exact zero_le_one
  | n + 1 => (norm_exampleXUnit n).le

/-- Ciąg 2^{-(n+1)}(xₙ, 1) w X ⊕_∞ ℝ. -/
def coneSeq (n : ℕ) : ExampleX × ℝ := (1 / 2 : ℝ) ^ (n + 1) • (conePoint n, 1)

theorem coneSeq_tendsto : Tendsto coneSeq atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun n => (1 / 2 : ℝ) ^ (n + 1)) (fun n => ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1))
  rw [coneSeq, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [Prod.norm_def, norm_one]
  exact max_le (norm_conePoint_le n) le_rfl

/-- Na K norma jest równa drugiej współrzędnej i nie przekracza 1/2. -/
theorem nullSimplex_coneSeq_subset :
    nullSimplex coneSeq ⊆ {p : ExampleX × ℝ | ‖p.1‖ ≤ p.2 ∧ p.2 ≤ 1 / 2} := by
  refine closedConvexHull_min ?_ ?_ ?_
  · rintro _ (rfl | ⟨n, rfl⟩)
    · constructor <;> simp
    · constructor
      · change ‖(1 / 2 : ℝ) ^ (n + 1) • conePoint n‖ ≤ (1 / 2 : ℝ) ^ (n + 1) * 1
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (norm_conePoint_le n) (by positivity)
      · change (1 / 2 : ℝ) ^ (n + 1) * 1 ≤ 1 / 2
        rw [mul_one, pow_succ]
        exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  · rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ s t hs ht hst
    constructor
    · change ‖s • p.1 + t • q.1‖ ≤ s * p.2 + t * q.2
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
      gcongr
    · change s * p.2 + t * q.2 ≤ 1 / 2
      nlinarith
  · exact (isClosed_le continuous_fst.norm continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)

theorem dense_coneSeq : (Submodule.span ℝ (nullSimplex coneSeq)).topologicalClosure = ⊤ := by
  let V := (Submodule.span ℝ (nullSimplex coneSeq)).topologicalClosure
  have hV : IsClosed (V : Set (ExampleX × ℝ)) := Submodule.isClosed_topologicalClosure _
  have h1 (n : ℕ) : (conePoint n, (1 : ℝ)) ∈ V := by
    have h := V.smul_mem ((1 / 2 : ℝ) ^ (n + 1))⁻¹
      (subset_closure (Submodule.subset_span (mem_nullSimplex_self coneSeq n)))
    rwa [coneSeq, inv_smul_smul₀ (by positivity)] at h
  have h2 : V.comap (ContinuousLinearMap.inl ℝ ExampleX ℝ).toLinearMap = ⊤ := by
    refine eq_top_of_exampleXUnit_mem
      (hV.preimage (ContinuousLinearMap.inl ℝ ExampleX ℝ).continuous) fun n => ?_
    have h := V.sub_mem (h1 (n + 1)) (h1 0)
    change (exampleXUnit n - 0, (1 : ℝ) - 1) ∈ V at h
    rwa [sub_zero, sub_self] at h
  refine Submodule.eq_top_iff'.mpr fun p => ?_
  have h3 : (p.1 - p.2 • (0 : ExampleX), (0 : ℝ)) ∈ V := Submodule.eq_top_iff'.mp h2 _
  have h4 := V.add_mem h3 (V.smul_mem p.2 (h1 0))
  have h5 : (p.1 - p.2 • (0 : ExampleX), (0 : ℝ)) + p.2 • (conePoint 0, (1 : ℝ)) = p := by
    refine Prod.ext ?_ ?_
    · change p.1 - p.2 • (0 : ExampleX) + p.2 • (0 : ExampleX) = p.1
      rw [sub_add_cancel]
    · change 0 + p.2 * 1 = p.2
      ring
  rwa [h5] at h4

/-- Para (L, τ) i zbiór K z kierunku odwrotnego. -/
theorem coneBase_coneSeq :
    ConeBase (ContinuousLinearMap.snd ℝ ExampleX ℝ) (nullSimplex coneSeq) where
  compact := isCompact_nullSimplex coneSeq_tendsto
  convex := convex_nullSimplex _
  zero_mem := zero_mem_nullSimplex _
  norm_eq p hp := by
    have h := nullSimplex_coneSeq_subset hp
    rw [Prod.norm_def, Real.norm_of_nonneg ((norm_nonneg _).trans h.1)]
    exact max_eq_right h.1
  le_half p hp := (nullSimplex_coneSeq_subset hp).2
  dense := dense_coneSeq

theorem not_hasStar_coneSpace : ¬ HasStar (ExampleX × ℝ) := by
  intro h
  refine not_hasStar_exampleX (hasStar_of_bounded_below h
    (ContinuousLinearMap.inl ℝ ExampleX ℝ) (c := 1) one_pos fun x => ?_)
  rw [one_mul]
  exact le_max_left ‖x‖ ‖(0 : ℝ)‖

end AbsoluteConverse

/-- Kierunek odwrotny propozycji 4.12: dla każdej normy absolutnej, która nie jest ściśle
wypukła, istnieje kontrprzykład (wiersze 622–665). -/
theorem exists_not_normalStructureStar_normSum {m : ℕ} {N : AbsNorm m}
    (h : ¬ StrictConvexSpace ℝ (NormSum.Plane N)) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : CompleteSpace F)
      (A : Set (NormSum N fun _ => F)), A.Nonempty ∧ WeaklyCompact A ∧ Convex ℝ A ∧
      (∀ i, HasNormalStructureStar ((fun x : NormSum N fun _ => F => x i) '' A)) ∧
      ¬ HasNormalStructureStar A := by
  obtain ⟨a, b, hs, j, hj⟩ := AbsNorm.exists_flat_segment h
  have hK := AbsoluteConverse.coneBase_coneSeq
  have h0 (i : Fin m) : 0 ≤ a i := by simpa using (hs 0 (by simp)).1 i
  have h1 (i : Fin m) : 0 ≤ a i + b i := by simpa using (hs 1 (by simp)).1 i
  let A := AbsoluteConverse.carrier N (ContinuousLinearMap.snd ℝ ExampleX ℝ)
    (nullSimplex AbsoluteConverse.coneSeq) a b
  have hw : WeaklyCompact A := AbsoluteConverse.weaklyCompact_carrier hK
  have hc : Convex ℝ A := AbsoluteConverse.convex_carrier hK h0 h1
  have hn : A.Nonempty := ⟨0, AbsoluteConverse.zero_mem_carrier hK⟩
  refine ⟨AbsoluteConverse.Factor (ExampleX × ℝ), inferInstance, inferInstance, inferInstance, A,
    hn, hw, hc, fun i => ?_, fun hA => ?_⟩
  · refine AbsoluteConverse.hasNormalStructureStar_slice hK (a := a i) (b := b i) ?_
      (weaklyCompact_linear_image hw ((ContinuousLinearMap.proj i).comp
        (NormSum.equivPi N _).toContinuousLinearMap))
    rintro _ ⟨x, ⟨w, hw, y, hy, hx⟩, rfl⟩
    exact ⟨w, hw, y i, hy i, hx i⟩
  · exact AbsoluteConverse.not_hasStar_differenceSpan_carrier hK
      AbsoluteConverse.not_hasStar_coneSpace hj
      (hA A Subset.rfl hn hw.isClosed hc fun x hx => AbsoluteConverse.isDiametral_carrier hK hs hx)

/-- Propozycja 4.12. Norma absolutna N na ℝᵐ jest ściśle wypukła wtedy i tylko wtedy, gdy dla
wszystkich przestrzeni Banacha E₁, …, E_m każdy słabo zwarty zbiór wypukły
A ⊆ (⊕ᵢ Eᵢ)_N, którego rzuty mają NS_*, ma NS_*. Założenie m ≥ 1 z tekstu nie jest potrzebne. -/
theorem strictConvexSpace_iff_normalStructureStar_normSum {m : ℕ} (N : AbsNorm m) :
    StrictConvexSpace ℝ (NormSum.Plane N) ↔
      ∀ (E : Fin m → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
        [∀ i, CompleteSpace (E i)] (A : Set (NormSum N E)), WeaklyCompact A → Convex ℝ A →
        (∀ i, HasNormalStructureStar ((fun x : NormSum N E => x i) '' A)) →
        HasNormalStructureStar A := by
  refine ⟨fun h E _ _ _ A hw hc hs => normalStructureStar_normSum hw hc hs, fun h => ?_⟩
  by_contra hN
  obtain ⟨F, _, _, _, A, -, hw, hc, hs, hA⟩ := exists_not_normalStructureStar_normSum hN
  exact hA (h (fun _ => F) A hw hc hs)

end Publication9.Revision20261222
