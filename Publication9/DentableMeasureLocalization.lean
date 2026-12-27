module

public import Publication9.ApproximateBush

/-! Local approximation of dominated vector measures from dentability.
The scalar selection uses Hahn decomposition; no vector-valued density or
Radon--Nikodym property is assumed. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal Function
namespace Publication9

variable {Ω X : Type} [MeasurableSpace Ω]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A strict average inequality can be made hereditary on a positive set. -/
theorem exists_subset_strict_average (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : SignedMeasure Ω)
    (hnull : ∀ A, MeasurableSet A → μ A = 0 → s A = 0)
    {S : Set Ω} (hS : MeasurableSet S) {a : ℝ} (ha : a * μ.real S < s S) :
    ∃ E ⊆ S, MeasurableSet E ∧ μ E ≠ 0 ∧
      ∀ B, MeasurableSet B → B ⊆ E → μ B ≠ 0 → a * μ.real B < s B := by
  have hμS : μ S ≠ 0 := by
    intro hz
    have hs := hnull S hS hz
    simp [hs, (measureReal_eq_zero_iff).mpr hz] at ha
  have hμSpos : 0 < μ.real S :=
    ENNReal.toReal_pos hμS (measure_ne_top μ S)
  obtain ⟨b, hab, hb⟩ := exists_between ((lt_div_iff₀ hμSpos).2 ha)
  let t : SignedMeasure Ω := s - b • μ.toSignedMeasure
  have ht (A : Set Ω) (hA : MeasurableSet A) : t A = s A - b * μ.real A := by
    simp [t, sub_apply, smul_apply, hA]
  have htS : 0 < t S := by
    rw [ht S hS]
    exact sub_pos.mpr ((lt_div_iff₀ hμSpos).1 hb)
  obtain ⟨P, hP, hPpos, hPneg⟩ := t.exists_compl_positive_negative
  let E := S ∩ P
  have hE : MeasurableSet E := hS.inter hP
  have hEP : E ⊆ P := inter_subset_right
  have hES : E ⊆ S := inter_subset_left
  have hneg : t (S \ E) ≤ 0 := by
    have hsub : S \ E ⊆ Pᶜ := by
      intro ω hω
      exact fun hp => hω.2 ⟨hω.1, hp⟩
    have := (VectorMeasure.restrict_le_restrict_iff t 0 hP.compl).1 hPneg
      (hS.diff hE) hsub
    simpa using this
  have htE : 0 < t E := by
    have hadd := t.of_add_of_sdiff hE hS hES
    linarith
  have hEpos : μ E ≠ 0 := by
    intro hz
    have hs := hnull E hE hz
    have : t E = 0 := by rw [ht E hE, hs, (measureReal_eq_zero_iff).mpr hz]; ring
    exact htE.ne' this
  refine ⟨E, hES, hE, hEpos, ?_⟩
  intro B hB hBE hBpos
  have hμB : 0 < μ.real B := ENNReal.toReal_pos hBpos (measure_ne_top μ B)
  have htB := (VectorMeasure.restrict_le_restrict_iff 0 t hP).1 hPpos
    hB (hBE.trans hEP)
  have hbound : b * μ.real B ≤ s B := by
    simpa only [zero_apply, ht B hB, sub_nonneg] using htB
  exact (mul_lt_mul_of_pos_right hab hμB).trans_le hbound

/-- Normalized values over the positive measurable subsets of S. -/
def measureAverages (μ : Measure Ω) (ν : VectorMeasure Ω X) (S : Set Ω) : Set X :=
  {x | ∃ A, MeasurableSet A ∧ A ⊆ S ∧ μ A ≠ 0 ∧ x = (μ.real A)⁻¹ • ν A}

theorem norm_measureAverage_le (μ : Measure Ω) [IsFiniteMeasure μ]
    (ν : VectorMeasure Ω X) (M : ℝ≥0)
    (hM : ∀ A, MeasurableSet A → ‖ν A‖ ≤ (M : ℝ) * μ.real A)
    {S : Set Ω} {x : X} (hx : x ∈ measureAverages μ ν S) : ‖x‖ ≤ M := by
  obtain ⟨A, hA, _, hpos, rfl⟩ := hx
  have hp : 0 < μ.real A := ENNReal.toReal_pos hpos (measure_ne_top μ A)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  calc
    (μ.real A)⁻¹ * ‖ν A‖ ≤ (μ.real A)⁻¹ * ((M : ℝ) * μ.real A) :=
      mul_le_mul_of_nonneg_left (hM A hA) (inv_nonneg.mpr hp.le)
    _ = M := by field_simp

/-- On a positive subset, a dominated vector measure is uniformly close to a
constant density, including on every measurable subset of that subset. -/
theorem exists_local_constant_of_dentability (h : HasBoundedSetDentability X)
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : VectorMeasure Ω X) (M : ℝ≥0)
    (hM : ∀ A, MeasurableSet A → ‖ν A‖ ≤ (M : ℝ) * μ.real A)
    {S : Set Ω} (hS : MeasurableSet S) (hpos : μ S ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E ⊆ S, MeasurableSet E ∧ μ E ≠ 0 ∧ ∃ x : X, ‖x‖ ≤ M ∧
      ∀ B, MeasurableSet B → B ⊆ E →
        ‖ν B - μ.real B • x‖ ≤ ε * μ.real B := by
  have hC : ∀ x ∈ measureAverages μ ν S, ‖x‖ ≤ M :=
    fun _ hx => norm_measureAverage_le μ ν M hM hx
  have hne : (measureAverages μ ν S).Nonempty :=
    ⟨(μ.real S)⁻¹ • ν S, S, hS, Subset.rfl, hpos, rfl⟩
  obtain ⟨f, a, x, hx, hfx, hsmall⟩ :=
    exists_small_slice_of_boundedSetDentability h hne M hC hε
  have hnormx := hC x hx
  obtain ⟨A, hA, hAS, hApos, hxA⟩ := hx
  have hμA : 0 < μ.real A := ENNReal.toReal_pos hApos (measure_ne_top μ A)
  let s : SignedMeasure Ω := ν.mapRange (f : X →+ ℝ) f.continuous
  have hs (B : Set Ω) : s B = f (ν B) := rfl
  have hνnull (B : Set Ω) (hB : MeasurableSet B) (hz : μ B = 0) : ν B = 0 := by
    apply norm_eq_zero.mp
    have := hM B hB
    rw [(measureReal_eq_zero_iff).mpr hz, mul_zero] at this
    exact le_antisymm this (norm_nonneg _)
  have hsnull : ∀ B, MeasurableSet B → μ B = 0 → s B = 0 := by
    intro B hB hz
    rw [hs, hνnull B hB hz, map_zero]
  have ha : a * μ.real A < s A := by
    have hfavg : a < f (ν A) / μ.real A := by
      simpa [hxA, map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm] using hfx
    exact (lt_div_iff₀ hμA).1 hfavg
  obtain ⟨E, hEA, hE, hEpos, hEall⟩ := exists_subset_strict_average μ s hsnull hA ha
  refine ⟨E, hEA.trans hAS, hE, hEpos, x, hnormx, ?_⟩
  intro B hB hBE
  by_cases hz : μ B = 0
  · rw [hνnull B hB hz, (measureReal_eq_zero_iff).mpr hz]
    simp
  have hμB : 0 < μ.real B := ENNReal.toReal_pos hz (measure_ne_top μ B)
  have hBavg : (μ.real B)⁻¹ • ν B ∈ measureAverages μ ν S :=
    ⟨B, hB, hBE.trans (hEA.trans hAS), hz, rfl⟩
  have hfB : a < f ((μ.real B)⁻¹ • ν B) := by
    have := (lt_div_iff₀ hμB).2 (hEall B hB hBE hz)
    simpa [hs, map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm] using this
  have hclose := hsmall _ hBavg hfB
  have hid : ν B - μ.real B • x =
      μ.real B • ((μ.real B)⁻¹ • ν B - x) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hμB.ne', one_smul]
  rw [hid, norm_smul, Real.norm_of_nonneg hμB.le]
  exact (mul_le_mul_of_nonneg_left hclose.le hμB.le).trans_eq (mul_comm _ _)

theorem exists_local_constant_of_variationStability [CompleteSpace X]
    (h : HasPiecewiseAffineVariationStability X)
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : VectorMeasure Ω X) (M : ℝ≥0)
    (hM : ∀ A, MeasurableSet A → ‖ν A‖ ≤ (M : ℝ) * μ.real A)
    {S : Set Ω} (hS : MeasurableSet S) (hpos : μ S ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E ⊆ S, MeasurableSet E ∧ μ E ≠ 0 ∧ ∃ x : X, ‖x‖ ≤ M ∧
      ∀ B, MeasurableSet B → B ⊆ E →
        ‖ν B - μ.real B • x‖ ≤ ε * μ.real B := by
  exact exists_local_constant_of_dentability
    (boundedSetDentability_of_variationStability h) μ ν M hM hS hpos hε

/-- Countably many disjoint local approximations cover almost all of Ω.
Empty cells are allowed, so this also includes the zero scalar measure. -/
theorem exists_disjoint_local_constant_cover (h : HasBoundedSetDentability X)
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : VectorMeasure Ω X) (M : ℝ≥0)
    (hM : ∀ A, MeasurableSet A → ‖ν A‖ ≤ (M : ℝ) * μ.real A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : ℕ → Set Ω) (x : ℕ → X),
      (∀ n, MeasurableSet (E n)) ∧ Pairwise (Disjoint on E) ∧
      μ (⋃ n, E n)ᶜ = 0 ∧ (∀ n, ‖x n‖ ≤ M) ∧
      ∀ n B, MeasurableSet B → B ⊆ E n →
        ‖ν B - μ.real B • x n‖ ≤ ε * μ.real B := by
  classical
  let C : Set (Set Ω) := {E | MeasurableSet E ∧ ∃ x : X, ‖x‖ ≤ M ∧
    ∀ B, MeasurableSet B → B ⊆ E → ‖ν B - μ.real B • x‖ ≤ ε * μ.real B}
  have hempty : ∅ ∈ C := by
    refine ⟨MeasurableSet.empty, 0, by simp, ?_⟩
    intro B _ hB
    have : B = ∅ := subset_empty_iff.mp hB
    subst B
    simp
  obtain ⟨D, hDC, hDc, hDall⟩ :=
    Measure.exists_ae_subset_biUnion_countable (μ := μ) (C := C) (fun _ hE => hE.1)
  let U := ⋃₀ D
  have hU : MeasurableSet U :=
    MeasurableSet.sUnion hDc (fun E hE => (hDC hE).1)
  have hcover : μ Uᶜ = 0 := by
    by_contra hz
    obtain ⟨E, hES, hE, hEpos, x, hx, herr⟩ :=
      exists_local_constant_of_dentability h μ ν M hM hU.compl hz hε
    have hnull : μ (E \ U) = 0 :=
      ae_subset.mp (hDall E ⟨hE, x, hx, herr⟩)
    have hsub : E ⊆ E \ U := fun _ hω => ⟨hω, hES hω⟩
    exact hEpos (measure_mono_null hsub hnull)
  obtain ⟨f, hf⟩ := (hDc.insert ∅).exists_eq_range ⟨∅, mem_insert _ _⟩
  have hfC : ∀ n, f n ∈ C := by
    intro n
    have hfn : f n ∈ insert ∅ D := by rw [hf]; exact mem_range_self n
    rcases mem_insert_iff.mp hfn with he | hd
    · simpa only [he] using hempty
    · exact hDC hd
  have hUf : (⋃ n, f n) = U := by
    rw [← sUnion_range, ← hf]
    simp [U]
  choose x hx herr using fun n => (hfC n).2
  refine ⟨disjointed f, x, (fun n => MeasurableSet.disjointed (fun i => (hfC i).1) n),
    disjoint_disjointed f, ?_, hx, ?_⟩
  · rw [iUnion_disjointed, hUf]
    exact hcover
  · intro n B hB hBE
    exact herr n B hB (hBE.trans (disjointed_subset f n))

theorem exists_disjoint_local_constant_cover_of_variationStability [CompleteSpace X]
    (h : HasPiecewiseAffineVariationStability X)
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : VectorMeasure Ω X) (M : ℝ≥0)
    (hM : ∀ A, MeasurableSet A → ‖ν A‖ ≤ (M : ℝ) * μ.real A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : ℕ → Set Ω) (x : ℕ → X),
      (∀ n, MeasurableSet (E n)) ∧ Pairwise (Disjoint on E) ∧
      μ (⋃ n, E n)ᶜ = 0 ∧ (∀ n, ‖x n‖ ≤ M) ∧
      ∀ n B, MeasurableSet B → B ⊆ E n →
        ‖ν B - μ.real B • x n‖ ≤ ε * μ.real B := by
  exact exists_disjoint_local_constant_cover
    (boundedSetDentability_of_variationStability h) μ ν M hM hε

end Publication9
