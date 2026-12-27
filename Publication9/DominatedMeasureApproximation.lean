module

public import Publication9.DentableMeasureLocalization

/-! Bounded integrable approximations of a dominated vector measure.
This is a step towards a density, not yet the vector Radon--Nikodym theorem. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal ENNReal Function
namespace Publication9
variable {Ω X : Type} [MeasurableSpace Ω]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
/-- Glue constants on disjoint measurable cells, with zero elsewhere. -/
theorem exists_integrable_cell_function (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : ℕ → Set Ω) (hE : ∀ n, MeasurableSet (E n))
    (hd : Pairwise (Disjoint on E)) (x : ℕ → X) (M : ℝ≥0)
    (hx : ∀ n, ‖x n‖ ≤ M) :
    ∃ g : Ω → X, Integrable g μ ∧ (∀ ω, ‖g ω‖ ≤ M) ∧
      ∀ n, EqOn g (fun _ => x n) (E n) := by
  classical
  borelize X
  have hcompat : Pairwise fun i j =>
      EqOn (fun _ : Ω => x i) (fun _ => x j) (E i ∩ E j) := by
    intro i j hij ω hω
    exact False.elim ((disjoint_left.mp (hd hij)) hω.1 hω.2)
  obtain ⟨f, hf, hfcell⟩ :=
    exists_measurable_piecewise E hE (fun n _ => x n) (fun _ => measurable_const) hcompat
  let U := ⋃ n, E n
  have hU : MeasurableSet U := MeasurableSet.iUnion hE
  let g := U.indicator f
  have hgcell : ∀ n, EqOn g (fun _ => x n) (E n) := by
    intro n ω hω
    have hωU : ω ∈ U := mem_iUnion.mpr ⟨n, hω⟩
    simpa [g, hωU] using hfcell n hω
  have hgnorm : ∀ ω, ‖g ω‖ ≤ M := by
    intro ω
    by_cases hω : ω ∈ U
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hω
      rw [hgcell n hn]
      exact hx n
    · simp [g, hω]
  have hcount : (range g).Countable := by
    apply ((countable_range x).insert 0).mono
    rintro _ ⟨ω, rfl⟩
    by_cases hω : ω ∈ U
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hω
      rw [hgcell n hn]
      exact mem_insert_of_mem _ (mem_range_self n)
    · simp [g, hω]
  have hgstrong : StronglyMeasurable g :=
    stronglyMeasurable_iff_measurable_separable.mpr ⟨hf.indicator hU, hcount.isSeparable⟩
  exact ⟨g, ⟨hgstrong.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (ae_of_all μ hgnorm)⟩, hgnorm, hgcell⟩

omit [NormedSpace ℝ X] in
/-- Bounds on all subsets of the cells pass to every measurable set. -/
theorem norm_le_of_cell_bounds (μ : Measure Ω) [IsFiniteMeasure μ]
    (σ : VectorMeasure Ω X)
    (hnull : ∀ B, MeasurableSet B → μ B = 0 → σ B = 0)
    (E : ℕ → Set Ω) (hE : ∀ n, MeasurableSet (E n))
    (hd : Pairwise (Disjoint on E)) (hcover : μ (⋃ n, E n)ᶜ = 0)
    (c : ℝ) (hc : ∀ n B, MeasurableSet B → B ⊆ E n → ‖σ B‖ ≤ c * μ.real B) :
    ∀ B, MeasurableSet B → ‖σ B‖ ≤ c * μ.real B := by
  intro B hB
  let F : ℕ → Set Ω := fun n => B ∩ E n
  have hF : ∀ n, MeasurableSet (F n) := fun n => hB.inter (hE n)
  have hdF : Pairwise (Disjoint on F) := by
    intro i j hij
    exact (hd hij).mono inter_subset_right inter_subset_right
  have hUF : MeasurableSet (⋃ n, F n) := MeasurableSet.iUnion hF
  have hsub : (⋃ n, F n) ⊆ B := iUnion_subset fun _ => inter_subset_left
  have hnullF : μ (B \ ⋃ n, F n) = 0 := by
    apply measure_mono_null (t := (⋃ n, E n)ᶜ) _ hcover
    intro ω hω hωU
    obtain ⟨n, hn⟩ := mem_iUnion.mp hωU
    exact hω.2 (mem_iUnion.mpr ⟨n, hω.1, hn⟩)
  have hσU : σ (⋃ n, F n) = σ B := by
    have hadd := σ.of_add_of_sdiff hUF hB hsub
    rw [hnull _ (hB.diff hUF) hnullF, add_zero] at hadd
    exact hadd
  have hμU : μ.real (⋃ n, F n) = μ.real B := by
    have hadd := μ.toSignedMeasure.of_add_of_sdiff hUF hB hsub
    simpa [Measure.toSignedMeasure_apply, hUF, hB, hB.diff hUF,
      (measureReal_eq_zero_iff).mpr hnullF] using hadd
  have hsσ : HasSum (fun n => σ (F n)) (σ B) := by
    rw [← hσU]
    exact σ.hasSum_of_disjoint_iUnion hF hdF
  have hsμ : HasSum (fun n => μ.real (F n)) (μ.real B) := by
    rw [← hμU]
    simpa [Measure.toSignedMeasure_apply, hF, hUF] using
      μ.toSignedMeasure.hasSum_of_disjoint_iUnion hF hdF
  exact hsσ.norm_le_of_bounded (hsμ.mul_left c)
    (fun n => hc n (F n) (hF n) inter_subset_right)

/-- Arbitrarily small dominated error, with a bounded integrable density. -/
theorem exists_dominated_density_approximation [CompleteSpace X]
    (h : HasBoundedSetDentability X) (μ : Measure Ω) [IsFiniteMeasure μ]
    (ν : VectorMeasure Ω X) (M : ℝ≥0)
    (hM : ∀ A, MeasurableSet A → ‖ν A‖ ≤ (M : ℝ) * μ.real A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Ω → X, Integrable g μ ∧ (∀ ω, ‖g ω‖ ≤ M) ∧
      ∀ B, MeasurableSet B → ‖ν B - ∫ ω in B, g ω ∂μ‖ ≤ ε * μ.real B := by
  obtain ⟨E, x, hE, hd, hcover, hx, herr⟩ :=
    exists_disjoint_local_constant_cover h μ ν M hM hε
  obtain ⟨g, hg, hgnorm, hgcell⟩ := exists_integrable_cell_function μ E hE hd x M hx
  let σ : VectorMeasure Ω X := ν - μ.withDensityᵥ g
  have hσ (B : Set Ω) (hB : MeasurableSet B) :
      σ B = ν B - ∫ ω in B, g ω ∂μ := by
    simp [σ, sub_apply, withDensityᵥ_apply hg hB]
  have hnull : ∀ B, MeasurableSet B → μ B = 0 → σ B = 0 := by
    intro B hB hz
    have hν : ν B = 0 := by
      apply norm_eq_zero.mp
      have hb := hM B hB
      rw [(measureReal_eq_zero_iff).mpr hz, mul_zero] at hb
      exact le_antisymm hb (norm_nonneg _)
    rw [hσ B hB, hν]
    simp [Measure.restrict_eq_zero.mpr hz]
  have hcell : ∀ n B, MeasurableSet B → B ⊆ E n → ‖σ B‖ ≤ ε * μ.real B := by
    intro n B hB hBE
    have hi : ∫ ω in B, g ω ∂μ = μ.real B • x n := by
      rw [setIntegral_congr_fun hB (fun ω hω => hgcell n (hBE hω))]
      simp [Measure.real]
    rw [hσ B hB, hi]
    exact herr n B hB hBE
  refine ⟨g, hg, hgnorm, ?_⟩
  intro B hB
  rw [← hσ B hB]
  exact norm_le_of_cell_bounds μ σ hnull E hE hd hcover ε hcell B hB

end Publication9
