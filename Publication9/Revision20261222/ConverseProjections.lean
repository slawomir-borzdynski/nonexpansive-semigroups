module

public import Publication9.Revision20261222.ConverseSet

/-! Rzuty zbioru A z kierunku odwrotnego propozycji 4.12 mają NS_*
(Main-2026-12-27.tex, wiersze 644–651). -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty BoundedContinuousFunction Pointwise
namespace Publication9.Revision20261222

/-- Podzbiór domkniętej podprzestrzeni spełniającej (*) ma NS_*. -/
theorem hasNormalStructureStar_of_subset {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : Submodule ℝ X} (h : HasStar V) (hcl : IsClosed (V : Set X)) {A : Set X}
    (hA : A ⊆ V) : HasNormalStructureStar A := by
  intro D hD _ _ _ _
  refine h.of_submodule_le (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hcl)
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact V.sub_mem (hA (hD hx)) (hA (hD hy))

namespace AbsoluteConverse

variable {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] {τ : L →L[ℝ] ℝ} {K : Set L}
    {m : ℕ} {N : AbsNorm m} {a b : Fin m → ℝ}

/-- Izometryczne włożenie c₀ ⊕ 0 w F. -/
def cZeroPart (L : Type) [NormedAddCommGroup L] [NormedSpace ℝ L] :
    C₀(ℕ, ℝ) →ₗᵢ[ℝ] Factor L where
  toLinearMap := ((inl L).comp cZeroIncl.toContinuousLinearMap).toLinearMap
  norm_map' y := (norm_inl _).trans (cZeroIncl.norm_map y)

/-- Podprzestrzeń c ⊕ 0 w F, czyli c₀ ⊕ 0 z dołączonym punktem (1, 0). -/
def convergentPart (L : Type) [NormedAddCommGroup L] [NormedSpace ℝ L] :
    Submodule ℝ (Factor L) :=
  LinearMap.range (cZeroPart L).toLinearMap ⊔ Submodule.span ℝ {inl L 1}

theorem isClosed_range_cZeroPart :
    IsClosed (LinearMap.range (cZeroPart L).toLinearMap : Set (Factor L)) :=
  (cZeroPart L).isometry.isClosedEmbedding.isClosed_range

theorem isClosed_convergentPart : IsClosed (convergentPart L : Set (Factor L)) :=
  Submodule.isClosed_sup_finiteDimensional _ _ isClosed_range_cZeroPart

/-- Przestrzeń c spełnia (*) (wiersz 644). -/
theorem hasStar_convergentPart : HasStar (convergentPart L) :=
  (hasStar_cZero.of_equiv (cZeroPart L).equivRange.symm.toContinuousLinearEquiv).sup_singleton
    isClosed_range_cZeroPart _

/-- Dla z' → z₀ po współrzędnych i z₀ − z ∈ c₀ granica ‖z' − z‖ nie jest mniejsza niż
granica ‖z' − z₀‖ (wiersze 648–650). -/
theorem eventually_norm_sub_le {ι : Type} {ω : Filter ι} {g : ι → ℕ →ᵇ ℝ} {z₀ z : ℕ →ᵇ ℝ}
    (hg : ∀ n, Tendsto (fun i => g i n) ω (𝓝 (z₀ n)))
    (hz : Tendsto (fun n => z₀ n - z n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in ω, ‖z₀ - g i‖ ≤ ‖z - g i‖ + ε := by
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hz) ε hε
  have h1 : ∀ᶠ i in ω, ∀ n ∈ Finset.range M, dist (g i n) (z₀ n) < ε :=
    (Finset.eventually_all _).mpr fun n _ => (Metric.tendsto_nhds.mp (hg n)) ε hε
  filter_upwards [h1] with i hi
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun n => ?_
  change |z₀ n - g i n| ≤ _
  by_cases hn : n < M
  · have h2 := hi n (Finset.mem_range.mpr hn)
    rw [dist_comm, Real.dist_eq] at h2
    linarith [norm_nonneg (z - g i)]
  · have h2 := hM n (not_lt.mp hn)
    rw [dist_zero_right, Real.norm_eq_abs] at h2
    have h3 : |z n - g i n| ≤ ‖z - g i‖ := (z - g i).norm_coe_le_norm n
    have h4 := abs_add_le (z₀ n - z n) (z n - g i n)
    rw [sub_add_sub_cancel] at h4
    linarith

/-- Przypadek b > 0: druga współrzędna jest stała na każdym zbiorze B ⊆ aH × bK z płaskim
profilem, więc V(B) zawiera się w c₀ (wiersze 645–651). -/
theorem snd_eq_of_flat {a : ℝ} {K' : Set L} (hK' : IsCompact K') {D : Set (Factor L)}
    (hD : ∀ x ∈ D, (∃ y : C₀(ℕ, ℝ), fst x = a • cZeroIncl y) ∧ snd x ∈ K')
    (hw : WeaklyCompact D) {ω : Ultrafilter D} {r : ℝ} (hω : FlatDistanceProfile D ω r) :
    ∃ u₀ : L, ∀ x ∈ D, snd x = u₀ := by
  -- słaba granica d₀ ∈ D i granica w normie drugiej współrzędnej
  obtain ⟨_, ⟨d₀, hd₀, rfl⟩, hlim⟩ := hw.ultrafilter_le_nhds
    (ω.map fun x : D => toWeakSpace ℝ (Factor L) (x : Factor L))
    (tendsto_principal.mpr (Eventually.of_forall fun x : D => mem_image_of_mem _ x.2))
  have hweak : WeakTendsto (fun x : D => (x : Factor L)) (ω : Filter D) d₀ := hlim
  obtain ⟨u₁, -, hu₁⟩ := hK'.ultrafilter_le_nhds (ω.map fun x : D => snd (x : Factor L))
    (tendsto_principal.mpr (Eventually.of_forall fun x : D => (hD x x.2).2))
  have hsnd : Tendsto (fun x : D => snd (x : Factor L)) (ω : Filter D) (𝓝 u₁) := hu₁
  have hu : snd d₀ = u₁ := by
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun f => ?_
    refine tendsto_nhds_unique (weakTendsto_dual hweak (f.comp (sndL L))) ?_
    exact (f.continuous.tendsto u₁).comp hsnd
  refine ⟨u₁, fun x hx => ?_⟩
  have hfst (n : ℕ) : Tendsto (fun y : D => fst (y : Factor L) n) (ω : Filter D)
      (𝓝 (fst d₀ n)) :=
    weakTendsto_dual hweak ((BoundedContinuousFunction.evalCLM ℝ n).comp (fstL L))
  have hz : Tendsto (fun n => fst d₀ n - fst x n) atTop (𝓝 0) := by
    obtain ⟨y, hy⟩ := (hD x hx).1
    obtain ⟨y₀, hy₀⟩ := (hD d₀ hd₀).1
    rw [hy, hy₀]
    have h := ((cZero_tendsto y₀).const_mul a).sub ((cZero_tendsto y).const_mul a)
    rw [mul_zero, sub_zero] at h
    exact h
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := hω.2 x hx
  have h2 := hω.2 d₀ hd₀
  have h3 : Tendsto (fun y : D => ‖snd x - snd (y : Factor L)‖ - ‖snd d₀ - snd (y : Factor L)‖)
      (ω : Filter D) (𝓝 (‖snd x - u₁‖ - 0)) := by
    refine (tendsto_const_nhds.sub hsnd).norm.sub ?_
    have h := (tendsto_const_nhds (x := snd d₀)).sub hsnd
    rw [hu, sub_self] at h
    simpa [hu] using h.norm
  have h4 := h1.sub h2
  rw [sub_self] at h4
  have h5 := le_of_tendsto_of_tendsto h3 (h4.add_const ε) (by
    filter_upwards [eventually_norm_sub_le hfst hz hε] with y hy
    rw [dist_eq_norm, dist_eq_norm, norm_eq, norm_eq]
    change _ ≤ ‖fst x - fst (y : Factor L)‖ + ‖snd x - snd (y : Factor L)‖ -
      (‖fst d₀ - fst (y : Factor L)‖ + ‖snd d₀ - snd (y : Factor L)‖) + ε
    linarith)
  linarith

/-- Zbiór punktów i-tej współrzędnej. -/
def slice (τ : L →L[ℝ] ℝ) (K : Set L) (a b : ℝ) : Set (Factor L) :=
  {x | ∃ w ∈ K, ∃ y ∈ exampleHZero, x = point τ a b w y}

theorem slice_subset_convergentPart {a b : ℝ} (hb : b ≤ 0) :
    slice τ K a b ⊆ convergentPart L := by
  rintro _ ⟨w, hw, y, hy, rfl⟩
  change _ ∈ convergentPart L
  rw [point, posPart_of_nonpos hb, zero_smul, ← inl_apply, level, map_add, map_smul, map_smul]
  refine Submodule.add_mem _ ?_ ?_
  · exact Submodule.smul_mem _ _
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · exact Submodule.smul_mem _ _ (Submodule.mem_sup_left ⟨y, rfl⟩)

theorem slice_of_pos {a b : ℝ} (hb : 0 < b) {x : Factor L} (hx : x ∈ slice τ K a b) :
    (∃ y : C₀(ℕ, ℝ), fst x = a • cZeroIncl y) ∧ snd x ∈ b • K := by
  obtain ⟨w, hw, y, hy, rfl⟩ := hx
  have h2 : point τ a b w y = pair (a • cZeroIncl y) (b • w) := by
    rw [point, level, negPart_of_nonneg hb.le, posPart_of_nonneg hb.le]
    simp
  rw [h2]
  exact ⟨⟨y, rfl⟩, smul_mem_smul_set hw⟩

/-- Każdy słabo zwarty podzbiór zbioru z wierszy 633–638 ma NS_* (wiersze 644–651). -/
theorem hasNormalStructureStar_slice (hK : ConeBase τ K) {a b : ℝ} {P : Set (Factor L)}
    (hP : P ⊆ slice τ K a b) (hwP : WeaklyCompact P) : HasNormalStructureStar P := by
  rcases le_or_gt b 0 with hb | hb
  · exact hasNormalStructureStar_of_subset hasStar_convergentPart isClosed_convergentPart
      (hP.trans (slice_subset_convergentPart hb))
  · intro D hD hn hcl hc hd
    have hwD := hwP.of_closed_convex_subset hcl hc hD
    obtain ⟨ω, hω⟩ := exists_flat_profile_of_diametral hn hwD.isBounded hc hd
    have hS (x : Factor L) (hx : x ∈ D) := slice_of_pos hb (hP (hD hx))
    obtain ⟨u₀, hu₀⟩ := snd_eq_of_flat (hK.compact.smul b) hS hwD hω
    refine hasStar_convergentPart.of_submodule_le (Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr ?_) isClosed_convergentPart)
    rintro _ ⟨x, hx, x', hx', rfl⟩
    obtain ⟨y, hy⟩ := (hS x hx).1
    obtain ⟨y', hy'⟩ := (hS x' hx').1
    refine Submodule.mem_sup_left ⟨a • y - a • y', ?_⟩
    change inl L (cZeroIncl (a • y - a • y')) = x - x'
    rw [← pair_fst_snd x, ← pair_fst_snd x', hu₀ x hx, hu₀ x' hx', hy, hy', pair_sub, sub_self,
      inl_apply, map_sub, map_smul, map_smul]

end AbsoluteConverse

end Publication9.Revision20261222
