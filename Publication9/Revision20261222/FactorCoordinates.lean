module

public import Publication9.Revision20261222.AffineLinearPart
public import Publication9.Revision20261222.NormalStructureEquivalences
public import Publication9.Revision20261222.DiametralFlat

/-! Rozkład włączenia H ⊆ X przez Bᵐ i normowanie współrzędnych
(Main-2026-12-22.tex, wiersze 573–586 w przykładzie 4.11, część ogólna). -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace Publication9.Revision20261222

variable {X Y E ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {H : Set X} {B : Set Y}

/-- Składowa Aᵢ odwzorowania liniowego A na skończonej potędze (wiersz 577). -/
def powerComponent (A : (ι → E) →L[ℝ] X) (i : ι) : E →L[ℝ] X :=
  A.comp (ContinuousLinearMap.single ℝ (fun _ => E) i)

theorem sum_powerComponent (A : (ι → E) →L[ℝ] X) (z : ι → E) :
    ∑ i, powerComponent A i (z i) = A z := by
  change ∑ i, A (Pi.single i (z i)) = A z
  rw [← map_sum, Finset.univ_sum_single]

/-- Suma norm składowych funkcjonału na potędze z normą maksimum (wiersz 582). -/
theorem sum_norm_powerComponent_le (φ : (ι → E) →L[ℝ] ℝ) :
    ∑ i, ‖powerComponent φ i‖ ≤ ‖φ‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε / (Fintype.card ι + 1)
  have hδ : 0 < δ := by positivity
  have hz (i : ι) : ∃ z : E, ‖z‖ ≤ 1 ∧ ‖powerComponent φ i‖ - δ ≤ powerComponent φ i z := by
    by_contra! h
    have hn : ‖powerComponent φ i‖ ≤ max 0 (‖powerComponent φ i‖ - δ) := by
      refine ContinuousLinearMap.opNorm_le_of_unit_norm (le_max_left _ _) fun x hx => ?_
      refine le_max_of_le_right ((Real.norm_eq_abs _).trans_le (abs_le.mpr ⟨?_, (h x hx.le).le⟩))
      have := h (-x) (by rw [norm_neg, hx])
      rw [map_neg] at this
      linarith
    rcases le_max_iff.mp hn with h0 | h0
    · have h1 := h 0 (by simp)
      rw [map_zero] at h1
      linarith
    · linarith
  choose z hz1 hz2 using hz
  have h1 : φ z ≤ ‖φ‖ := by
    refine (le_abs_self _).trans ((φ.le_opNorm z).trans ?_)
    exact mul_le_of_le_one_right (norm_nonneg _) ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hz1)
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hz2 i
  rw [sum_powerComponent, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ] at h2
  have h3 : (Fintype.card ι : ℝ) * δ ≤ ε := by
    have : (Fintype.card ι + 1 : ℝ) * δ = ε := by
      simp only [δ]; field_simp
    nlinarith
  linarith

/-- Równość w oszacowaniu z wierszy 581–582: każda składowa funkcjonału
osiąga swoją normę na odpowiedniej współrzędnej. -/
theorem powerComponent_eq_norm {φ : (ι → E) →L[ℝ] ℝ} (hφ : ‖φ‖ ≤ 1) {z : ι → E}
    (hz : ∀ i, ‖z i‖ ≤ 1) (h : φ z = 1) (i : ι) :
    powerComponent φ i (z i) = ‖powerComponent φ i‖ := by
  have hle (j : ι) : powerComponent φ j (z j) ≤ ‖powerComponent φ j‖ :=
    (le_abs_self _).trans (((powerComponent φ j).le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hz j)))
  have hs : ∑ j, powerComponent φ j (z j) = ∑ j, ‖powerComponent φ j‖ :=
    le_antisymm (Finset.sum_le_sum fun j _ => hle j)
      (((sum_norm_powerComponent_le φ).trans hφ).trans_eq
        (h.symm.trans (sum_powerComponent φ z).symm))
  exact (Finset.sum_eq_sum_iff_of_le fun j _ => hle j).mp hs i (Finset.mem_univ i)

/-- Rozkład włączenia H ⊆ X przez potęgę B po przejściu do części liniowej L:
W jest nierozszerzające, A = lin L ma normę co najwyżej jeden, a A(Wx − Wy) = x − y. -/
structure InclusionFactorization (H : Set X) (B : Set Y) (W : H → ι → B)
    (A : (ι → differenceSpan B) →L[ℝ] X) : Prop where
  norm_le : ‖A‖ ≤ 1
  lipschitz : ∀ x y i, ‖(W x i : Y) - W y i‖ ≤ ‖(x : X) - y‖
  map_sub : ∀ x y, A (powerSub (W x) (W y)) = x - y

/-- Założenia z wierszy 573–575: LW = id na H, oba odwzorowania są nierozszerzające,
a L jest afiniczne na Bᵐ. -/
theorem exists_inclusionFactorization [CompleteSpace X] [CompleteSpace Y]
    {W : X → ι → Y} {L : (ι → Y) → X} (hc : Convex ℝ B) (hn : B.Nonempty)
    (hW : LipschitzOnWith 1 W H) (hm : MapsTo W H (univ.pi fun _ => B))
    (hL : LipschitzOnWith 1 L (univ.pi fun _ => B)) (ha : IsAffineOn (univ.pi fun _ => B) L)
    (he : ∀ x ∈ H, L (W x) = x) :
    ∃ A : (ι → differenceSpan B) →L[ℝ] X,
      InclusionFactorization H B (fun x i => ⟨W x i, hm x.2 i (mem_univ i)⟩) A := by
  obtain ⟨A, hA, hs⟩ := exists_power_linearPart hc hn hL ha
  refine ⟨A, hA, fun x y i => ?_, fun x y => ?_⟩
  · have h := hW.dist_le_mul x x.2 y y.2
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h
    exact (norm_le_pi_norm (W x - W y) i).trans h
  · rw [hs]
    exact congrArg₂ _ (he x x.2) (he y y.2)

/-- Zbiór Kᵢ, domknięta otoczka wypukła Wᵢ(H) (wiersz 585). -/
def factorHull (W : H → ι → B) (i : ι) : Set Y := closedConvexHull ℝ (range fun x => (W x i : Y))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι] in
theorem mem_factorHull (W : H → ι → B) (i : ι) (x : H) : (W x i : Y) ∈ factorHull W i :=
  subset_closedConvexHull (mem_range_self x)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι] in
theorem factorHull_subset (W : H → ι → B) (i : ι) (hc : Convex ℝ B) (hcl : IsClosed B) :
    factorHull W i ⊆ B :=
  closedConvexHull_min (range_subset_iff.mpr fun x => (W x i).2) hc hcl

/-- Funkcjonał φ, który ma wartość 1 na e − x, normuje współrzędne:
po unormowaniu φAᵢ daje jeden funkcjonał ψ na Y wspólny dla wszystkich takich x
(wiersze 578–584). -/
theorem InclusionFactorization.exists_norming {W : H → ι → B}
    {A : (ι → differenceSpan B) →L[ℝ] X} (h : InclusionFactorization H B W A)
    {φ : StrongDual ℝ X} (hφ : ‖φ‖ ≤ 1) {i : ι} (hi : φ.comp (powerComponent A i) ≠ 0) (e : H) :
    ∃ ψ : StrongDual ℝ Y, ‖ψ‖ ≤ 1 ∧ ∀ x : H, ‖(e : X) - x‖ ≤ 1 → φ ((e : X) - x) = 1 →
      ψ ((W e i : Y) - W x i) = 1 := by
  have hc : powerComponent (φ.comp A) i = φ.comp (powerComponent A i) := rfl
  have hpos := norm_pos_iff.mpr hi
  obtain ⟨ψ, hext, hn⟩ := exists_extension_norm_eq (differenceSpan B)
    (φ.comp (powerComponent A i))
  refine ⟨‖φ.comp (powerComponent A i)‖⁻¹ • ψ, ?_, fun x hx h1 => ?_⟩
  · rw [norm_smul, hn, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  · have hA : ‖φ.comp A‖ ≤ 1 := (φ.opNorm_comp_le A).trans
      ((mul_le_mul_of_nonneg_left h.norm_le (norm_nonneg φ)).trans ((mul_one _).trans_le hφ))
    have h2 := powerComponent_eq_norm hA (z := powerSub (W e) (W x))
      (fun j => (h.lipschitz e x j).trans hx)
      ((congrArg φ (h.map_sub e x)).trans h1) i
    have h3 := hext (powerSub (W e) (W x) i)
    change ‖φ.comp (powerComponent A i)‖⁻¹ * ψ ((W e i : Y) - W x i) = 1
    rw [hc] at h2
    have h4 : ψ ((W e i : Y) - W x i) = ‖φ.comp (powerComponent A i)‖ := h3.trans h2
    rw [h4, inv_mul_cancel₀ hpos.ne']

/-- Lemat 4.2 dla ciągu, którego odległości od punktów K mają wspólną granicę. -/
theorem HasNormalStructureStar.hasStar_of_tendsto_dist [CompleteSpace Y]
    (hs : HasNormalStructureStar B) (hb : Bornology.IsBounded B) {K : Set Y} (hK : K ⊆ B)
    (hcl : IsClosed K) (hc : Convex ℝ K) (a : ℕ → K) {r : ℝ}
    (ha : ∀ y ∈ K, Tendsto (fun n => dist y (a n : Y)) atTop (𝓝 r)) :
    HasStar (differenceSpan K) := by
  obtain ⟨ω, hω⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  refine hs.flatProfileCriterion hb K hK ⟨_, (a 0).2⟩ hcl hc (ω.map a) r ⟨?_, fun y hy => ?_⟩
  · exact ge_of_tendsto (ha _ (a 0).2) (Eventually.of_forall fun _ => dist_nonneg)
  · rw [Ultrafilter.coe_map, tendsto_map'_iff]
    exact (ha y hy).mono_left hω

/-- Wiersze 582–586: jeżeli dla każdego x z gęstej części H₀ zbioru H prawie wszystkie
funkcjonały φₙ mają wartość 1 na eₙ − x, a φₙAᵢ ≠ 0, to V(Kᵢ) spełnia (*). -/
theorem InclusionFactorization.hasStar_factorHull [CompleteSpace Y] {W : H → ι → B}
    {A : (ι → differenceSpan B) →L[ℝ] X} (h : InclusionFactorization H B W A)
    (hw : WeaklyCompact B) (hc : Convex ℝ B) (hs : HasNormalStructureStar B)
    {i : ι} (φ : ℕ → StrongDual ℝ X) (hφ : ∀ n, ‖φ n‖ ≤ 1)
    (hi : ∀ n, (φ n).comp (powerComponent A i) ≠ 0) (e : ℕ → H) {H₀ : Set H} (hd : Dense H₀)
    (hx : ∀ x ∈ H₀, ∀ᶠ n in atTop, ‖(e n : X) - x‖ ≤ 1 ∧ φ n ((e n : X) - x) = 1) :
    HasStar (differenceSpan (factorHull W i)) := by
  choose ψ hψ hψ1 using fun n => h.exists_norming (hφ n) (hi n) (e n)
  let a (n : ℕ) : Y := W (e n) i
  let R : Set Y := {y | ∀ᶠ n in atTop, ‖a n - y‖ ≤ 1 ∧ ψ n (a n - y) = 1}
  have hR : Convex ℝ R := by
    intro y hy z hz s t hs ht hst
    filter_upwards [hy, hz] with n hy hz
    have he : a n - (s • y + t • z) = s • (a n - y) + t • (a n - z) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hst, one_smul]
    rw [he]
    refine ⟨?_, by simp only [map_add, map_smul, hy.2, hz.2, smul_eq_mul, mul_one, hst]⟩
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    nlinarith [hy.1, hz.1]
  let D : Set Y := {y | Tendsto (fun n => dist y (a n)) atTop (𝓝 1)}
  have hRD : R ⊆ D := by
    intro y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hy] with n hn
    rw [dist_comm, dist_eq_norm]
    refine le_antisymm ?_ hn.1
    rw [← hn.2]
    exact (le_abs_self _).trans (((ψ n).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hψ n)))
  have hD : IsClosed D := by
    refine isClosed_of_closure_subset fun y hy => Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.mp hy (ε / 2) (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.mp hz (ε / 2) (half_pos hε)] with n hn
    have h1 := dist_dist_dist_le_left y z (a n)
    have h2 := dist_triangle (dist y (a n)) (dist z (a n)) 1
    linarith
  have hWc : Continuous fun x : H => (W x i : Y) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
      exact h.lipschitz x y i).continuous
  have hKD : factorHull W i ⊆ D := by
    have h1 : range (fun x : H => (W x i : Y)) ⊆ closure R := by
      rw [← image_univ, ← hd.closure_eq]
      refine (image_closure_subset_closure_image hWc).trans (closure_mono ?_)
      rintro _ ⟨x, hx0, rfl⟩
      filter_upwards [hx x hx0] with n hn
      exact ⟨(h.lipschitz _ _ i).trans hn.1, hψ1 n x hn.1 hn.2⟩
    exact (closedConvexHull_min h1 hR.closure isClosed_closure).trans (closure_minimal hRD hD)
  exact hs.hasStar_of_tendsto_dist hw.isBounded (factorHull_subset W i hc hw.isClosed)
    isClosed_closedConvexHull convex_closedConvexHull (fun n => ⟨a n, mem_factorHull W i (e n)⟩) hKD

end Publication9.Revision20261222
