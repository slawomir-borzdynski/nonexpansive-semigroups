module

public import Publication9.Revision20261222.ExampleCoverMap
public import Publication9.Revision20261222.ExampleNoFactorization

/-! Brak skończonego pokrycia w przykładzie 4.11 (Main-2026-12-22.tex, wiersze 606–610).
Punkt e_{N+1} z tekstu to `cZeroUnit N`, a składowa w_{2N} ma tu numer 2N − 1. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty Pointwise
namespace Publication9.Revision20261222

section Scaling
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {B : Set Y}

theorem dist_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (x y : Y) :
    dist (c • x) (c • y) = c * dist x y := by
  rw [dist_smul₀, Real.norm_of_nonneg hc]

theorem differenceSpan_smul {c : ℝ} (hc : c ≠ 0) (K : Set Y) :
    differenceSpan (c • K) = differenceSpan K := by
  have h : c • K - c • K = c • (K - K) := (image_sub (DistribSMul.toAddMonoidHom Y c)).symm
  change (Submodule.span ℝ (c • K - c • K)).topologicalClosure =
    (Submodule.span ℝ (K - K)).topologicalClosure
  rw [h, Submodule.span_smul_eq_of_isUnit _ _ hc.isUnit]

theorem IsDiametral.smul {K : Set Y} {x : Y} (h : IsDiametral K x) {c : ℝ} (hc : 0 < c) :
    IsDiametral (c • K) (c • x) := by
  refine ⟨smul_mem_smul_set h.1, ?_⟩
  have h1 : dist (c • x) '' (c • K) = (fun t => c * t) '' (dist x '' K) := by
    rw [← image_smul, image_image, image_image]
    refine image_congr fun y _ => ?_
    rw [dist_smul₀, Real.norm_of_nonneg hc.le]
  rw [h1, diam_smul₀, Real.norm_of_nonneg hc.le]
  exact h.2.mul_left hc.le

/-- NS_* zachowuje się przy skalowaniu zbioru. -/
theorem HasNormalStructureStar.smul (h : HasNormalStructureStar B) {c : ℝ} (hc : 0 < c) :
    HasNormalStructureStar (c • B) := by
  intro K hK hn hcl hcv hd
  have h1 : c⁻¹ • K ⊆ B := (subset_smul_set_iff₀ hc.ne').mp hK
  have h2 := h (c⁻¹ • K) h1 hn.smul_set (hcl.smul_of_ne_zero (inv_ne_zero hc.ne')) (hcv.smul _) (by
    rintro _ ⟨x, hx, rfl⟩
    exact (hd x hx).smul (inv_pos.mpr hc))
  rwa [differenceSpan_smul (inv_ne_zero hc.ne')] at h2

end Scaling

/-- Potęgi Tᵏ z k ≤ N zachowują składową w_{2N} nad punktem e_{N+1} (wiersz 607). -/
theorem coverMap_iterate_snd {N k : ℕ} (hk : k ≤ N) {x : CoverSpace}
    (hx : x.fst = cZeroUnit N) :
    (coverMap^[k] x).snd.1 (2 * N - 1) = x.snd.1 (2 * N - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : shiftMap (coverMap^[k] x).fst = (1 / 4 ^ (k + 1) : ℝ) • cZeroUnit (N - (k + 1)) := by
      have h := shiftMap_iterate_unit zero_le_one (N - (k + 1)) (k + 1)
      rw [Nat.sub_add_cancel hk, one_smul, Function.iterate_succ_apply'] at h
      rw [coverMap_iterate_fst, hx, h]
    rw [Function.iterate_succ_apply']
    change dampFactor ‖shiftMap (coverMap^[k] x).fst‖ (2 * N - 1) •
      (coverMap^[k] x).snd.1 (2 * N - 1) = _
    rw [ih (by omega), h1, norm_smul, norm_cZeroUnit, mul_one]
    have h2 : dampFactor ‖(1 / 4 ^ (k + 1) : ℝ)‖ (2 * N - 1) = 1 := by
      refine min_eq_left ?_
      rw [abs_norm, Real.norm_of_nonneg (by positivity), mul_one_div, one_le_div (by positivity),
        Nat.sub_add_cancel (by omega), pow_mul]
      norm_num
      exact pow_le_pow_right₀ (by norm_num) hk
    rw [h2, one_smul]

/-- Włókno {e_{N+1}} × 2^{-2N}H w C, sparametryzowane przez H. -/
def coverFibre (N : ℕ) (x : ExampleX) : CoverSpace :=
  WithLp.toLp 1 (cZeroUnit N, cZeroPut (2 * N - 1) ((1 / 2 : ℝ) ^ (2 * N - 1 + 1) • x))

theorem coverFibre_mem (N : ℕ) {x : ExampleX} (hx : x ∈ exampleHX) :
    coverFibre N x ∈ coverSet := by
  refine ⟨mem_nullSimplex_self _ _, fun j => ?_⟩
  change (cZeroPut (E := fun _ : ℕ => ExampleX) (2 * N - 1)
    ((1 / 2 : ℝ) ^ (2 * N - 1 + 1) • x)).1 j ∈ _
  by_cases h : j = 2 * N - 1
  · subst h
    rw [cZeroPut_same]
    exact smul_mem_smul_set hx
  · rw [cZeroPut_other h]
    exact zero_mem_coverFactor j

theorem dist_coverFibre (N : ℕ) (x y : ExampleX) :
    dist (coverFibre N x) (coverFibre N y) = (1 / 2) ^ (2 * N - 1 + 1) * dist x y := by
  rw [dist_eq_norm, WithLp.prod_norm_eq_of_L1]
  change ‖cZeroUnit N - cZeroUnit N‖ + ‖cZeroPut _ _ - cZeroPut _ _‖ = _
  rw [sub_self, norm_zero, zero_add, ← map_sub, norm_cZeroPut, ← dist_eq_norm]
  exact dist_smul_nonneg (by positivity) x y

theorem continuous_coverFibre (N : ℕ) : Continuous (coverFibre N) :=
  (LipschitzWith.of_dist_le_mul (K := (1 / 2) ^ (2 * N - 1 + 1)) fun x y => by
    rw [dist_coverFibre]; simp).continuous

/-- Rzut na składową w_j. -/
def coverCoord (j : ℕ) : CoverSpace → ExampleX := fun x => x.snd.1 j

theorem dist_coverCoord_le (j : ℕ) (x y : CoverSpace) :
    dist (coverCoord j x) (coverCoord j y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, WithLp.prod_norm_eq_of_L1]
  exact (cZeroSum_norm_coord_le (x.snd - y.snd) j).trans (le_add_of_nonneg_left (norm_nonneg _))

/-- Żadna część z potęgą Tᵏ, k ≤ N, nie zawiera kopii zbioru H we włóknie
nad e_{N+1} (wiersze 608–610). -/
theorem not_mapsTo_coverFibre {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {B : Set Y} (hw : WeaklyCompact B) (hc : Convex ℝ B)
    (hs : HasNormalStructureStar B) {A : Set CoverSpace} {N m : ℕ} {d : ℕ+} (hd : (d : ℕ) ≤ N)
    {W : CoverSpace → Fin m → Y} {L : (Fin m → Y) → CoverSpace}
    (hW : LipschitzOnWith 1 W A) (hWB : MapsTo W A (univ.pi fun _ => B))
    (hL : LipschitzOnWith 1 L (univ.pi fun _ => B)) (ha : IsAffineOn (univ.pi fun _ => B) L)
    (he : EqOn coverMap^[d] (L ∘ W) A) (c : ExampleX) {k : ℝ} (hk : 0 < k) :
    ¬ MapsTo (fun x => coverFibre N (AffineMap.homothety c k x)) exampleHX A := by
  intro hm
  let r : ℝ := (1 / 2) ^ (2 * N - 1 + 1)
  have hr : 0 < r := by positivity
  let ρ : ℝ := r * k
  have hρ : 0 < ρ := mul_pos hr hk
  let q (x : ExampleX) : CoverSpace := coverFibre N (AffineMap.homothety c k x)
  let b : ExampleX := (r * (1 - k)) • c
  have hq (x y : ExampleX) : dist (q x) (q y) = ρ * dist x y := by
    change dist (coverFibre N _) (coverFibre N _) = _
    rw [dist_coverFibre, AffineMap.homothety_eq_lineMap, AffineMap.homothety_eq_lineMap,
      AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, dist_add_left, dist_smul₀,
      Real.norm_of_nonneg hk.le, mul_assoc]
  have hqb (x : ExampleX) : coverCoord (2 * N - 1) (q x) = b + ρ • x := by
    change (cZeroPut (E := fun _ : ℕ => ExampleX) (2 * N - 1) (r • AffineMap.homothety c k x)).1 _ = _
    rw [cZeroPut_same, AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module, smul_add,
      smul_smul, smul_smul]
  have hB {z : Fin m → Y} (hz : z ∈ univ.pi fun _ => ρ⁻¹ • B) : ρ • z ∈ univ.pi fun _ => B :=
    fun i hi => (mem_inv_smul_set_iff₀ hρ.ne' _ _).mp (hz i hi)
  have hwB : WeaklyCompact (ρ⁻¹ • B) :=
    weaklyCompact_linear_image hw (ρ⁻¹ • ContinuousLinearMap.id ℝ Y)
  refine not_exists_exampleHX_factorization (ι := Fin m) hwB (hc.smul ρ⁻¹)
    (hs.smul (inv_pos.mpr hρ))
    ⟨fun x => ρ⁻¹ • W (q x), fun z => ρ⁻¹ • (coverCoord (2 * N - 1) (L (ρ • z)) - b),
      ?_, ?_, ?_, ?_, ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have h := hW.dist_le_mul _ (hm hx) _ (hm hy)
    rw [NNReal.coe_one, one_mul] at h ⊢
    rw [dist_smul₀, Real.norm_of_nonneg (inv_pos.mpr hρ).le, inv_mul_le_iff₀ hρ, ← hq]
    exact h
  · exact fun x hx i hi => smul_mem_smul_set (hWB (hm hx) i hi)
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have h := hL.dist_le_mul _ (hB hx) _ (hB hy)
    rw [NNReal.coe_one, one_mul] at h ⊢
    refine (dist_smul_nonneg (Y := ExampleX) (inv_pos.mpr hρ).le _ _).trans_le ?_
    rw [inv_mul_le_iff₀ hρ, dist_sub_right]
    refine ((dist_coverCoord_le _ _ _).trans h).trans_eq ?_
    rw [dist_smul₀, Real.norm_of_nonneg hρ.le]
  · intro x hx y hy s t h1 h2 h3
    have h := ha _ (hB hx) _ (hB hy) s t h1 h2 h3
    have h4 : ρ • (s • x + t • y) = s • ρ • x + t • ρ • y := by module
    have h5 (u v : CoverSpace) : coverCoord (2 * N - 1) (s • u + t • v) =
        s • coverCoord (2 * N - 1) u + t • coverCoord (2 * N - 1) v := rfl
    have h6 : b = s • b + t • b := by rw [← add_smul, h3, one_smul]
    simp only [h4, h, h5]
    nth_rw 1 [h6]
    module
  · intro x hx
    have h : coverCoord (2 * N - 1) (coverMap^[d] (q x)) = coverCoord (2 * N - 1) (q x) :=
      coverMap_iterate_snd hd rfl
    change ρ⁻¹ • (coverCoord (2 * N - 1) (L (ρ • ρ⁻¹ • W (q x))) - b) = x
    rw [smul_inv_smul₀ hρ.ne']
    have h1 : L (W (q x)) = coverMap^[d] (q x) := (he (hm hx)).symm
    rw [h1, h, hqb, add_sub_cancel_left, inv_smul_smul₀ hρ.ne']

/-- Zbiór C nie ma skończonego pokrycia częściami z rozkładem jak w twierdzeniu 4.3
(wiersze 606–610). Zbiór B może zależeć od części. -/
theorem not_exists_finite_cover {ι : Type} [Finite ι] {Y : ι → Type}
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {B : ∀ i, Set (Y i)} (hw : ∀ i, WeaklyCompact (B i)) (hc : ∀ i, Convex ℝ (B i))
    (hs : ∀ i, HasNormalStructureStar (B i)) :
    ¬ ∃ A : ι → Set CoverSpace, coverSet = ⋃ i, A i ∧
      ∀ i, FactorsThroughPower coverAction (A i) (B i) := by
  rintro ⟨A, hA, hf⟩
  have hcl (i : ι) := (hf i).closure weaklyCompact_coverSet.isClosed
    ((subset_iUnion A i).trans hA.symm.subset) (hw i)
  choose d m _ W L hW hWB hL ha he using hcl
  obtain ⟨N, hN⟩ := (finite_range fun i => ((d i).toAdd : ℕ)).bddAbove
  obtain ⟨i, c, k, hk, -, hm⟩ := baire_homothety ⟨0, zero_mem_nullSimplex _⟩
    weaklyCompact_exampleHX (convex_nullSimplex _) (fun i => coverFibre N ⁻¹' A i) (by
      intro x hx
      simpa using hA.subset (coverFibre_mem N hx))
  exact not_mapsTo_coverFibre (hw i) (hc i) (hs i) (hN (mem_range_self i)) (hW i) (hWB i)
    (hL i) (ha i) (he i) c hk fun x hx => (continuous_coverFibre N).closure_preimage_subset _ (hm hx).2

end Publication9.Revision20261222
