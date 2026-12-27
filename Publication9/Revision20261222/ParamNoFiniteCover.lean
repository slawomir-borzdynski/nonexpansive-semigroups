module

public import Publication9.Revision20261222.ParamCover
public import Publication9.Revision20261222.ProductCover

/-! Brak skończonego pokrycia w przykładzie 4.11 (Main-2026-12-27.tex, wiersze 601–608)
dla K₀ z nieoddalającym odwzorowaniem bez punktu stałego. Każda część pokrycia może mieć
własne czynniki. Punkt e_{N+1} z tekstu to `cZeroUnit N`, a składowa w_{2N} ma numer 2N − 1. -/

@[expose] public section
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty Pointwise
namespace Publication9.Revision20261222
namespace ParamCover

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- Potęgi Tᵏ z k ≤ N zachowują składową w_{2N} nad punktem e_{N+1} (wiersz 602). -/
theorem map_iterate_snd {N k : ℕ} (hk : k ≤ N) {x : Space E} (hx : x.fst = cZeroUnit N) :
    (map^[k] x).snd.1 (2 * N - 1) = x.snd.1 (2 * N - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : shiftMap (map^[k] x).fst = (1 / 4 ^ (k + 1) : ℝ) • cZeroUnit (N - (k + 1)) := by
      have h := shiftMap_iterate_unit zero_le_one (N - (k + 1)) (k + 1)
      rw [Nat.sub_add_cancel hk, one_smul, Function.iterate_succ_apply'] at h
      rw [map_iterate_fst, hx, h]
    rw [Function.iterate_succ_apply']
    change dampFactor ‖shiftMap (map^[k] x).fst‖ (2 * N - 1) •
      (map^[k] x).snd.1 (2 * N - 1) = _
    rw [ih (by omega), h1, norm_smul, norm_cZeroUnit, mul_one]
    have h2 : dampFactor ‖(1 / 4 ^ (k + 1) : ℝ)‖ (2 * N - 1) = 1 := by
      refine min_eq_left ?_
      rw [abs_norm, Real.norm_of_nonneg (by positivity), mul_one_div, one_le_div (by positivity),
        Nat.sub_add_cancel (by omega), pow_mul]
      norm_num
      exact pow_le_pow_right₀ (by norm_num) hk
    rw [h2, one_smul]

/-- Włókno {e_{N+1}} × 2^{-2N}K₀ w C, sparametryzowane przez K₀. -/
def fibre (N : ℕ) (x : E) : Space E :=
  WithLp.toLp 1 (cZeroUnit N, cZeroPut (2 * N - 1) ((1 / 2 : ℝ) ^ (2 * N - 1 + 1) • x))

theorem fibre_mem (hK : UnitSet K) (N : ℕ) {x : E} (hx : x ∈ K) : fibre N x ∈ carrier K := by
  refine ⟨mem_nullSimplex_self _ _, fun j => ?_⟩
  change (cZeroPut (E := fun _ : ℕ => E) (2 * N - 1)
    ((1 / 2 : ℝ) ^ (2 * N - 1 + 1) • x)).1 j ∈ _
  by_cases h : j = 2 * N - 1
  · subst h
    rw [cZeroPut_same]
    exact smul_mem_smul_set hx
  · rw [cZeroPut_other h]
    exact zero_mem_factor hK j

theorem dist_fibre (N : ℕ) (x y : E) :
    dist (fibre N x) (fibre N y) = (1 / 2) ^ (2 * N - 1 + 1) * dist x y := by
  rw [dist_eq_norm, WithLp.prod_norm_eq_of_L1]
  change ‖cZeroUnit N - cZeroUnit N‖ + ‖cZeroPut _ _ - cZeroPut _ _‖ = _
  rw [sub_self, norm_zero, zero_add, ← map_sub, norm_cZeroPut, ← dist_eq_norm]
  exact dist_smul_nonneg (by positivity) x y

theorem continuous_fibre (N : ℕ) : Continuous (fibre (E := E) N) :=
  (LipschitzWith.of_dist_le_mul (K := (1 / 2) ^ (2 * N - 1 + 1)) fun x y => by
    rw [dist_fibre]; simp).continuous

/-- Rzut na składową w_j. -/
def coord (j : ℕ) : Space E → E := fun x => x.snd.1 j

theorem dist_coord_le (j : ℕ) (x y : Space E) : dist (coord j x) (coord j y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, WithLp.prod_norm_eq_of_L1]
  exact (cZeroSum_norm_coord_le (x.snd - y.snd) j).trans (le_add_of_nonneg_left (norm_nonneg _))

variable [CompleteSpace E] {f : E → E}

/-- Żadna część z potęgą Tᵏ, k ≤ N, nie zawiera kopii zbioru K₀ we włóknie nad e_{N+1}
(wiersze 603–607). Rozkład takiej kopii dawałby rozkład włączenia K₀ ⊆ E, a z nim punkt
stały odwzorowania f. -/
theorem not_mapsTo_fibre (h : FixedPointFree K f) {Y : Type} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {B : Set Y} (hw : WeaklyCompact B) (hc : Convex ℝ B)
    (hs : HasNormalStructureStar B) {A : Set (Space E)} {N m : ℕ} (hm0 : 0 < m) {d : ℕ+}
    (hd : (d : ℕ) ≤ N) {W : Space E → Fin m → Y} {L : (Fin m → Y) → Space E}
    (hW : LipschitzOnWith 1 W A) (hWB : MapsTo W A (univ.pi fun _ => B))
    (hL : LipschitzOnWith 1 L (univ.pi fun _ => B)) (ha : IsAffineOn (univ.pi fun _ => B) L)
    (he : EqOn map^[d] (L ∘ W) A) (c : E) {k : ℝ} (hk : 0 < k) :
    ¬ MapsTo (fun x => fibre N (AffineMap.homothety c k x)) K A := by
  intro hm
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  let r : ℝ := (1 / 2) ^ (2 * N - 1 + 1)
  have hr : 0 < r := by positivity
  let ρ : ℝ := r * k
  have hρ : 0 < ρ := mul_pos hr hk
  let q (x : E) : Space E := fibre N (AffineMap.homothety c k x)
  let b : E := (r * (1 - k)) • c
  have hq (x y : E) : dist (q x) (q y) = ρ * dist x y := by
    change dist (fibre N _) (fibre N _) = _
    rw [dist_fibre, AffineMap.homothety_eq_lineMap, AffineMap.homothety_eq_lineMap,
      AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, dist_add_left, dist_smul₀,
      Real.norm_of_nonneg hk.le, mul_assoc]
  have hqb (x : E) : coord (2 * N - 1) (q x) = b + ρ • x := by
    change (cZeroPut (E := fun _ : ℕ => E) (2 * N - 1) (r • AffineMap.homothety c k x)).1 _ = _
    rw [cZeroPut_same, AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module, smul_add,
      smul_smul, smul_smul]
  have hB {z : Fin m → Y} (hz : z ∈ univ.pi fun _ => ρ⁻¹ • B) : ρ • z ∈ univ.pi fun _ => B :=
    fun i hi => (mem_inv_smul_set_iff₀ hρ.ne' _ _).mp (hz i hi)
  have hwB : WeaklyCompact (ρ⁻¹ • B) :=
    weaklyCompact_linear_image hw (ρ⁻¹ • ContinuousLinearMap.id ℝ Y)
  refine h.not_exists_factorization (κ := Fin m) (Y := fun _ => Y) (fun _ => hwB)
    (fun _ => hc.smul ρ⁻¹) (fun _ => hs.smul (inv_pos.mpr hρ))
    ⟨fun x => ρ⁻¹ • W (q x), fun z => ρ⁻¹ • (coord (2 * N - 1) (L (ρ • z)) - b),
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
    refine (dist_smul_nonneg (Y := E) (inv_pos.mpr hρ).le _ _).trans_le ?_
    rw [inv_mul_le_iff₀ hρ, dist_sub_right]
    refine ((dist_coord_le _ _ _).trans h).trans_eq ?_
    rw [dist_smul₀, Real.norm_of_nonneg hρ.le]
  · intro x hx y hy s t h1 h2 h3
    have h := ha _ (hB hx) _ (hB hy) s t h1 h2 h3
    have h4 : ρ • (s • x + t • y) = s • ρ • x + t • ρ • y := by module
    have h5 (u v : Space E) : coord (2 * N - 1) (s • u + t • v) =
        s • coord (2 * N - 1) u + t • coord (2 * N - 1) v := rfl
    have h6 : b = s • b + t • b := by rw [← add_smul, h3, one_smul]
    simp only [h4, h, h5]
    nth_rw 1 [h6]
    module
  · intro x hx
    have h : coord (2 * N - 1) (map^[d] (q x)) = coord (2 * N - 1) (q x) :=
      map_iterate_snd hd rfl
    change ρ⁻¹ • (coord (2 * N - 1) (L (ρ • ρ⁻¹ • W (q x))) - b) = x
    rw [smul_inv_smul₀ hρ.ne']
    have h1 : L (W (q x)) = map^[d] (q x) := (he (hm hx)).symm
    rw [h1, h, hqb, add_sub_cancel_left, inv_smul_smul₀ hρ.ne']

/-- Zbiór C nie ma skończonego pokrycia jak w twierdzeniu 4.3 (wiersze 601–608).
Każda część może mieć własne czynniki B₁, …, B_m. -/
theorem not_exists_finite_cover (hK : UnitSet K) (h : FixedPointFree K f) {ι : Type} [Finite ι]
    {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)] {Y : ∀ i, κ i → Type}
    [∀ i j, NormedAddCommGroup (Y i j)] [∀ i j, NormedSpace ℝ (Y i j)]
    [∀ i j, CompleteSpace (Y i j)] {B : ∀ i j, Set (Y i j)}
    (hw : ∀ i j, WeaklyCompact (B i j)) (hc : ∀ i j, Convex ℝ (B i j))
    (hs : ∀ i j, HasNormalStructureStar (B i j)) :
    ¬ ∃ A : ι → Set (Space E), carrier K = ⋃ i, A i ∧
      ∀ i, FactorsThroughProduct (action hK) (A i) (B i) := by
  rintro ⟨A, hA, hf⟩
  have hwB (i : ι) := weaklyCompact_ltwoBox (hw i)
  have hcl (i : ι) := (hf i).power.closure (weaklyCompact_carrier hK).isClosed
    ((subset_iUnion A i).trans hA.symm.subset) (hwB i)
  choose d m hm0 W L hW hWB hL ha he using hcl
  obtain ⟨N, hN⟩ := (finite_range fun i => ((d i).toAdd : ℕ)).bddAbove
  obtain ⟨i, c, k, hk, -, hm⟩ := baire_homothety h.nonempty h.weaklyCompact h.convex
    (fun i => fibre N ⁻¹' A i) (by
      intro x hx
      simpa using hA.subset (fibre_mem hK N hx))
  exact not_mapsTo_fibre h (hwB i) (convex_ltwoBox (hc i))
    (hasNormalStructureStar_ltwoBox (hw i) (hc i) (hs i)) (hm0 i) (hN (mem_range_self i))
    (hW i) (hWB i) (hL i) (ha i) (he i) c hk
    fun x hx => (continuous_fibre N).closure_preimage_subset _ (hm hx).2

end ParamCover

/-- Przykład 4.11 w całości, dla dowolnej przestrzeni Banacha E zawierającej niepusty słabo
zwarty zbiór wypukły K₀ z nieoddalającym odwzorowaniem f bez punktu stałego. Po przesunięciu
i przeskalowaniu K₀ do K zbiór C ⊆ c₀ ⊕₁ c₀(E) ma przeliczalne pokrycie jak w twierdzeniu 4.3
z jednym czynnikiem {0}, ale nie ma żadnego pokrycia skończonego. -/
theorem example_cover_of_fixedPointFree {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K₀ : Set E} {f : E → E} (h : FixedPointFree K₀ f) :
    LeftReversible (Multiplicative ℕ+) ∧ ∃ (x₀ : E) (c : ℝ), x₀ ∈ K₀ ∧ 0 < c ∧
      ∃ hK : UnitSet ((fun x => c • (x - x₀)) '' K₀),
        WeaklyCompact (ParamCover.carrier ((fun x => c • (x - x₀)) '' K₀)) ∧
        Convex ℝ (ParamCover.carrier ((fun x => c • (x - x₀)) '' K₀)) ∧
        (∃ A : ℕ+ → Set (ParamCover.Space E),
          ParamCover.carrier ((fun x => c • (x - x₀)) '' K₀) = ⋃ n, A n ∧
          ∀ n, FactorsThroughProduct (ParamCover.action hK) (A n)
            (fun _ : Fin 1 => ({0} : Set ℝ))) ∧
        ∀ {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
          {Y : ∀ i, κ i → Type} [∀ i j, NormedAddCommGroup (Y i j)]
          [∀ i j, NormedSpace ℝ (Y i j)] [∀ i j, CompleteSpace (Y i j)]
          {B : ∀ i j, Set (Y i j)}, (∀ i j, WeaklyCompact (B i j)) → (∀ i j, Convex ℝ (B i j)) →
          (∀ i j, HasNormalStructureStar (B i j)) →
          ¬ ∃ A : ι → Set (ParamCover.Space E),
            ParamCover.carrier ((fun x => c • (x - x₀)) '' K₀) = ⋃ i, A i ∧
            ∀ i, FactorsThroughProduct (ParamCover.action hK) (A i) (B i) := by
  obtain ⟨x₀, c, hx₀, hc, hn, h0, hf⟩ := h.exists_normalized
  have hK : UnitSet ((fun x => c • (x - x₀)) '' K₀) := ⟨h0, hn, hf.weaklyCompact, hf.convex⟩
  exact ⟨leftReversible_coverAction, x₀, c, hx₀, hc, hK, ParamCover.weaklyCompact_carrier hK,
    ParamCover.convex_carrier hK, ⟨ParamCover.part _, ParamCover.carrier_eq_iUnion,
      ParamCover.part_factorsThroughProduct hK⟩,
    fun hw hcv hs => ParamCover.not_exists_finite_cover hK hf hw hcv hs⟩

end Publication9.Revision20261222
