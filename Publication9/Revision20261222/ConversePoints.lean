module

public import Publication9.Revision20261222.FlatSegment
public import Publication9.Revision20261222.ExampleSum

/-! Punkty zbioru A z kierunku odwrotnego propozycji 4.12 (Main-2026-12-27.tex, wiersze
628–640) i ich odległości (wiersze 653–659).

Wszystkie składniki to jedna przestrzeń F = ℓ_∞ ⊕₁ L. Zawiera ona c ⊕ 0 dla b_i ≤ 0 oraz
c₀ ⊕₁ L dla b_i > 0. Z oznaczeniami b⁺ = max{b, 0} i b⁻ = max{−b, 0} oba przypadki z tekstu
zapisuje jeden wzór: x = (b⁻t·1 + (a − 2b⁻t)y, b⁺w), t = τ(w).
W miejsce L₁[0,1] wchodzi dowolna para (L, τ) ze zbiorem K jak w `ConeBase`. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty BoundedContinuousFunction Pointwise
namespace Publication9.Revision20261222

/-- Zbiór K ⊆ L i funkcjonał τ z wierszy 628–629: K jest zwarty w normie i wypukły, zawiera
zero, rozpina gęstą podprzestrzeń, a norma na K jest równa τ i nie przekracza 1/2. -/
structure ConeBase {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] (τ : L →L[ℝ] ℝ)
    (K : Set L) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  zero_mem : (0 : L) ∈ K
  norm_eq : ∀ w ∈ K, ‖w‖ = τ w
  le_half : ∀ w ∈ K, τ w ≤ 1 / 2
  dense : (Submodule.span ℝ K).topologicalClosure = ⊤

namespace AbsoluteConverse

variable {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- Wspólna przestrzeń składników F = ℓ_∞ ⊕₁ L. -/
def Factor (L : Type) : Type := WithLp 1 ((ℕ →ᵇ ℝ) × L)

instance : NormedAddCommGroup (Factor L) :=
  inferInstanceAs (NormedAddCommGroup (WithLp 1 ((ℕ →ᵇ ℝ) × L)))
instance : NormedSpace ℝ (Factor L) :=
  inferInstanceAs (NormedSpace ℝ (WithLp 1 ((ℕ →ᵇ ℝ) × L)))
instance [CompleteSpace L] : CompleteSpace (Factor L) :=
  inferInstanceAs (CompleteSpace (WithLp 1 ((ℕ →ᵇ ℝ) × L)))

/-- Włożenie izometryczne c₀ ⊆ ℓ_∞. -/
def cZeroIncl : C₀(ℕ, ℝ) →ₗᵢ[ℝ] (ℕ →ᵇ ℝ) where
  toFun y := y.toBCF
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

theorem cZeroIncl_apply (y : C₀(ℕ, ℝ)) (n : ℕ) : cZeroIncl y n = y n := rfl

/-- Para (u, v) w F. -/
def pair (u : ℕ →ᵇ ℝ) (v : L) : Factor L := WithLp.toLp 1 (u, v)

omit [NormedSpace ℝ L] in
theorem norm_pair (u : ℕ →ᵇ ℝ) (v : L) : ‖pair u v‖ = ‖u‖ + ‖v‖ :=
  WithLp.prod_norm_eq_of_L1 (WithLp.toLp 1 (u, v))

omit [NormedSpace ℝ L] in
theorem pair_add (u u' : ℕ →ᵇ ℝ) (v v' : L) : pair u v + pair u' v' = pair (u + u') (v + v') :=
  rfl

omit [NormedSpace ℝ L] in
theorem pair_sub (u u' : ℕ →ᵇ ℝ) (v v' : L) : pair u v - pair u' v' = pair (u - u') (v - v') :=
  rfl

theorem smul_pair (c : ℝ) (u : ℕ →ᵇ ℝ) (v : L) : c • pair u v = pair (c • u) (c • v) := rfl

omit [NormedSpace ℝ L] in
theorem norm_pair_sub (u u' : ℕ →ᵇ ℝ) (v v' : L) :
    ‖pair u v - pair u' v'‖ = ‖u - u'‖ + ‖v - v'‖ := by
  rw [pair_sub, norm_pair]

/-- Współrzędne punktu F. -/
def fst (x : Factor L) : ℕ →ᵇ ℝ := (WithLp.ofLp x).1

def snd (x : Factor L) : L := (WithLp.ofLp x).2

omit [NormedAddCommGroup L] [NormedSpace ℝ L] in
theorem pair_fst_snd (x : Factor L) : pair (fst x) (snd x) = x := rfl

omit [NormedSpace ℝ L] in
theorem norm_eq (x : Factor L) : ‖x‖ = ‖fst x‖ + ‖snd x‖ := norm_pair _ _

/-- Włożenia u ↦ (u, 0) i v ↦ (0, v) oraz rzuty. -/
def inl (L : Type) [NormedAddCommGroup L] [NormedSpace ℝ L] : (ℕ →ᵇ ℝ) →L[ℝ] Factor L :=
  LinearMap.mkContinuous
    { toFun := fun u => pair u 0
      map_add' := fun u u' => by rw [pair_add, add_zero]
      map_smul' := fun c u => by rw [RingHom.id_apply, smul_pair, smul_zero] } 1
    fun u => by
      change ‖pair u 0‖ ≤ _
      rw [norm_pair, norm_zero, add_zero, one_mul]

def inr (L : Type) [NormedAddCommGroup L] [NormedSpace ℝ L] : L →L[ℝ] Factor L :=
  LinearMap.mkContinuous
    { toFun := fun v => pair 0 v
      map_add' := fun v v' => by rw [pair_add, add_zero]
      map_smul' := fun c v => by rw [RingHom.id_apply, smul_pair, smul_zero] } 1
    fun v => by
      change ‖pair 0 v‖ ≤ _
      rw [norm_pair, norm_zero, zero_add, one_mul]

def fstL (L : Type) [NormedAddCommGroup L] [NormedSpace ℝ L] : Factor L →L[ℝ] (ℕ →ᵇ ℝ) :=
  LinearMap.mkContinuous { toFun := fst, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    1 fun x => by
      change ‖fst x‖ ≤ 1 * ‖x‖
      rw [norm_eq, one_mul]
      exact le_add_of_nonneg_right (norm_nonneg _)

def sndL (L : Type) [NormedAddCommGroup L] [NormedSpace ℝ L] : Factor L →L[ℝ] L :=
  LinearMap.mkContinuous { toFun := snd, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    1 fun x => by
      change ‖snd x‖ ≤ 1 * ‖x‖
      rw [norm_eq, one_mul]
      exact le_add_of_nonneg_left (norm_nonneg _)

theorem inl_apply (u : ℕ →ᵇ ℝ) : inl L u = pair u 0 := rfl

theorem inr_apply (v : L) : inr L v = pair 0 v := rfl

theorem norm_inl (u : ℕ →ᵇ ℝ) : ‖inl L u‖ = ‖u‖ := by
  rw [inl_apply, norm_pair, norm_zero, add_zero]

theorem pair_eq (u : ℕ →ᵇ ℝ) (v : L) : pair u v = inl L u + inr L v := by
  rw [inl_apply, inr_apply, pair_add, add_zero, zero_add]

/-- Pierwsza składowa βt·1 + (a − 2βt)y. -/
def level (a β t : ℝ) (y : C₀(ℕ, ℝ)) : ℕ →ᵇ ℝ :=
  (β * t) • (1 : ℕ →ᵇ ℝ) + (a - 2 * (β * t)) • cZeroIncl y

theorem level_apply (a β t : ℝ) (y : C₀(ℕ, ℝ)) (n : ℕ) :
    level a β t y n = β * t + (a - 2 * (β * t)) * y n := by
  change (β * t) * 1 + (a - 2 * (β * t)) * y n = _
  rw [mul_one]

/-- Współrzędna punktu zbioru A (wiersze 633–638). -/
def point (τ : L →L[ℝ] ℝ) (a b : ℝ) (w : L) (y : C₀(ℕ, ℝ)) : Factor L :=
  pair (level a b⁻ (τ w) y) (b⁺ • w)

variable {τ : L →L[ℝ] ℝ} {a b : ℝ} {K : Set L}

theorem negPart_le (h0 : 0 ≤ a) (h1 : 0 ≤ a + b) : b⁻ ≤ a := by
  rw [negPart_def]
  exact sup_le (by linarith) h0

theorem coeff_nonneg (h0 : 0 ≤ a) (h1 : 0 ≤ a + b) {t : ℝ} (ht : t ≤ 1 / 2) :
    0 ≤ a - 2 * (b⁻ * t) := by
  nlinarith [negPart_nonneg b, negPart_le h0 h1]

/-- ‖x − x'‖ ≤ a + b(t + t') (wiersze 653–654). -/
theorem norm_point_sub_le (hK : ConeBase τ K) (h0 : 0 ≤ a) (h1 : 0 ≤ a + b) {w w' : L}
    (hw : w ∈ K) (hw' : w' ∈ K) {y y' : C₀(ℕ, ℝ)} (hy : y ∈ exampleHZero)
    (hy' : y' ∈ exampleHZero) :
    ‖point τ a b w y - point τ a b w' y'‖ ≤ a + b * (τ w + τ w') := by
  rw [mem_exampleHZero_iff] at hy hy'
  have c1 := coeff_nonneg h0 h1 (hK.le_half w hw)
  have c2 := coeff_nonneg h0 h1 (hK.le_half w' hw')
  have e1 : ‖level a b⁻ (τ w) y - level a b⁻ (τ w') y'‖ ≤ a - b⁻ * (τ w + τ w') := by
    refine (BoundedContinuousFunction.norm_le (by nlinarith)).mpr fun n => ?_
    change |level a b⁻ (τ w) y n - level a b⁻ (τ w') y' n| ≤ _
    rw [level_apply, level_apply, abs_le]
    have h2 := mul_nonneg c1 (hy.1 n)
    have h3 := mul_nonneg c2 (hy'.1 n)
    have h4 := mul_le_of_le_one_right c1 (subWeights_le_one hy n)
    have h5 := mul_le_of_le_one_right c2 (subWeights_le_one hy' n)
    constructor <;> linarith
  have e2 : ‖b⁺ • w - b⁺ • w'‖ ≤ b⁺ * (τ w + τ w') := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (posPart_nonneg b), ← hK.norm_eq w hw,
      ← hK.norm_eq w' hw']
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (posPart_nonneg b)
  have e3 := posPart_sub_negPart b
  change ‖pair _ _ - pair _ _‖ ≤ _
  rw [norm_pair_sub]
  calc _ ≤ a - b⁻ * (τ w + τ w') + b⁺ * (τ w + τ w') := add_le_add e1 e2
    _ = a + (b⁺ - b⁻) * (τ w + τ w') := by ring
    _ = _ := by rw [e3]

/-- Oszacowanie z dołu na n-tej współrzędnej (wiersze 657–658). -/
theorem le_norm_point_sub (hK : ConeBase τ K) {w : L} (hw : w ∈ K) {y : C₀(ℕ, ℝ)}
    (hy : y ∈ exampleHZero) (n : ℕ) :
    a + τ w * b ≤ ‖point τ a b w y - point τ a b 0 (cZeroUnit n)‖ + a * y n := by
  rw [mem_exampleHZero_iff] at hy
  have h1 : |level a b⁻ (τ w) y n - level a b⁻ (τ 0) (cZeroUnit n) n| ≤
      ‖level a b⁻ (τ w) y - level a b⁻ (τ 0) (cZeroUnit n)‖ :=
    (level a b⁻ (τ w) y - level a b⁻ (τ 0) (cZeroUnit n)).norm_coe_le_norm n
  rw [level_apply, level_apply, cZeroUnit_apply, ite_eq_left rfl, map_zero, mul_zero, mul_zero,
    sub_zero, mul_one, zero_add] at h1
  have h2 : ‖b⁺ • w - b⁺ • (0 : L)‖ = b⁺ * τ w := by
    rw [smul_zero, sub_zero, norm_smul, Real.norm_of_nonneg (posPart_nonneg b), hK.norm_eq w hw]
  have h3 := posPart_sub_negPart b
  have ht : 0 ≤ τ w := hK.norm_eq w hw ▸ norm_nonneg w
  have h4 : 0 ≤ b⁻ * τ w * y n := mul_nonneg (mul_nonneg (negPart_nonneg b) ht) (hy.1 n)
  have h5 := neg_abs_le (b⁻ * τ w + (a - 2 * (b⁻ * τ w)) * y n - a)
  change _ ≤ ‖pair _ _ - pair _ _‖ + _
  rw [norm_pair_sub, h2, map_zero]
  have h6 : τ w * b = b⁺ * τ w - b⁻ * τ w := by linear_combination (-(τ w)) * h3
  rw [h6]
  linarith

/-- Kombinacja wypukła dwóch punktów: rH + sH = (r + s)H i liniowość τ (wiersz 642). -/
theorem exists_point_combo (hK : ConeBase τ K) (h0 : 0 ≤ a) (h1 : 0 ≤ a + b) {w w' : L}
    (hw : w ∈ K) (hw' : w' ∈ K) {y y' : C₀(ℕ, ℝ)} (hy : y ∈ exampleHZero)
    (hy' : y' ∈ exampleHZero) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    ∃ z ∈ exampleHZero, s • point τ a b w y + t • point τ a b w' y' =
      point τ a b (s • w + t • w') z := by
  have c1 := coeff_nonneg h0 h1 (hK.le_half w hw)
  have c2 := coeff_nonneg h0 h1 (hK.le_half w' hw')
  have hH : Convex ℝ exampleHZero := convex_nullSimplex _
  have h2 : (s * (a - 2 * (b⁻ * τ w))) • y + (t * (a - 2 * (b⁻ * τ w'))) • y' ∈
      (s * (a - 2 * (b⁻ * τ w)) + t * (a - 2 * (b⁻ * τ w'))) • exampleHZero := by
    rw [hH.add_smul (mul_nonneg hs c1) (mul_nonneg ht c2)]
    exact add_mem_add (smul_mem_smul_set hy) (smul_mem_smul_set hy')
  obtain ⟨z, hz, he⟩ := h2
  refine ⟨z, hz, ?_⟩
  have h3 : s • level a b⁻ (τ w) y + t • level a b⁻ (τ w') y' =
      level a b⁻ (τ (s • w + t • w')) z := by
    ext n
    have h4 : (s * (a - 2 * (b⁻ * τ w)) + t * (a - 2 * (b⁻ * τ w'))) * z n =
        s * (a - 2 * (b⁻ * τ w)) * y n + t * (a - 2 * (b⁻ * τ w')) * y' n :=
      DFunLike.congr_fun he n
    change s * level a b⁻ (τ w) y n + t * level a b⁻ (τ w') y' n = _
    rw [level_apply, level_apply, level_apply, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
    have h5 : a - 2 * (b⁻ * (s * τ w + t * τ w')) =
        s * (a - 2 * (b⁻ * τ w)) + t * (a - 2 * (b⁻ * τ w')) := by
      linear_combination (-a) * hst
    rw [h5, h4]
    ring
  have h4 : s • b⁺ • w + t • b⁺ • w' = b⁺ • (s • w + t • w') := by module
  rw [point, point, smul_pair, smul_pair, pair_add, h3, h4]
  rfl

end AbsoluteConverse

end Publication9.Revision20261222
