module

public import Publication9.Revision20261222.PowerAction

/-! Zbiór C i odwzorowanie T z przykładu 4.11 w Main-2026-12-27.tex, wiersze 589–600,
dla dowolnego słabo zwartego wypukłego K₀ ⊆ E zawierającego zero i zawartego w kuli
jednostkowej. Współrzędne j ≥ 1 z tekstu mają tu numery od zera, więc 2^{-j} to 2^{-(j+1)}. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty Pointwise
namespace Publication9.Revision20261222

/-- Słabo zwarty wypukły zbiór zawierający zero i zawarty w kuli jednostkowej. -/
structure UnitSet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) : Prop where
  zero_mem : (0 : E) ∈ K
  norm_le : ∀ x ∈ K, ‖x‖ ≤ 1
  weaklyCompact : WeaklyCompact K
  convex : Convex ℝ K

namespace ParamCover

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- Przestrzeń c₀ ⊕₁ c₀(E). -/
abbrev Space (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  WithLp 1 (C₀(ℕ, ℝ) × CZeroSum fun _ : ℕ => E)

/-- Iloczyn ∏ 2^{-j}K₀ w c₀(E). -/
def box (K : Set E) : Set (CZeroSum fun _ : ℕ => E) :=
  cZeroBox fun j => (1 / 2 : ℝ) ^ (j + 1) • K

/-- C = H × ∏ 2^{-j}K₀ (wiersz 590). -/
def carrier (K : Set E) : Set (Space E) := {x | x.fst ∈ exampleHZero ∧ x.snd ∈ box K}

theorem norm_le_of_mem_factor (hK : UnitSet K) (j : ℕ) {x : E}
    (hx : x ∈ (1 / 2 : ℝ) ^ (j + 1) • K) : ‖x‖ ≤ (1 / 2) ^ (j + 1) := by
  obtain ⟨y, hy, rfl⟩ := hx
  change ‖(1 / 2 : ℝ) ^ (j + 1) • y‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (hK.norm_le y hy)

theorem weaklyCompact_box (hK : UnitSet K) : WeaklyCompact (box K) := by
  refine weaklyCompact_cZeroBox (r := fun j => (1 / 2) ^ (j + 1)) (fun j => ?_) ?_
    fun j x hx => norm_le_of_mem_factor hK j hx
  · exact weaklyCompact_linear_image hK.weaklyCompact
      ((1 / 2 : ℝ) ^ (j + 1) • ContinuousLinearMap.id ℝ E)
  · rw [Nat.cofinite_eq_atTop]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)

theorem convex_carrier (hK : UnitSet K) : Convex ℝ (carrier K) := fun _ hx _ hy _ _ hs ht hst =>
  ⟨convex_nullSimplex _ hx.1 hy.1 hs ht hst,
    convex_cZeroBox (fun _ => hK.convex.smul _) hx.2 hy.2 hs ht hst⟩

/-- C jest słabo zwarty (wiersz 591). -/
theorem weaklyCompact_carrier (hK : UnitSet K) : WeaklyCompact (carrier K) := by
  have h := weaklyCompact_linear_image
    (weaklyCompact_prod weaklyCompact_exampleHZero (weaklyCompact_box hK))
    (WithLp.prodContinuousLinearEquiv 1 ℝ C₀(ℕ, ℝ)
      (CZeroSum fun _ : ℕ => E)).symm.toContinuousLinearMap
  convert h using 1
  ext x
  exact ⟨fun hx => ⟨(x.fst, x.snd), hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩

theorem zero_mem_factor (hK : UnitSet K) (j : ℕ) : (0 : E) ∈ (1 / 2 : ℝ) ^ (j + 1) • K :=
  ⟨0, hK.zero_mem, smul_zero _⟩

theorem zero_mem_carrier (hK : UnitSet K) : 0 ∈ carrier K :=
  ⟨zero_mem_nullSimplex _, zero_mem_factor hK⟩

/-- Rodzina (min{1, 2ʲt} wⱼ)ⱼ. -/
def damp (t : ℝ) (w : CZeroSum fun _ : ℕ => E) : CZeroSum fun _ : ℕ => E :=
  cZeroMk (fun j => dampFactor t j • w.1 j) (fun j => ‖w.1 j‖) w.2 fun j => by
    rw [norm_smul, Real.norm_of_nonneg (dampFactor_mem t j).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (dampFactor_mem t j).2

theorem damp_apply (t : ℝ) (w : CZeroSum fun _ : ℕ => E) (j : ℕ) :
    (damp t w).1 j = dampFactor t j • w.1 j := rfl

theorem damp_zero_left (w : CZeroSum fun _ : ℕ => E) : damp 0 w = 0 := by
  refine Subtype.ext (lp.ext (funext fun j => ?_))
  rw [damp_apply]
  change dampFactor 0 j • w.1 j = 0
  simp [dampFactor]

theorem damp_mem (hK : UnitSet K) {t : ℝ} {w : CZeroSum fun _ : ℕ => E} (hw : w ∈ box K) :
    damp t w ∈ box K := fun j =>
  (hK.convex.smul _).smul_mem_of_zero_mem (zero_mem_factor hK j) (hw j) (dampFactor_mem t j)

/-- Zmiana drugiej składowej (wiersz 597). -/
theorem norm_damp_sub_le (hK : UnitSet K) (s t : ℝ) (w : CZeroSum fun _ : ℕ => E)
    {w' : CZeroSum fun _ : ℕ => E} (hw' : w' ∈ box K) :
    ‖damp s w - damp t w'‖ ≤ ‖w - w'‖ + |s - t| := by
  refine (cZeroSum_norm_le_iff (by positivity)).mpr fun j => ?_
  change ‖dampFactor s j • w.1 j - dampFactor t j • w'.1 j‖ ≤ _
  have h : dampFactor s j • w.1 j - dampFactor t j • w'.1 j =
      dampFactor s j • (w.1 j - w'.1 j) + (dampFactor s j - dampFactor t j) • w'.1 j := by
    module
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (dampFactor_mem s j).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (dampFactor_mem s j).2).trans
      (cZeroSum_norm_coord_le (w - w') j)
  · rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ 2 ^ (j + 1) * |s - t| * (1 / 2) ^ (j + 1) :=
          mul_le_mul (dampFactor_sub_le s t j) (norm_le_of_mem_factor hK j (hw' j))
            (norm_nonneg _) (by positivity)
      _ = |s - t| := by
          rw [mul_right_comm, ← mul_pow]
          norm_num

/-- Odwzorowanie T(v, w) = (G(v), (min{1, 2ʲ‖G(v)‖} wⱼ)ⱼ) (wiersze 593–596). -/
def map (x : Space E) : Space E :=
  WithLp.toLp 1 (shiftMap x.fst, damp ‖shiftMap x.fst‖ x.snd)

theorem map_mapsTo (hK : UnitSet K) : MapsTo map (carrier K) (carrier K) := fun _ hx =>
  ⟨shiftMap_mem_exampleHZero (norm_le_one_of_mem_nullSimplex (fun n => (norm_cZeroUnit n).le) hx.1),
    damp_mem hK hx.2⟩

/-- T jest nieoddalające (wiersz 597). -/
theorem map_nonexpansive (hK : UnitSet K) : IsNonexpansiveOn (carrier K) map := by
  intro x _ y hy
  rw [WithLp.prod_norm_eq_of_L1, WithLp.prod_norm_eq_of_L1]
  change ‖shiftMap x.fst - shiftMap y.fst‖ +
    ‖damp ‖shiftMap x.fst‖ x.snd - damp ‖shiftMap y.fst‖ y.snd‖ ≤
      ‖x.fst - y.fst‖ + ‖x.snd - y.snd‖
  have h1 := norm_shiftMap_sub_le x.fst y.fst
  have h2 := norm_damp_sub_le hK ‖shiftMap x.fst‖ ‖shiftMap y.fst‖ x.snd hy.2
  have h3 := abs_norm_sub_norm_le (shiftMap x.fst) (shiftMap y.fst)
  linarith

theorem map_iterate_fst (n : ℕ) (x : Space E) : (map^[n] x).fst = shiftMap^[n] x.fst := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

/-- Każda orbita T trafia w zero po dodatniej liczbie kroków (wiersz 598). -/
theorem exists_map_iterate_eq_zero (x : Space E) : ∃ n : ℕ+, map^[n] x = 0 := by
  obtain ⟨n, hn⟩ := exists_shiftMap_iterate_eq_zero x.fst
  refine ⟨n.succPNat, ?_⟩
  rw [Nat.succPNat_coe, Nat.succ_eq_add_one, Function.iterate_succ_apply']
  have h : shiftMap (map^[n] x).fst = 0 := by
    rw [map_iterate_fst, hn, shiftMap_zero]
  change WithLp.toLp 1 (shiftMap _, damp ‖shiftMap _‖ _) = _
  rw [h, norm_zero, damp_zero_left]
  rfl

/-- Półgrupa dodatnich potęg T (wiersz 592). -/
def action (hK : UnitSet K) : NonexpansiveAction (Multiplicative ℕ+) (carrier K) :=
  powerAction (map_nonexpansive hK) (map_mapsTo hK)

/-- Część (Tⁿ)⁻¹({0}) pokrycia zbioru C. -/
def part (K : Set E) (n : ℕ+) : Set (Space E) := {x ∈ carrier K | map^[n] x = 0}

/-- C = ⋃ₙ (Tⁿ)⁻¹({0}) (wiersz 598). -/
theorem carrier_eq_iUnion : carrier K = ⋃ n, part K n := by
  ext x
  rw [mem_iUnion]
  refine ⟨fun hx => ?_, fun ⟨_, hx⟩ => hx.1⟩
  obtain ⟨n, hn⟩ := exists_map_iterate_eq_zero x
  exact ⟨n, hx, hn⟩

/-- Każda część pokrycia ma rozkład z twierdzenia 4.3 z d = Tⁿ, m = 1 i B₁ = {0} (wiersz 599). -/
theorem part_factorsThroughProduct (hK : UnitSet K) (n : ℕ+) :
    FactorsThroughProduct (action hK) (part K n) (fun _ : Fin 1 => ({0} : Set ℝ)) := by
  refine ⟨Multiplicative.ofAdd n, fun _ => 0, fun _ => 0,
    LipschitzWith.const' _ |>.lipschitzOnWith, fun _ _ _ _ => rfl,
    LipschitzWith.const' _ |>.lipschitzOnWith, ?_, fun x hx => hx.2⟩
  intro x _ y _ s t _ _ _
  simp

end ParamCover

end Publication9.Revision20261222
