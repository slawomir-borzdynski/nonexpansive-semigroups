module

public import Publication9.Revision20261222.CZeroBox
public import Publication9.Revision20261222.ExampleShift
public import Publication9.Revision20261222.ExampleXUnits
public import Publication9.Revision20261222.FactorRetraction
public import Publication9.Revision20261222.NormalRetraction
public import Publication9.Revision20261222.PairSums
public import Mathlib.Data.PNat.Basic

/-! Zbiór C i przekształcenie T z przykładu 4.11 (Main-2026-12-22.tex, wiersze 596–605).
Współrzędne j ≥ 1 z tekstu mają tu numery od zera, więc 2^{-j} to 2^{-(j+1)}. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty Pointwise
namespace Publication9.Revision20261222

/-- Przestrzeń c₀ ⊕₁ c₀(X). -/
abbrev CoverSpace := WithLp 1 (C₀(ℕ, ℝ) × CZeroSum fun _ : ℕ => ExampleX)

/-- Iloczyn ∏ 2^{-j}H w c₀(X). -/
def coverBox : Set (CZeroSum fun _ : ℕ => ExampleX) :=
  cZeroBox fun j => (1 / 2 : ℝ) ^ (j + 1) • exampleHX

/-- C = H₀ × ∏ 2^{-j}H (wiersz 596). -/
def coverSet : Set CoverSpace := {x | x.fst ∈ exampleHZero ∧ x.snd ∈ coverBox}

theorem norm_le_of_mem_coverFactor (j : ℕ) {x : ExampleX}
    (hx : x ∈ (1 / 2 : ℝ) ^ (j + 1) • exampleHX) : ‖x‖ ≤ (1 / 2) ^ (j + 1) := by
  obtain ⟨y, hy, rfl⟩ := hx
  change ‖(1 / 2 : ℝ) ^ (j + 1) • y‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity)
    (norm_le_one_of_mem_nullSimplex (fun n => (norm_exampleXUnit n).le) hy)

theorem weaklyCompact_coverBox : WeaklyCompact coverBox := by
  refine weaklyCompact_cZeroBox (r := fun j => (1 / 2) ^ (j + 1)) (fun j => ?_) ?_
    fun j x hx => norm_le_of_mem_coverFactor j hx
  · exact weaklyCompact_linear_image weaklyCompact_exampleHX
      ((1 / 2 : ℝ) ^ (j + 1) • ContinuousLinearMap.id ℝ ExampleX)
  · rw [Nat.cofinite_eq_atTop]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)

/-- C jest wypukły. -/
theorem convex_coverSet : Convex ℝ coverSet := fun _ hx _ hy _ _ hs ht hst =>
  ⟨convex_nullSimplex _ hx.1 hy.1 hs ht hst,
    convex_cZeroBox (fun _ => (convex_nullSimplex _).smul _) hx.2 hy.2 hs ht hst⟩

/-- C jest słabo zwarty (wiersz 597). -/
theorem weaklyCompact_coverSet : WeaklyCompact coverSet := by
  have h := weaklyCompact_linear_image
    (weaklyCompact_prod weaklyCompact_exampleHZero weaklyCompact_coverBox)
    (WithLp.prodContinuousLinearEquiv 1 ℝ C₀(ℕ, ℝ)
      (CZeroSum fun _ : ℕ => ExampleX)).symm.toContinuousLinearMap
  convert h using 1
  ext x
  exact ⟨fun hx => ⟨(x.fst, x.snd), hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩

theorem zero_mem_coverFactor (j : ℕ) : (0 : ExampleX) ∈ (1 / 2 : ℝ) ^ (j + 1) • exampleHX :=
  ⟨0, zero_mem_nullSimplex _, smul_zero _⟩

theorem zero_mem_coverSet : 0 ∈ coverSet := ⟨zero_mem_nullSimplex _, zero_mem_coverFactor⟩

/-- Współczynnik min{1, 2ʲt}. -/
def dampFactor (t : ℝ) (j : ℕ) : ℝ := min 1 (2 ^ (j + 1) * |t|)

theorem dampFactor_mem (t : ℝ) (j : ℕ) : dampFactor t j ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

theorem dampFactor_sub_le (s t : ℝ) (j : ℕ) :
    |dampFactor s j - dampFactor t j| ≤ 2 ^ (j + 1) * |s - t| := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (j + 1))]
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub s t) (by positivity)

/-- Rodzina (min{1, 2ʲt} wⱼ)ⱼ. -/
def damp (t : ℝ) (w : CZeroSum fun _ : ℕ => ExampleX) : CZeroSum fun _ : ℕ => ExampleX :=
  cZeroMk (fun j => dampFactor t j • w.1 j) (fun j => ‖w.1 j‖) w.2 fun j => by
    rw [norm_smul, Real.norm_of_nonneg (dampFactor_mem t j).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (dampFactor_mem t j).2

theorem damp_apply (t : ℝ) (w : CZeroSum fun _ : ℕ => ExampleX) (j : ℕ) :
    (damp t w).1 j = dampFactor t j • w.1 j := rfl

theorem damp_zero_left (w : CZeroSum fun _ : ℕ => ExampleX) : damp 0 w = 0 := by
  refine Subtype.ext (lp.ext (funext fun j => ?_))
  rw [damp_apply]
  change dampFactor 0 j • w.1 j = 0
  simp [dampFactor]

theorem damp_mem {t : ℝ} {w : CZeroSum fun _ : ℕ => ExampleX} (hw : w ∈ coverBox) :
    damp t w ∈ coverBox := fun j =>
  ((convex_nullSimplex _).smul _).smul_mem_of_zero_mem (zero_mem_coverFactor j) (hw j)
    (dampFactor_mem t j)

/-- Zmiana drugiej składowej (wiersz 603). -/
theorem norm_damp_sub_le (s t : ℝ) (w : CZeroSum fun _ : ℕ => ExampleX)
    {w' : CZeroSum fun _ : ℕ => ExampleX} (hw' : w' ∈ coverBox) :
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
          mul_le_mul (dampFactor_sub_le s t j) (norm_le_of_mem_coverFactor j (hw' j))
            (norm_nonneg _) (by positivity)
      _ = |s - t| := by
          rw [mul_right_comm, ← mul_pow]
          norm_num

/-- Przekształcenie T(v, w) = (G(v), (min{1, 2ʲ‖G(v)‖} wⱼ)ⱼ) (wiersze 599–602). -/
def coverMap (x : CoverSpace) : CoverSpace :=
  WithLp.toLp 1 (shiftMap x.fst, damp ‖shiftMap x.fst‖ x.snd)

theorem coverMap_mapsTo : MapsTo coverMap coverSet coverSet := fun _ hx =>
  ⟨shiftMap_mem_exampleHZero (norm_le_one_of_mem_nullSimplex (fun n => (norm_cZeroUnit n).le) hx.1),
    damp_mem hx.2⟩

/-- T jest nierozszerzające (wiersz 603). -/
theorem coverMap_nonexpansive : IsNonexpansiveOn coverSet coverMap := by
  intro x _ y hy
  rw [WithLp.prod_norm_eq_of_L1, WithLp.prod_norm_eq_of_L1]
  change ‖shiftMap x.fst - shiftMap y.fst‖ +
    ‖damp ‖shiftMap x.fst‖ x.snd - damp ‖shiftMap y.fst‖ y.snd‖ ≤
      ‖x.fst - y.fst‖ + ‖x.snd - y.snd‖
  have h1 := norm_shiftMap_sub_le x.fst y.fst
  have h2 := norm_damp_sub_le ‖shiftMap x.fst‖ ‖shiftMap y.fst‖ x.snd hy.2
  have h3 := abs_norm_sub_norm_le (shiftMap x.fst) (shiftMap y.fst)
  linarith

theorem coverMap_iterate_fst (n : ℕ) (x : CoverSpace) :
    (coverMap^[n] x).fst = shiftMap^[n] x.fst := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

/-- Każda orbita T trafia w zero po dodatniej liczbie kroków (wiersz 604). -/
theorem exists_coverMap_iterate_eq_zero (x : CoverSpace) :
    ∃ n : ℕ+, coverMap^[n] x = 0 := by
  obtain ⟨n, hn⟩ := exists_shiftMap_iterate_eq_zero x.fst
  refine ⟨n.succPNat, ?_⟩
  rw [Nat.succPNat_coe, Nat.succ_eq_add_one, Function.iterate_succ_apply']
  have h : shiftMap (coverMap^[n] x).fst = 0 := by
    rw [coverMap_iterate_fst, hn, shiftMap_zero]
  change WithLp.toLp 1 (shiftMap _, damp ‖shiftMap _‖ _) = _
  rw [h, norm_zero, damp_zero_left]
  rfl

/-- Półgrupa dodatnich potęg T (wiersz 598). -/
def coverAction : NonexpansiveAction (Multiplicative ℕ+) coverSet where
  map n := coverMap^[(n.toAdd : ℕ)]
  mapsTo n := coverMap_mapsTo.iterate _
  mul_apply s t x _ := by
    rw [toAdd_mul, PNat.add_coe]
    exact Function.iterate_add_apply _ _ _ x
  nonexpansive n := by
    have h (k : ℕ) : IsNonexpansiveOn coverSet coverMap^[k] := by
      induction k with
      | zero => intro x _ y _; rfl
      | succ k ih =>
        intro x hx y hy
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact (coverMap_nonexpansive _ (coverMap_mapsTo.iterate k hx) _
          (coverMap_mapsTo.iterate k hy)).trans (ih x hx y hy)
    exact h _

theorem coverAction_map (n : ℕ+) : coverAction.map (Multiplicative.ofAdd n) = coverMap^[n] := rfl

theorem leftReversible_coverAction : LeftReversible (Multiplicative ℕ+) :=
  fun a b => ⟨b, a, mul_comm a b⟩

/-- Część (Tⁿ)⁻¹({0}) pokrycia zbioru C. -/
def coverPart (n : ℕ+) : Set CoverSpace := {x ∈ coverSet | coverMap^[n] x = 0}

/-- C = ⋃ₙ (Tⁿ)⁻¹({0}) (wiersz 604). -/
theorem coverSet_eq_iUnion : coverSet = ⋃ n, coverPart n := by
  ext x
  rw [mem_iUnion]
  refine ⟨fun hx => ?_, fun ⟨_, hx⟩ => hx.1⟩
  obtain ⟨n, hn⟩ := exists_coverMap_iterate_eq_zero x
  exact ⟨n, hx, hn⟩

/-- Każda część pokrycia ma rozkład z twierdzenia 4.3 z d = Tⁿ, m = 1 i B = {0} (wiersz 605). -/
theorem coverPart_factorization (n : ℕ+) :
    ∃ (W : CoverSpace → Fin 1 → ℝ) (L : (Fin 1 → ℝ) → CoverSpace),
      LipschitzOnWith 1 W (coverPart n) ∧ MapsTo W (coverPart n) (univ.pi fun _ => {0}) ∧
      LipschitzOnWith 1 L (univ.pi fun _ => {0}) ∧ IsAffineOn (univ.pi fun _ => {0}) L ∧
      EqOn (coverAction.map (Multiplicative.ofAdd n)) (L ∘ W) (coverPart n) := by
  refine ⟨fun _ => 0, fun _ => 0, LipschitzWith.const' _ |>.lipschitzOnWith, fun _ _ _ _ => rfl,
    LipschitzWith.const' _ |>.lipschitzOnWith, ?_, fun x hx => hx.2⟩
  intro x _ y _ s t _ _ _
  simp

theorem coverPart_factorsThroughPower (n : ℕ+) :
    FactorsThroughPower coverAction (coverPart n) ({0} : Set ℝ) :=
  ⟨_, 1, one_pos, coverPart_factorization n⟩

theorem hasNormalStructureStar_singleton {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (y : Y) : HasNormalStructureStar ({y} : Set Y) := by
  refine HasNormalStructure.star (fun D hD _ _ hd => absurd hd ?_) Bornology.isBounded_singleton
  rw [Metric.diam_subsingleton (subsingleton_singleton.anti hD)]
  exact lt_irrefl _

/-- Przeliczalne pokrycie C z dodatnimi potęgami T, m = 1 i B = {0} spełnia
założenia twierdzenia 4.3 (wiersze 598–605). -/
theorem coverSet_countable_cover :
    LeftReversible (Multiplicative ℕ+) ∧ WeaklyCompact ({0} : Set ℝ) ∧
      Convex ℝ ({0} : Set ℝ) ∧ HasNormalStructureStar ({0} : Set ℝ) ∧
      coverSet = ⋃ n, coverPart n ∧
      ∀ n, FactorsThroughPower coverAction (coverPart n) ({0} : Set ℝ) := by
  refine ⟨leftReversible_coverAction, ?_, convex_singleton _, hasNormalStructureStar_singleton _,
    coverSet_eq_iUnion, coverPart_factorsThroughPower⟩
  unfold WeaklyCompact
  rw [image_singleton]
  exact isCompact_singleton

end Publication9.Revision20261222
