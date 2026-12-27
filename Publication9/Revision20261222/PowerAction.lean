module

public import Publication9.Revision20261222.ExampleCoverMap
public import Publication9.Revision20261222.ProductFactors

/-! Półgrupa dodatnich potęg jednego odwzorowania i zbiory K₀ z przykładów 4.10–4.11
(Main-2026-12-27.tex, wiersze 582 i 589–608). Istnienie pary (K₀, f) jest tu założeniem.
W tekście daje ją przykład Alspacha w L₁[0,1]. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Pointwise
namespace Publication9.Revision20261222

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {f : E → E}

omit [NormedSpace ℝ E] in
theorem IsNonexpansiveOn.iterate (hf : IsNonexpansiveOn K f) (hm : MapsTo f K K) (n : ℕ) :
    IsNonexpansiveOn K f^[n] := by
  induction n with
  | zero => intro x _ y _; rfl
  | succ n ih =>
    intro x hx y hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hf _ (hm.iterate n hx) _ (hm.iterate n hy)).trans (ih x hx y hy)

/-- Działanie półgrupy dodatnich liczb całkowitych przez potęgi odwzorowania f. -/
def powerAction (hf : IsNonexpansiveOn K f) (hm : MapsTo f K K) :
    NonexpansiveAction (Multiplicative ℕ+) K where
  map n := f^[(n.toAdd : ℕ)]
  mapsTo n := hm.iterate _
  mul_apply s t x _ := by
    rw [toAdd_mul, PNat.add_coe]
    exact Function.iterate_add_apply _ _ _ x
  nonexpansive _ := IsNonexpansiveOn.iterate hf hm _

omit [NormedSpace ℝ E] in
theorem powerAction_map (hf : IsNonexpansiveOn K f) (hm : MapsTo f K K) (n : ℕ+) :
    (powerAction hf hm).map (Multiplicative.ofAdd n) = f^[n] := rfl

omit [NormedSpace ℝ E] in
theorem fixed_of_mem_commonFixed {hf : IsNonexpansiveOn K f} {hm : MapsTo f K K} {x : E}
    (hx : x ∈ CommonFixed (powerAction hf hm)) : f x = x :=
  hx.2 (Multiplicative.ofAdd 1)

/-- Niepusty słabo zwarty zbiór wypukły K z nieoddalającym odwzorowaniem f w siebie
bez punktu stałego. Taką parę buduje Alspach w L₁[0,1]. -/
structure FixedPointFree (K : Set E) (f : E → E) : Prop where
  nonempty : K.Nonempty
  weaklyCompact : WeaklyCompact K
  convex : Convex ℝ K
  mapsTo : MapsTo f K K
  nonexpansive : IsNonexpansiveOn K f
  ne_self : ∀ x ∈ K, f x ≠ x

namespace FixedPointFree

theorem not_commonFixed (h : FixedPointFree K f) :
    ¬ (CommonFixed (powerAction h.nonexpansive h.mapsTo)).Nonempty :=
  fun ⟨x, hx⟩ => h.ne_self x hx.1 (fixed_of_mem_commonFixed hx)

theorem not_rf0InvLR (h : FixedPointFree K f) : ¬ HasRF0InvLR K := by
  intro hR
  obtain ⟨R, hR, -⟩ := hR _ leftReversible_coverAction (powerAction h.nonexpansive h.mapsTo)
  obtain ⟨x, hx⟩ := h.nonempty
  exact h.not_commonFixed ⟨R x, hR.2.1 hx⟩

/-- Przesunięcie i przeskalowanie (wiersz 590): można założyć, że zbiór zawiera zero
i leży w kuli jednostkowej. -/
theorem exists_normalized (h : FixedPointFree K f) : ∃ (x₀ : E) (c : ℝ), x₀ ∈ K ∧ 0 < c ∧
    (∀ y ∈ (fun x => c • (x - x₀)) '' K, ‖y‖ ≤ 1) ∧ 0 ∈ (fun x => c • (x - x₀)) '' K ∧
    FixedPointFree ((fun x => c • (x - x₀)) '' K) (fun y => c • (f (x₀ + c⁻¹ • y) - x₀)) := by
  obtain ⟨x₀, hx₀⟩ := h.nonempty
  obtain ⟨M, hM⟩ := h.weaklyCompact.isBounded.exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ hx₀)
  let c : ℝ := (2 * M + 1)⁻¹
  have hc : 0 < c := by positivity
  have hinv (x : E) : x₀ + c⁻¹ • c • (x - x₀) = x := by
    rw [inv_smul_smul₀ hc.ne', add_sub_cancel]
  refine ⟨x₀, c, hx₀, hc, ?_, ⟨x₀, hx₀, by simp⟩, ⟨_, mem_image_of_mem _ hx₀⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg hc.le, inv_mul_le_iff₀ (by positivity)]
    linarith [norm_sub_le x x₀, hM x hx, hM x₀ hx₀]
  · have h1 : WeaklyCompact (K + {-x₀}) := by
      refine weaklyCompact_add h.weaklyCompact ?_
      unfold WeaklyCompact
      rw [image_singleton]
      exact isCompact_singleton
    have h2 := weaklyCompact_linear_image h1 (c • ContinuousLinearMap.id ℝ E)
    convert h2 using 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x + -x₀, add_mem_add hx rfl, by simp [sub_eq_add_neg]⟩
    · rintro ⟨_, ⟨x, hx, _, rfl, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp [sub_eq_add_neg]⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
    refine ⟨_, h.convex hx hy hs ht hst, ?_⟩
    have h1 : x₀ = s • x₀ + t • x₀ := by rw [← add_smul, hst, one_smul]
    change c • (s • x + t • y - x₀) = s • c • (x - x₀) + t • c • (y - x₀)
    nth_rw 1 [h1]
    module
  · rintro _ ⟨x, hx, rfl⟩
    change c • (f (x₀ + c⁻¹ • c • (x - x₀)) - x₀) ∈ _
    rw [hinv]
    exact mem_image_of_mem _ (h.mapsTo hx)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change ‖c • (f (x₀ + c⁻¹ • c • (x - x₀)) - x₀) - c • (f (x₀ + c⁻¹ • c • (y - x₀)) - x₀)‖ ≤
      ‖c • (x - x₀) - c • (y - x₀)‖
    rw [hinv, hinv, ← smul_sub, ← smul_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
      norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (h.nonexpansive x hx y hy) (norm_nonneg _)
  · rintro _ ⟨x, hx, rfl⟩ he
    change c • (f (x₀ + c⁻¹ • c • (x - x₀)) - x₀) = c • (x - x₀) at he
    rw [hinv] at he
    exact h.ne_self x hx (sub_left_injective (smul_right_injective E hc.ne' he))

variable [CompleteSpace E]

theorem not_normalStructureStar (h : FixedPointFree K f) : ¬ HasNormalStructureStar K :=
  fun hs => h.not_rf0InvLR (rf0InvLR_of_normalStructureStar h.nonempty h.weaklyCompact h.convex hs)

/-- Wiersz 582: przestrzeń zawierająca taki zbiór nie spełnia (*). -/
theorem not_hasStar (h : FixedPointFree K f) : ¬ HasStar E :=
  fun hs => h.not_normalStructureStar (hs.normalStructureStar K)

/-- Wiersze 605–607: włączenie K ⊆ E nie rozkłada się przez skończony iloczyn słabo zwartych
zbiorów wypukłych z NS_*. Gdyby id = LW na K, to f = L(Wf) i twierdzenie 4.3 dla potęg f
z jedną częścią K dałoby punkt stały. -/
theorem not_exists_factorization (h : FixedPointFree K f) {κ : Type} [Fintype κ] [Nonempty κ]
    {Y : κ → Type} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
    [∀ j, CompleteSpace (Y j)] {B : ∀ j, Set (Y j)} (hw : ∀ j, WeaklyCompact (B j))
    (hc : ∀ j, Convex ℝ (B j)) (hs : ∀ j, HasNormalStructureStar (B j)) :
    ¬ ∃ (W : E → ∀ j, Y j) (L : (∀ j, Y j) → E),
      LipschitzOnWith 1 W K ∧ MapsTo W K (univ.pi B) ∧
      LipschitzOnWith 1 L (univ.pi B) ∧ IsAffineOn (univ.pi B) L ∧ EqOn (L ∘ W) id K := by
  rintro ⟨W, L, hW, hWB, hL, ha, he⟩
  refine h.not_commonFixed (product_factor_retraction (ι := Unit) (κ := fun _ => κ)
    (Y := fun _ => Y) (B := fun _ => B) (powerAction h.nonexpansive h.mapsTo)
    leftReversible_coverAction h.nonempty h.weaklyCompact h.convex (fun _ => hw) (fun _ => hc)
    (fun _ => hs) (fun _ => K) (iUnion_const K).symm fun _ => ?_).1
  refine ⟨Multiplicative.ofAdd 1, W ∘ f, L, ?_, hWB.comp h.mapsTo, hL, ha, fun x hx => ?_⟩
  · rw [lipschitzOnWith_iff_dist_le_mul] at hW ⊢
    intro x hx y hy
    refine (hW _ (h.mapsTo hx) _ (h.mapsTo hy)).trans ?_
    rw [NNReal.coe_one, one_mul, one_mul, dist_eq_norm, dist_eq_norm]
    exact h.nonexpansive x hx y hy
  · exact (he (h.mapsTo hx)).symm

end FixedPointFree

end Publication9.Revision20261222
