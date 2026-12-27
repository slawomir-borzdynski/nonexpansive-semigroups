module

public import Publication9.Revision20261222.SzlenkDerivation
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Lemat o jednym kroku dla skończonych pochodnych Szlenka, na potrzeby
bezpośredniego dowodu propozycji 4.7 (Main-2026-12-22.tex, wiersze 471–492).
Dowód matematyczny w codex/R97-szlenk-star-2026-12-22.md. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {δ γ M : ℝ} {x : X} {r : ℕ} {u : ℕ → X}

/-- Wspólne ograniczenie f(x) + j na wszystkich skończonych pochodnych.
Odpowiada nierówności Φ(x) ≤ M z R97, bez wprowadzania maksimum Φ. -/
def SzlenkBound (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (δ : ℝ) (x : X) (M : ℝ) : Prop :=
  ∀ j : ℕ, ∀ f ∈ szlenkIter X δ j, f x + (j : ℝ) ≤ M

theorem SzlenkBound.norm_le (h : SzlenkBound X δ x M) : ‖x‖ ≤ M := by
  obtain ⟨g, hg, hx⟩ := exists_dual_vector'' ℝ x
  have hb := h 0 (StrongDual.toWeakDual g) (mem_szlenkIter_zero.mpr hg)
  rw [Nat.cast_zero, add_zero] at hb
  exact hx.symm.trans_le hb

theorem szlenkBound_zero (hr : szlenkIter X δ r = ∅) : SzlenkBound X δ 0 (r : ℝ) := by
  intro j f hf
  have hj : j < r := lt_of_not_ge fun h => by
    rw [szlenkIter_eq_empty_of_le hr h] at hf
    exact hf
  rw [map_zero, zero_add]
  exact_mod_cast hj.le

/-- Jeden poziom pochodnych. Skończone podpokrycie daje próg k wspólny
dla wszystkich funkcjonałów z tego poziomu. -/
theorem SzlenkBound.eventually_level (h : SzlenkBound X δ x M) (hδ : 0 ≤ δ) (hγ : 0 < γ)
    (hw : WeakTendsto u atTop 0) (hb : ∀ k, ‖u k‖ ≤ 1) (j : ℕ) :
    ∀ᶠ k in atTop, ∀ g ∈ szlenkIter X δ j, g (x + u k) + (j : ℝ) ≤ M + δ + γ := by
  refine (isCompact_szlenkIter (X := X) (δ := δ) j).induction_on
    (p := fun s => ∀ᶠ k in atTop, ∀ g ∈ s, g (x + u k) + (j : ℝ) ≤ M + δ + γ)
    (by simp) (fun s t hst ht => ht.mono fun k hk g hg => hk g (hst hg)) ?_ ?_
  · intro s t hs ht
    filter_upwards [hs, ht] with k hks hkt g hg
    exact hg.elim (hks g) (hkt g)
  intro f hf
  by_cases hd : f ∈ szlenkIter X δ (j + 1)
  · -- Punkt przechodzi do następnej pochodnej: zapas 1 pokrywa przyrost.
    have hfM := h (j + 1) f hd
    rw [Nat.cast_succ] at hfM
    refine ⟨{g | g x < M - 1 - j + γ} ∩ szlenkIter X δ j,
      inter_mem (mem_nhdsWithin_of_mem_nhds ?_) self_mem_nhdsWithin, Eventually.of_forall fun k g hg => ?_⟩
    · exact (isOpen_lt (WeakDual.eval_continuous x) continuous_const).mem_nhds
        (show f x < _ by linarith)
    · have h1 := (le_abs_self _).trans ((abs_apply_le_of_mem_szlenkIter hg.2 (u k)).trans (hb k))
      have h2 : g x < M - 1 - j + γ := hg.1
      rw [map_add]
      linarith
  · -- Punkt usunięty: blisko niego funkcjonały różnią się w normie o co najwyżej δ.
    obtain ⟨U, hU, hfU, hs⟩ := exists_small_of_notMem_szlenkDeriv hf hd
    refine ⟨U ∩ szlenkIter X δ j, inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hfU))
      self_mem_nhdsWithin, ?_⟩
    have ht : Tendsto (fun k => f (u k)) atTop (𝓝 0) := by
      have h0 := ((WeakBilin.eval_continuous (topDualPairing ℝ X).flip
        (WeakDual.toStrongDual f)).tendsto _).comp hw
      rwa [show (topDualPairing ℝ X).flip (toWeakSpace ℝ X 0) (WeakDual.toStrongDual f) = 0
        from map_zero f] at h0
    filter_upwards [ht.eventually_lt_const hγ] with k hk g hg
    have h1 := h j g hg.2
    have h2 := (le_abs_self _).trans ((WeakDual.toStrongDual g -
      WeakDual.toStrongDual f).le_of_opNorm_le (hs g hg f ⟨hfU, hf⟩) (u k))
    have h3 : g (u k) - f (u k) ≤ δ * ‖u k‖ := h2
    have h4 := mul_le_of_le_one_right hδ (hb k)
    rw [map_add]
    linarith

/-- Lemat o jednym kroku z R97: od pewnego k ograniczenie rośnie o co najwyżej
δ + γ, jednocześnie na wszystkich poziomach. -/
theorem SzlenkBound.eventually_add (h : SzlenkBound X δ x M) (hr : szlenkIter X δ r = ∅)
    (hδ : 0 ≤ δ) (hγ : 0 < γ) (hw : WeakTendsto u atTop 0) (hb : ∀ k, ‖u k‖ ≤ 1) :
    ∀ᶠ k in atTop, SzlenkBound X δ (x + u k) (M + δ + γ) := by
  have hlev := (eventually_all_finite (finite_Iio r)).mpr
    fun j _ => h.eventually_level hδ hγ hw hb j
  filter_upwards [hlev] with k hk j f hf
  refine hk j (mem_Iio.mpr <| lt_of_not_ge fun hj => ?_) f hf
  rw [szlenkIter_eq_empty_of_le hr hj] at hf
  exact hf

end Publication9.Revision20261222
