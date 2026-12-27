module

public import Publication9.Revision20261222.SliceApproximation

/-! Lemat 4.8, wiersze 505–507 w Main-2026-12-22.tex.
Wybór przekroju w argumencie Landesa. -/

@[expose] public section
noncomputable section
open Set
namespace Publication9.Revision20261222

variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {P : ι → X →L[ℝ] X}

/-- Normę każdego wektora można przybliżyć od dołu przez normy jego obrazów. -/
def NormingFamily (P : ι → X →L[ℝ] X) : Prop :=
  ∀ x : X, ∀ a : ℝ, a < ‖x‖ → ∃ i, a < ‖P i x‖

/-- Próg δ jest wspólny dla wszystkich rzutów i wszystkich x z kuli o promieniu M. -/
def SmallProjectionTails (P : ι → X →L[ℝ] X) : Prop :=
  ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ i x, ‖x‖ ≤ M → M - δ < ‖P i x‖ → ‖x - P i x‖ < ε

theorem NormingFamily.slice (h : NormingFamily P) {M : ℝ}
    (hm : IsLUB ((fun x => ‖x‖) '' D) M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (i : ι) (f : StrongDual ℝ X), ‖f‖ ≤ 1 ∧
      (D ∩ {x | M - δ < f (P i x)}).Nonempty ∧
      ∀ x : X, M - δ < f (P i x) → M - δ < ‖P i x‖ := by
  have hex : ∃ x ∈ D, M - δ < ‖x‖ := by
    by_contra! hle
    have hu : M ≤ M - δ := hm.2 (by
      rintro _ ⟨x, hx, rfl⟩
      exact hle x hx)
    linarith
  obtain ⟨x, hx, hgt⟩ := hex
  obtain ⟨i, hi⟩ := h x _ hgt
  obtain ⟨f, hf, he⟩ := exists_dual_vector'' ℝ (P i x)
  refine ⟨i, f, hf, ⟨x, hx, hi.trans_eq he.symm⟩, ?_⟩
  intro y hy
  have hnorm := (f.le_opNorm (P i y)).trans (mul_le_of_le_one_left (norm_nonneg _) hf)
  exact hy.trans_le ((le_abs_self _).trans hnorm)

theorem NormingFamily.small_slice (h : NormingFamily P) (ht : SmallProjectionTails P)
    (hn : D.Nonempty) (hb : Bornology.IsBounded D) {ε : ℝ} (hε : 0 < ε) :
    ∃ (i : ι) (A : Set X), IsSlice D A ∧ ∀ x ∈ A, ‖x - P i x‖ < ε := by
  let E := (fun x => ‖x‖) '' D
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hb
  have hbd : BddAbove E := by
    refine ⟨B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hB x hx
  have hm : IsLUB E (sSup E) := isLUB_csSup (hn.image _) hbd
  obtain ⟨x, hx⟩ := hn
  have hu (z : X) (hz : z ∈ D) : ‖z‖ ≤ sSup E := hm.1 ⟨z, hz, rfl⟩
  obtain ⟨δ, hδ, ht'⟩ := ht _ ((norm_nonneg x).trans (hu x hx)) ε hε
  obtain ⟨i, f, _, hne, hl⟩ := h.slice hm hδ
  exact ⟨i, D ∩ {z | sSup E - δ < f (P i z)},
    ⟨hne, f.comp (P i), sSup E - δ, rfl⟩, fun z hz => ht' i z (hu z hz.1) (hl z hz.2)⟩

theorem NormingFamily.hasStar (h : NormingFamily P) (ht : SmallProjectionTails P)
    (hp : ∀ i, ‖P i‖ ≤ 1) (hs : ∀ i, HasStar (P i).range) : HasStar X := by
  apply hasStar_of_slice_approximation
  intro D hn hb _ _ ε hε
  obtain ⟨i, A, ha, he⟩ := h.small_slice ht hn hb hε
  exact ⟨P i, A, hp i, hs i, ha, he⟩

end Publication9.Revision20261222
