module

public import Publication9.Revision20261222.Statements
public import Publication9.Revision20261222.SchurNecessity
public import Publication9.Revision20261222.PowerAction
public import Publication9.Revision20261222.RNPDefinitions
public import Publication9.Revision20261222.DentabilityVariation
public import Publication9.ManuscriptProfiles

/-! Krótkie zdania z Main-2026-12-27.tex bez osobnego numeru, potrzebne do pełnej
tabeli zgodności: wiersz 100 (środek Czebyszewa), wiersz 121 (dwie definicje RNP),
wiersz 473 (jedno odwzorowanie w przestrzeni z RNP) i wiersz 548 (założenie Schura
w c₀-sumach). -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X}

/-- Wiersz 100: promień Czebyszewa niepustego słabo zwartego zbioru jest osiągany.
Środek jest słabą granicą punktów o promieniach malejących do rad(C). -/
theorem isLeast_chebyshevRadius (hn : C.Nonempty) (hw : WeaklyCompact C) :
    IsLeast {R : ℝ | ∃ c ∈ C, ∀ p ∈ C, dist c p ≤ R} (relativeChebyshevRadius C) := by
  have hb : BddBelow {R : ℝ | ∃ c ∈ C, ∀ p ∈ C, dist c p ≤ R} :=
    ⟨0, fun R ⟨c, hc, hR⟩ => dist_nonneg.trans (hR c hc)⟩
  have hA : {R : ℝ | ∃ c ∈ C, ∀ p ∈ C, dist c p ≤ R}.Nonempty := by
    obtain ⟨x, hx⟩ := hn
    exact ⟨Metric.diam C, x, hx, fun p hp => Metric.dist_le_diam_of_mem hw.isBounded hx hp⟩
  refine ⟨?_, fun R hR => csInf_le hb hR⟩
  obtain ⟨R, -, hR, hRA⟩ := exists_seq_tendsto_sInf hA hb
  choose c hc hcR using hRA
  obtain ⟨z, hz, hzw⟩ := hw.exists_weak_ultrafilter_limit c hc (Ultrafilter.of atTop)
  refine ⟨z, hz, fun p hp => le_of_forall_pos_le_add fun ε hε => ?_⟩
  have hev : ∀ᶠ n in atTop, R n < relativeChebyshevRadius C + ε :=
    hR.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  have h := norm_sub_le_of_weakTendsto hzw
    (show WeakTendsto (fun _ : ℕ => p) (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ) p from
      tendsto_const_nhds)
    ((hev.filter_mono (Ultrafilter.of_le _)).mono fun n hm => by
      simpa only [dist_eq_norm] using (hcR n p hp).trans hm.le)
  simpa only [dist_eq_norm] using h

/-- Wiersz 100 w zapisie min po x ∈ C z sup po y ∈ C. -/
theorem exists_chebyshev_center (hn : C.Nonempty) (hw : WeaklyCompact C) :
    ∃ c ∈ C, sSup ((fun q => dist c q) '' C) = relativeChebyshevRadius C ∧
      ∀ p ∈ C, relativeChebyshevRadius C ≤ sSup ((fun q => dist p q) '' C) :=
  relativeChebyshevRadius_minimum hn hw.isBounded (isLeast_chebyshevRadius hn hw)

/-- Wiersz 121: gęstość każdej miary o ograniczonej wariacji względem tej wariacji
jest równoważna dentowalności każdego niepustego zbioru ograniczonego. -/
theorem variationDensity_iff_dentable [CompleteSpace X] :
    HasVariationDensity X ↔ ∀ D : Set X, D.Nonempty → Bornology.IsBounded D → Dentable D :=
  (rnp_definitions_tfae.out 2 1).trans rnp_iff_small_slices

/-- Wiersz 473: wniosek 4.4 dla jednego odwzorowania nieoddalającego w przestrzeni z RNP. -/
theorem single_map_of_rnp [CompleteSpace X] (h : HasRNP X) (hn : C.Nonempty)
    (hw : WeaklyCompact C) (hc : Convex ℝ C) {f : X → X} (hf : MapsTo f C C)
    (hfn : IsNonexpansiveOn C f) :
    {x ∈ C | f x = x}.Nonempty ∧ ∃ R : X → X, IsRetraction C {x ∈ C | f x = x} R ∧
      ∀ V ⊆ C, IsClosed V → Convex ℝ V → MapsTo f V V → MapsTo R V V := by
  have he : CommonFixed (powerAction hfn hf) = {x ∈ C | f x = x} :=
    Subset.antisymm (fun x hx => ⟨hx.1, fixed_of_mem_commonFixed hx⟩)
      fun x hx => ⟨hx.1, fun _ => Function.iterate_fixed hx.2 _⟩
  obtain ⟨R, hR, hV⟩ := rf0InvLR_of_rnp h hn hw hc _ leftReversible_coverAction (powerAction hfn hf)
  rw [he] at hR
  exact ⟨hn.elim fun x hx => ⟨R x, hR.2.1 hx⟩, R, hR, fun V hVC hcl hcv hm =>
    hV V hVC hcl hcv fun _ => hm.iterate _⟩

/-- Wiersz 548: w akapicie o c₀-sumach własności Schura nie można zastąpić przez (*). -/
theorem exists_hasStar_not_hasStar_cZeroSum :
    (∀ _ : ℕ, HasStar LoneCZero) ∧ ¬ HasStar (CZeroSum fun _ : ℕ => LoneCZero) :=
  ⟨fun _ => hasStar_lone_cZero, not_hasStar_cZeroSum_lone⟩

end Publication9.Revision20261222
