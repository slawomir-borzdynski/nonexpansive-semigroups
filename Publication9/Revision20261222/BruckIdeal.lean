module

public import Publication9.BruckRetraction

/-! Twierdzenie 4.3, wiersze 421–424 w Main-2026-12-22.tex.
Konstrukcja według Brucka (1974, s. 66). -/

@[expose] public section
noncomputable section
open Set
namespace Publication9.Revision20261222.BruckIdeal
open Publication9.Bruck

variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Semigroup S]
    {C : Set X} {T : NonexpansiveAction S C} {R Q : Map C}

/-- Zachowywanie zbiorów niezmienniczych wymusza ustalanie punktów stałych. -/
theorem family_iff : R ∈ Family T ↔
    (∀ x, value R x ∈ C) ∧
    (∀ x y, ‖value R x - value R y‖ ≤ ‖(x : X) - y‖) ∧
    ∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant T V →
      ∀ x : C, (x : X) ∈ V → value R x ∈ V := by
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.2⟩, ?_⟩
  rintro ⟨hm, hn, hp⟩
  refine ⟨hm, hn, ?_, hp⟩
  intro x hx
  have hi : Invariant T {(x : X)} := by
    intro s y hy
    rw [mem_singleton_iff.mp hy]
    exact hx.2 s
  exact hp _ (singleton_subset_iff.mpr x.property) isClosed_singleton
    (convex_singleton _) hi x (mem_singleton _)

/-- Lewy ideał główny 𝒫R. -/
def principal (hR : R ∈ Family T) : Set (Map C) :=
  (fun f => comp f R hR) '' Family T

theorem principal_compact (hw : WeaklyCompact C) (hR : R ∈ Family T) :
    IsCompact (principal hR) := by
  apply (family_compact T hw).image
  exact continuous_pi fun x => continuous_apply (⟨value R x, hR.1 x⟩ : C)

theorem principal_subset (hR : R ∈ Family T) : principal hR ⊆ Family T := by
  rintro _ ⟨f, hf, rfl⟩
  exact comp_mem hf hR

theorem mem_principal (hR : R ∈ Family T) : R ∈ principal hR := by
  refine ⟨_, id_mem T, ?_⟩
  funext x
  exact (toWeakSpace ℝ X).apply_symm_apply (R x)

theorem principal_mono {hR : R ∈ Family T} (hQ : Q ∈ principal hR) :
    principal (principal_subset hR hQ) ⊆ principal hR := by
  obtain ⟨g, hg, rfl⟩ := hQ
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨comp f g hg, comp_mem hf hg, rfl⟩

structure MinimalIdeal (T : NonexpansiveAction S C) (J : Set (Map C)) : Prop where
  nonempty : J.Nonempty
  compact : IsCompact J
  subset : J ⊆ Family T
  eq : ∀ R (hR : R ∈ J), principal (subset hR) = J

/-- Wystarczy zminimalizować ideał główny. Zwartość dotyczy topologii
punktowej słabej zbieżności, a ciągłość jest potrzebna tylko dla f ↦ fR. -/
theorem exists_minimalIdeal (T : NonexpansiveAction S C) (hw : WeaklyCompact C) :
    ∃ J, MinimalIdeal T J := by
  let rel (Q R : Map C) := ∀ hR : R ∈ Family T, Q ∈ principal hR
  have hclosed (R : Map C) : IsClosed {Q | rel Q R} := by
    change IsClosed {Q | ∀ hR : R ∈ Family T, Q ∈ principal hR}
    rw [ofPred_forall]
    exact isClosed_iInter fun hR => (principal_compact hw hR).isClosed
  have ht {f g h : Map C} (hfg : rel f g) (hgh : rel g h) : rel f h :=
    fun hh => principal_mono (hgh hh) (hfg (principal_subset hh (hgh hh)))
  obtain ⟨R, hR, hmin⟩ := compact_minimal (Family T) ⟨_, id_mem T⟩ (family_compact T hw)
    rel hclosed (fun _ h => mem_principal h) ht
  refine ⟨principal hR, ⟨⟨R, mem_principal hR⟩, principal_compact hw hR, principal_subset hR, ?_⟩⟩
  intro Q hQ
  have hr := hmin Q (principal_subset hR hQ) (fun _ => hQ)
  exact Subset.antisymm (principal_mono hQ) (principal_mono (hr (principal_subset hR hQ)))

theorem MinimalIdeal.minimal {J I : Set (Map C)} (h : MinimalIdeal T J)
    (hi : I.Nonempty) (hs : I ⊆ J)
    (hl : ∀ R (hR : R ∈ I), principal (h.subset (hs hR)) ⊆ I) : I = J := by
  obtain ⟨R, hR⟩ := hi
  exact Subset.antisymm hs ((h.eq R (hs hR)) ▸ hl R hR : J ⊆ I)

end Publication9.Revision20261222.BruckIdeal
