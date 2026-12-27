module

public import Publication9.Revision20261222.FactorRetraction
public import Publication9.ManuscriptClasses

/-! Wniosek 4.4 w Main-2026-12-22.tex, wiersze 440–452.
Własność RF₀ według Publikacji 4, tutaj z zachowaniem zbiorów niezmienniczych. -/

@[expose] public section
noncomputable section
open Set
namespace Publication9.Revision20261222

variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Semigroup S]
    {C B : Set X}

/-- Zwykła normalna struktura. Domkniętość, ograniczoność i wypukłość C
występują w zastosowaniu jako osobne założenia. -/
def HasNormalStructure (C : Set X) : Prop :=
  ∀ D ⊆ C, IsClosed D → Convex ℝ D → 0 < Metric.diam D → ∃ x ∈ D, ¬ IsDiametral D x

/-- RF₀ z zachowaniem zbiorów niezmienniczych dla całej klasy LR. -/
def HasRF0InvLR (C : Set X) : Prop :=
  ∀ (S : Type) [Semigroup S] [Nonempty S], LeftReversible S → InAC C S

theorem HasNormalStructure.star (h : HasNormalStructure C) (hb : Bornology.IsBounded C) :
    HasNormalStructureStar C := by
  intro D hd _ hcl hc hall
  by_contra hf
  obtain ⟨x, hx, hn⟩ := h D hd hcl hc (diam_pos_of_not_hasStar (hb.subset hd) hf)
  exact hn (hall x hx)

theorem HasStar.normalStructureStar (h : HasStar X) (C : Set X) :
    HasNormalStructureStar C := by
  exact fun D _ _ _ _ _ => h.submodule (differenceSpan D)

theorem factorsThroughPower_one (T : NonexpansiveAction S C) (d : S)
    (hm : MapsTo (T.map d) C B) : FactorsThroughPower T C B := by
  refine ⟨d, 1, zero_lt_one, (fun x _ => T.map d x), (fun z => z 0), ?_, ?_, ?_, ?_, ?_⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    change ‖fun _ : Fin 1 => T.map d x - T.map d y‖ ≤ _
    simpa only [pi_norm_const, NNReal.coe_one, one_mul] using T.nonexpansive d _ hx _ hy
  · exact fun _ hx => mem_univ_pi.mpr fun _ => hm hx
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    simpa [dist_eq_norm] using norm_le_pi_norm (x - y) 0
  · exact fun _ _ _ _ _ _ _ _ _ => rfl
  · exact fun _ _ => rfl

variable [CompleteSpace X]

theorem retraction_of_image_subset (T : NonexpansiveAction S C) (hLR : LeftReversible S)
    (hn : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hb : WeaklyCompact B) (hcv : Convex ℝ B) (hs : HasNormalStructureStar B)
    (d : S) (hm : MapsTo (T.map d) C B) :
    (CommonFixed T).Nonempty ∧ ∃ R : X → X, IsRetraction C (CommonFixed T) R ∧
      ∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant T V → MapsTo R V V := by
  exact factor_retraction T hLR hn hw hc hb hcv hs (fun _ : Unit => C)
    (Subset.antisymm (subset_iUnion (fun _ : Unit => C) ())
      (iUnion_subset fun _ => Subset.rfl))
    (fun _ => factorsThroughPower_one T d hm)

/-- Wniosek 4.4. -/
theorem rf0InvLR_of_normalStructureStar (hn : C.Nonempty) (hw : WeaklyCompact C)
    (hc : Convex ℝ C) (hs : HasNormalStructureStar C) : HasRF0InvLR C := by
  intro S _ hne hLR T
  obtain ⟨d⟩ := hne
  exact (retraction_of_image_subset T hLR hn hw hc hw hc hs d (T.mapsTo d)).2

theorem rf0InvLR_of_normalStructure (hn : C.Nonempty) (hw : WeaklyCompact C)
    (hc : Convex ℝ C) (hs : HasNormalStructure C) : HasRF0InvLR C := by
  exact rf0InvLR_of_normalStructureStar hn hw hc (hs.star hw.isBounded)

theorem rf0InvLR_of_hasStar (hn : C.Nonempty) (hw : WeaklyCompact C)
    (hc : Convex ℝ C) (hs : HasStar X) : HasRF0InvLR C := by
  exact rf0InvLR_of_normalStructureStar hn hw hc (hs.normalStructureStar C)

/-- Uogólnienie z wiersza 452. Wystarczy jeden obraz działania. -/
theorem retraction_of_action_imageHull (T : NonexpansiveAction S C) (hLR : LeftReversible S)
    (hn : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C) (d : S)
    (hs : HasNormalStructureStar (closure (convexHull ℝ (T.map d '' C)))) :
    (CommonFixed T).Nonempty ∧ ∃ R : X → X, IsRetraction C (CommonFixed T) R ∧
      ∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant T V → MapsTo R V V := by
  have hcv := (convex_convexHull ℝ (T.map d '' C)).closure
  have hb := hw.of_closed_convex_subset isClosed_closure hcv
    (closure_minimal (convexHull_min (T.mapsTo d).image_subset hc) hw.isClosed)
  exact retraction_of_image_subset T hLR hn hw hc hb hcv hs d
    (fun _ hx => subset_closure (subset_convexHull ℝ _ (mem_image_of_mem _ hx)))

end Publication9.Revision20261222
