module

public import Publication9.Revision20261222.BruckIdeal

/-! Twierdzenie 4.3, wiersze 424–425 i 437 w Main-2026-12-22.tex.
Orbity minimalnego ideału w metodzie Brucka. -/

@[expose] public section
noncomputable section
open Set
namespace Publication9.Revision20261222.BruckIdeal
open Publication9.Bruck

variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Semigroup S]
    {C : Set X} {T : NonexpansiveAction S C} {J : Set (Map C)}

def idealOrbit (J : Set (Map C)) (x : C) : Set X := (fun R => value R x) '' J

theorem MinimalIdeal.orbit_eq (h : MinimalIdeal T J) (x y : C)
    (hy : (y : X) ∈ idealOrbit J x) : idealOrbit J x = orbit T y := by
  obtain ⟨R, hR, he⟩ := hy
  have heq : y = ⟨value R x, (h.subset hR).1 x⟩ := Subtype.ext he.symm
  subst y
  unfold idealOrbit
  conv_lhs => rw [← h.eq R hR, principal, image_image]
  rfl

theorem MinimalIdeal.orbit_subset (h : MinimalIdeal T J) (x : C) : idealOrbit J x ⊆ C := by
  rintro _ ⟨R, hR, rfl⟩
  exact (h.subset hR).1 x

theorem MinimalIdeal.orbit_properties (h : MinimalIdeal T J) (hw : WeaklyCompact C)
    (hc : Convex ℝ C) (x : C) :
    (idealOrbit J x).Nonempty ∧ WeaklyCompact (idealOrbit J x) ∧ Convex ℝ (idealOrbit J x) ∧
    ∃ hi : Invariant T (idealOrbit J x),
      MinimalInvariant (T.restrict (idealOrbit J x) (h.orbit_subset x) hi) := by
  have hn : (idealOrbit J x).Nonempty := h.nonempty.image _
  obtain ⟨y, hy⟩ := hn
  let z : C := ⟨y, h.orbit_subset x hy⟩
  have he := h.orbit_eq x z hy
  have hi : Invariant T (idealOrbit J x) := he.symm ▸ orbit_invariant T z
  refine ⟨⟨y, hy⟩, he.symm ▸ orbit_weaklyCompact T hw z, he.symm ▸ orbit_convex T hc z,
    hi, ?_⟩
  intro V hv hnV hcl hcv hiv
  obtain ⟨w, hwV⟩ := hnV
  let v : C := ⟨w, h.orbit_subset x (hv hwV)⟩
  refine Subset.antisymm hv ?_
  rw [h.orbit_eq x v (hv hwV)]
  rintro _ ⟨R, hR, rfl⟩
  exact hR.2.2.2 V (hv.trans (h.orbit_subset x)) hcl hcv hiv v hwV

/-- Każdy element J daje żądaną retrakcję, gdy wszystkie Jx są jednopunktowe. -/
theorem MinimalIdeal.retraction (h : MinimalIdeal T J) (hi : ∀ x : C, Invariant T (idealOrbit J x))
    (hs : ∀ x : C, (idealOrbit J x).Subsingleton) {P : Map C} (hp : P ∈ J) :
    ∃ R : X → X, (∀ x : C, R x = value P x) ∧ IsRetraction C (CommonFixed T) R ∧
      ∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant T V → MapsTo R V V := by
  classical
  have hP := h.subset hp
  let R (x : X) := if hx : x ∈ C then value P ⟨x, hx⟩ else x
  have hR (x : C) : R x = value P x := by simp [R]
  refine ⟨R, hR, ⟨fun _ hx => hx.1, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    let z : C := ⟨x, hx⟩
    rw [hR ⟨x, hx⟩]
    have hm : value P z ∈ idealOrbit J z := ⟨P, hp, rfl⟩
    exact ⟨hP.1 z, fun s => hs z (hi z s hm) hm⟩
  · intro x hx
    rw [hR ⟨x, hx.1⟩]
    exact hP.2.2.1 _ hx
  · intro x hx y hy
    rw [hR ⟨x, hx⟩, hR ⟨y, hy⟩]
    exact hP.2.1 _ _
  · intro V hVC hv hvc hiv x hx
    rw [hR ⟨x, hVC hx⟩]
    exact hP.2.2.2 V hVC hv hvc hiv _ hx

/-- Redukcja twierdzenia 4.3 do przypadku działania minimalnego. -/
theorem retraction_of_minimal_subsingleton (T : NonexpansiveAction S C)
    (hn : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hmin : ∀ D (hs : D ⊆ C), D.Nonempty → WeaklyCompact D → Convex ℝ D →
      ∀ hi : Invariant T D, MinimalInvariant (T.restrict D hs hi) → D.Subsingleton) :
    (CommonFixed T).Nonempty ∧ ∃ R : X → X, IsRetraction C (CommonFixed T) R ∧
      ∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant T V → MapsTo R V V := by
  obtain ⟨J, h⟩ := exists_minimalIdeal T hw
  obtain ⟨P, hp⟩ := h.nonempty
  have ho (x : C) : Invariant T (idealOrbit J x) ∧ (idealOrbit J x).Subsingleton := by
    obtain ⟨hne, hw', hc', hi, hm⟩ := h.orbit_properties hw hc x
    exact ⟨hi, hmin _ (h.orbit_subset x) hne hw' hc' hi hm⟩
  obtain ⟨R, _, hR, hv⟩ := h.retraction (fun x => (ho x).1) (fun x => (ho x).2) hp
  obtain ⟨x, hx⟩ := hn
  exact ⟨⟨R x, hR.2.1 hx⟩, R, hR, hv⟩

end Publication9.Revision20261222.BruckIdeal
