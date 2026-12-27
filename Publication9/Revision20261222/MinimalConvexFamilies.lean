module

public import Publication9.Revision20261222.Profiles
import Publication9.ActionReduction

/-! Rodzina wypukła i suma rodzin ultrafiltrów po lemacie 3.1
(Main-2026-12-22.tex, wiersze 191–193). -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {S X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X}

/-- Składowe zapisujemy w X, aby wypukłość i domkniętość dotyczyły
przestrzeni otaczającej. -/
structure ClosedConvexFamily [Semigroup S] (T : NonexpansiveAction S C)
    (A : S → Set X) : Prop extends FamilyLaws T.map A where
  inside : ∀ s, A s ⊆ C
  nonempty : ∀ s, (A s).Nonempty
  closed : ∀ s, IsClosed (A s)
  convex : ∀ s, Convex ℝ (A s)

/-- Wybór A nie wymaga lewej odwracalności ani słabej ciągłości działania. -/
theorem exists_minimal_convex_family [Semigroup S] (T : NonexpansiveAction S C)
    (hne : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C) :
    ∃ A, Minimal (ClosedConvexFamily T) A := by
  have htop : ClosedConvexFamily T (fun _ => C) :=
    ⟨⟨fun _ _ => Subset.rfl, fun _ t => T.mapsTo t⟩, fun _ => Subset.rfl,
      fun _ => hne, fun _ => hw.isClosed, fun _ => hc⟩
  suffices h : ∃ A ≤ (fun _ : S => C), Minimal (ClosedConvexFamily T) A by
    obtain ⟨A, _, hA⟩ := h
    exact ⟨A, hA⟩
  refine zorn_ge_nonempty₀ {A | ClosedConvexFamily T A} ?_ _ htop
  intro D hD hchain M hM
  let : Nonempty D := ⟨⟨M, hM⟩⟩
  let N (s : S) := ⋂ P : D, P.val s
  have hp (P : D) : ClosedConvexFamily T P.val := hD P.property
  have hsub (P : D) (s : S) : N s ⊆ P.val s := iInter_subset _ P
  refine ⟨N, ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩, fun P hP => hsub ⟨P, hP⟩⟩
  · intro s t x hx
    exact mem_iInter.mpr fun P => (hp P).subset s t (hsub P _ hx)
  · intro s t x hx
    exact mem_iInter.mpr fun P => (hp P).maps s t (hsub P _ hx)
  · exact fun s => (hsub ⟨M, hM⟩ s).trans ((hp ⟨M, hM⟩).inside s)
  · intro s
    -- Tylko przy niepustości przechodzimy do topologii słabej.
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (t := fun P : D => toWeakSpace ℝ X '' P.val s) (by
        intro P Q
        obtain h | h := hchain.total P.property Q.property
        · exact ⟨Q, image_mono (h s), Subset.rfl⟩
        · exact ⟨P, Subset.rfl, image_mono (h s)⟩)
      (fun P => ((hp P).nonempty s).image _)
      (fun P => hw.of_closed_convex_subset ((hp P).closed s) ((hp P).convex s)
        ((hp P).inside s))
      (fun P => OAI.ReflexiveFixedPoints.isClosed_toWeakSpace_image_of_closed_convex
        ((hp P).closed s) ((hp P).convex s))
    refine ⟨(toWeakSpace ℝ X).symm z, mem_iInter.mpr ?_⟩
    intro P
    obtain ⟨x, hx, hxz⟩ := mem_iInter.mp hz P
    simpa only [← hxz, LinearEquiv.symm_apply_apply] using hx
  · exact fun s => isClosed_iInter fun P : D => (hp P).closed s
  · exact fun s => convex_iInter fun P : D => (hp P).convex s

variable [Monoid S] {T : NonexpansiveAction S C} {A : S → Set X}

/-- Świadkiem przynależności do sumy w składowej s jest cała rodzina M
spełniająca ograniczenia we wszystkich składowych. -/
def minimalProfileUnion (T : NonexpansiveAction S C) (A : S → Set X)
    (s : S) : Set (Ultrafilter C) :=
  {w | ∃ M ≤ (fun t => beta (Subtype.val ⁻¹' A t)),
    MinimalFamily (liftAction (onDomain T)) M ∧ w ∈ M s}

/-- Własności sumy potrzebne w §3. Nie wymagamy zwartości składowych L. -/
structure ProfileFamily (T : NonexpansiveAction S C) (A : S → Set X)
    (L : S → Set (Ultrafilter C)) : Prop extends FamilyLaws (liftAction (onDomain T)) L where
  nonempty : ∀ s, (L s).Nonempty
  support : ∀ s, L s ⊆ beta (Subtype.val ⁻¹' A s)
  image_eq : ∀ s t, liftAction (onDomain T) t '' L (s * t) = L s
  profile : ∀ s, ∀ w ∈ L s, ∀ p ∈ C,
    Tendsto (fun x : C => ‖(x : X) - p‖) (w : Filter C) (𝓝 (relativeChebyshevRadius C))

/-- Dla ustalonej rodziny A przechodzimy do sumy w lemacie 3.1.
Inkluzja M s ⊆ M 1 daje od razu profil na każdej składowej. -/
theorem minimalProfileUnion_profiles (hLR : LeftReversible S)
    (hne : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hmin : MinimalInvariant T) (h1 : ∀ x ∈ C, T.map 1 x = x)
    (hA : ClosedConvexFamily T A) : ProfileFamily T A (minimalProfileUnion T A) := by
  let B (s : S) : Set C := Subtype.val ⁻¹' A s
  have hn (s : S) : (B s).Nonempty := by
    obtain ⟨x, hx⟩ := hA.nonempty s
    exact ⟨⟨x, hA.inside s hx⟩, hx⟩
  have hb : FamilyLaws (onDomain T) B :=
    ⟨fun s t _ hx => hA.subset s t hx, fun s t _ hx => hA.maps s t hx⟩
  obtain ⟨⟨M, hM, hm⟩, hall⟩ := flat_distance_profiles hLR hne hw hc hmin h1 B hn hb
  have laws : FamilyLaws (liftAction (onDomain T)) (minimalProfileUnion T A) := by
    constructor
    · rintro s t w ⟨P, hP, hp, hw⟩
      exact ⟨P, hP, hp, hp.prop.subset s t hw⟩
    · rintro s t w ⟨P, hP, hp, hw⟩
      exact ⟨P, hP, hp, hp.prop.maps s t hw⟩
  refine ⟨laws, ?_, ?_, ?_, ?_⟩
  · intro s
    obtain ⟨w, hw⟩ := hm.prop.nonempty s
    exact ⟨w, M, hM, hm, hw⟩
  · rintro s w ⟨P, hP, _, hw⟩
    exact hP s hw
  · intro s t
    refine Subset.antisymm (image_subset_iff.mpr (laws.maps s t)) ?_
    rintro w ⟨P, hP, hp, hw⟩
    rw [← (hall P hp).1 s t] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨v, ⟨P, hP, hp, hv⟩, rfl⟩
  · rintro s w ⟨P, _, hp, hw⟩
    exact (hall P hp).2.2 w (hp.prop.subset s 1 (by rwa [mul_one]))

end Publication9.Revision20261222
