module

public import Publication9.Basic

/-! Rodziny z warunkami (3.1) z Main-2026-12-22.tex.
Ogólna przestrzeń parametrów pozwala później użyć też działania diagonalnego. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {S Y : Type} [Semigroup S]

/-- Warunki (3.1) dla działania na dowolnym zbiorze. -/
structure FamilyLaws (a : S → Y → Y) (L : S → Set Y) : Prop where
  subset : ∀ s t, L (s * t) ⊆ L t
  maps : ∀ s t, MapsTo (a t) (L (s * t)) (L s)

variable [TopologicalSpace Y]

structure CompactFamily (a : S → Y → Y) (L : S → Set Y) : Prop
    extends FamilyLaws a L where
  nonempty : ∀ s, (L s).Nonempty
  compact : ∀ s, IsCompact (L s)

/-- Minimalność względem jednoczesnego zawierania we wszystkich składowych. -/
def MinimalFamily (a : S → Y → Y) (L : S → Set Y) : Prop :=
  Minimal (CompactFamily a) L

variable [T2Space Y] {a : S → Y → Y} {L : S → Set Y}

/-- Wybór rodziny minimalnej wewnątrz zadanych ograniczeń. -/
theorem exists_minimalFamily (hL : CompactFamily a L) :
    ∃ M ≤ L, MinimalFamily a M := by
  refine zorn_ge_nonempty₀ {M | CompactFamily a M} ?_ L hL
  intro D hD hchain M hM
  let : Nonempty D := ⟨⟨M, hM⟩⟩
  let N (s : S) := ⋂ P : D, P.val s
  have hp (P : D) : CompactFamily a P.val := hD P.property
  have hsub (P : D) (s : S) : N s ⊆ P.val s := iInter_subset _ P
  refine ⟨N, ⟨⟨?_, ?_⟩, ?_, ?_⟩, fun P hP => hsub ⟨P, hP⟩⟩
  · intro s t y hy
    exact mem_iInter.mpr fun P => (hp P).subset s t (hsub P _ hy)
  · intro s t y hy
    exact mem_iInter.mpr fun P => (hp P).maps s t (hsub P _ hy)
  · intro s
    apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (t := fun P : D => P.val s) _ (fun P => (hp P).nonempty s)
      (fun P => (hp P).compact s) (fun P => ((hp P).compact s).isClosed)
    intro P Q
    obtain h | h := hchain.total P.property Q.property
    · exact ⟨Q, h s, Subset.rfl⟩
    · exact ⟨P, Subset.rfl, h s⟩
  · intro s
    exact ((hp ⟨M, hM⟩).compact s).of_isClosed_subset
      (isClosed_iInter fun P : D => ((hp P).compact s).isClosed) (hsub ⟨M, hM⟩ s)

/-- Lewa odwracalność daje podnoszenie do składowej indeksowanej iloczynem. -/
theorem MinimalFamily.image_eq [Nonempty S] (hL : MinimalFamily a L)
    (hLR : LeftReversible S) (hcont : ∀ t, Continuous (a t))
    (hmul : ∀ s t y, a (s * t) y = a s (a t y)) :
    ∀ s t, a t '' L (s * t) = L s := by
  have hF : CompactFamily a L := hL.1
  let B (s u : S) := a u '' L (s * u)
  let N (s : S) := ⋂ u, B s u
  have hB (s u : S) : IsCompact (B s u) := (hF.compact _).image (hcont _)
  have hstep (s u v : S) : B s (u * v) ⊆ B s u := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← mul_assoc] at hy
    exact ⟨a v y, hF.maps _ _ hy, (hmul u v y).symm⟩
  have hsub : N ≤ L := by
    intro s
    obtain ⟨u⟩ := ‹Nonempty S›
    exact (iInter_subset (B s) u).trans (image_subset_iff.mpr (hF.maps s u))
  have hN : CompactFamily a N := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro s t y hy
      apply mem_iInter.mpr
      intro u
      obtain ⟨z, hz, rfl⟩ := mem_iInter.mp hy u
      rw [mul_assoc] at hz
      exact ⟨z, hF.subset _ _ hz, rfl⟩
    · intro s t y hy
      apply mem_iInter.mpr
      intro u
      obtain ⟨v, w, hvw⟩ := hLR t u
      apply hstep s u w
      rw [← hvw]
      obtain ⟨z, hz, rfl⟩ := mem_iInter.mp hy v
      rw [mul_assoc] at hz
      exact ⟨z, hz, hmul t v z⟩
    · intro s
      apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (t := B s)
        _ (fun u => (hF.nonempty _).image _) (hB s) (fun u => (hB s u).isClosed)
      intro u v
      obtain ⟨p, q, heq⟩ := hLR u v
      exact ⟨u * p, hstep s u p, heq.symm ▸ hstep s v q⟩
    · intro s
      exact (hF.compact s).of_isClosed_subset
        (isClosed_iInter fun u => (hB s u).isClosed) (hsub s)
  have heq : L = N := Minimal.eq_of_ge hL hN hsub
  intro s t
  refine Subset.antisymm (image_subset_iff.mpr (hF.maps s t)) ?_
  exact (congrFun heq s).subset.trans (iInter_subset (B s) t)

end Publication9.Revision20261222
