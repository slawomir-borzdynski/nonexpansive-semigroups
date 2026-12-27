module

public import Publication9.ActionProfiles

/-! Minimal compact actions, used in Main-2026-12-11.tex `lem:profiles`.
No multiplication of ultrafilters is used. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9
variable {S : Type} {Y : Type*} [Semigroup S] [TopologicalSpace Y]

/-- Minimality among nonempty compact forward invariant subsets. -/
def MinimalCompactAction (A : S → Y → Y) (L : Set Y) : Prop :=
  L.Nonempty ∧ IsCompact L ∧ (∀ s, MapsTo (A s) L L) ∧
    ∀ N ⊆ L, N.Nonempty → IsCompact N → (∀ s, MapsTo (A s) N N) → N = L

omit [Semigroup S] in
/-- Zorn's lemma for a compact action; continuity is not needed here. -/
theorem exists_minimalCompactAction [CompactSpace Y] [T2Space Y] [Nonempty Y]
    (A : S → Y → Y) : ∃ L, MinimalCompactAction A L := by
  classical
  let F : Set (Set Y) := {L | L.Nonempty ∧ IsCompact L ∧ ∀ s, MapsTo (A s) L L}
  have hm : ∃ L, Minimal (· ∈ F) L := by
    refine zorn_superset F (fun C hCF hchain => ?_)
    obtain rfl | hCn := C.eq_empty_or_nonempty
    · exact ⟨univ, ⟨Set.univ_nonempty, isCompact_univ, fun _ _ _ => mem_univ _⟩,
        fun _ => False.elim⟩
    let : Nonempty C := hCn.to_subtype
    have hdir : Directed (· ⊇ ·) (fun N : C => (N : Set Y)) := by
      intro M N
      obtain hMN | hNM := hchain.total M.property N.property
      · exact ⟨M, Subset.rfl, hMN⟩
      · exact ⟨N, hNM, Subset.rfl⟩
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (t := fun N : C => (N : Set Y)) hdir (fun N => (hCF N.property).1) (fun N => (hCF N.property).2.1)
      (fun N => (hCF N.property).2.1.isClosed)
    have heq : (⋂ N : C, (N : Set Y)) = ⋂₀ C := by ext; simp
    rw [heq] at hy
    obtain ⟨N, hNC⟩ := hCn
    have hcompact : IsCompact (⋂₀ C) :=
      (hCF hNC).2.1.of_isClosed_subset
        (isClosed_sInter fun M hM => (hCF hM).2.1.isClosed) (sInter_subset_of_mem hNC)
    refine ⟨⋂₀ C, ⟨⟨y, hy⟩, hcompact, ?_⟩, fun M hM => sInter_subset_of_mem hM⟩
    intro s z hz
    exact mem_sInter.mpr fun M hM => (hCF hM).2.2 s (mem_sInter.mp hz M hM)
  obtain ⟨L, hL⟩ := hm
  exact ⟨L, hL.prop.1, hL.prop.2.1, hL.prop.2.2,
    fun N hN hn hk hi => (hL.eq_of_ge ⟨hn, hk, hi⟩ hN).symm⟩

/-- Left reversibility makes every translation onto a minimal compact set. -/
theorem MinimalCompactAction.image_eq [T2Space Y] [Nonempty S]
    {A : S → Y → Y} {L : Set Y} (hL : MinimalCompactAction A L)
    (hcont : ∀ s, Continuous (A s))
    (hmul : ∀ s t y, A (s * t) y = A s (A t y))
    (hLR : LeftReversible S) : ∀ s, A s '' L = L := by
  classical
  have himage (s : S) : IsCompact (A s '' L) := hL.2.1.image (hcont s)
  have hdir : Directed (· ⊇ ·) (fun s => A s '' L) := by
    intro s t
    obtain ⟨a, b, hab⟩ := hLR s t
    refine ⟨s * a, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨A a y, hL.2.2.1 a hy, (hmul s a y).symm⟩
    · rw [hab]
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨A b y, hL.2.2.1 b hy, (hmul t b y).symm⟩
  let N := ⋂ s, A s '' L
  have hn : N.Nonempty :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (t := fun s => A s '' L) hdir
      (fun s => hL.1.image (A s)) himage (fun s => (himage s).isClosed)
  have hsub : N ⊆ L := by
    obtain ⟨s⟩ := ‹Nonempty S›
    exact (iInter_subset (fun t => A t '' L) s).trans (image_subset_iff.mpr (hL.2.2.1 s))
  have hk : IsCompact N := hL.2.1.of_isClosed_subset
    (isClosed_iInter fun s => (himage s).isClosed) hsub
  have hi : ∀ h, MapsTo (A h) N N := by
    intro h y hy
    apply mem_iInter.mpr
    intro u
    obtain ⟨a, b, hab⟩ := hLR h u
    obtain ⟨z, hz, hzy⟩ := mem_iInter.mp hy a
    refine ⟨A b z, hL.2.2.1 b hz, ?_⟩
    rw [← hmul, ← hab, hmul, hzy]
  have hNL : N = L := hL.2.2.2 N hsub hn hk hi
  intro s
  apply Subset.antisymm (image_subset_iff.mpr (hL.2.2.1 s))
  have hh : N ⊆ A s '' L := iInter_subset (fun t => A t '' L) s
  rwa [hNL] at hh

/-- Every orbit is dense in a minimal compact action. -/
theorem MinimalCompactAction.closure_orbit_eq [T2Space Y] [Nonempty S]
    {A : S → Y → Y} {L : Set Y} (hL : MinimalCompactAction A L)
    (hcont : ∀ s, Continuous (A s))
    (hmul : ∀ s t y, A (s * t) y = A s (A t y))
    {y : Y} (hy : y ∈ L) : closure (range fun s => A s y) = L := by
  have hsub : closure (range fun s => A s y) ⊆ L :=
    closure_minimal (range_subset_iff.mpr fun s => hL.2.2.1 s hy) hL.2.1.isClosed
  refine hL.2.2.2 _ hsub ((range_nonempty _).mono subset_closure)
    (hL.2.1.of_isClosed_subset isClosed_closure hsub) ?_
  intro s z hz
  have hi : A s '' range (fun t => A t y) ⊆ range (fun t => A t y) := by
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨s * t, hmul s t y⟩
  exact (closure_mono hi) ((image_closure_subset_closure_image (hcont s)) ⟨z, hz, rfl⟩)

omit [Semigroup S] in
/-- A continuous Lyapunov function is constant on a minimal compact action. -/
theorem MinimalCompactAction.eq_of_nonincreasing [T2Space Y]
    {A : S → Y → Y} {L : Set Y} (hL : MinimalCompactAction A L)
    {f : Y → ℝ} (hf : Continuous f)
    (hdecr : ∀ s y, y ∈ L → f (A s y) ≤ f y) :
    ∀ x ∈ L, ∀ y ∈ L, f x = f y := by
  obtain ⟨z, hz, hmin⟩ := hL.2.1.exists_isMinOn hL.1 hf.continuousOn
  let N := L ∩ {y | f y ≤ f z}
  have heq : N = L := hL.2.2.2 N inter_subset_left ⟨z, hz, le_refl (f z)⟩
    (hL.2.1.inter_right (isClosed_le hf continuous_const)) (by
      intro s y hy
      exact ⟨hL.2.2.1 s hy.1, (hdecr s y hy.1).trans hy.2⟩)
  have hvalue : ∀ x ∈ L, f x = f z := by
    intro x hx
    exact le_antisymm (show x ∈ N from heq.symm ▸ hx).2 (hmin hx)
  intro x hx y hy
  exact (hvalue x hx).trans (hvalue y hy).symm

theorem leftTranslate_mul (s t : S) (ω : Ultrafilter S) :
    LeftTranslate (s * t) ω = LeftTranslate s (LeftTranslate t ω) := by
  apply Ultrafilter.coe_injective
  simp only [LeftTranslate, Ultrafilter.coe_map, Filter.map_map]
  congr 1
  funext u
  exact mul_assoc s t u

theorem continuous_leftTranslate (s : S) : Continuous (LeftTranslate s) := by
  apply ultrafilterBasis_is_basis.continuous_iff.mpr
  rintro _ ⟨U, rfl⟩
  change IsOpen {ω : Ultrafilter S | (fun t => s * t) ⁻¹' U ∈ ω}
  exact ultrafilter_isOpen_basic _

/-- The common compact dynamical input to both AR profile arguments. -/
theorem exists_minimal_ultrafilter_action [Nonempty S] (hLR : LeftReversible S) :
    ∃ L : Set (Ultrafilter S), MinimalCompactAction (LeftTranslate (S := S)) L ∧
      ∀ s, LeftTranslate s '' L = L := by
  obtain ⟨L, hL⟩ := exists_minimalCompactAction (LeftTranslate (S := S))
  exact ⟨L, hL, hL.image_eq continuous_leftTranslate leftTranslate_mul hLR⟩

end Publication9
