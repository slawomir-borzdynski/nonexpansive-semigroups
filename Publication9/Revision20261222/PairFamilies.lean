module

public import Publication9.Revision20261222.Profiles

/-! Lemat 3.5, krok 1, wiersze 305–307 w Main-2026-12-22.tex.
Przecięcia domknięć rodzin par i wybór minimalny przed indukcją po wysokości. -/

@[expose] public section
noncomputable section
open Set
namespace Publication9.Revision20261222

variable {S Y Z : Type} [Semigroup S] [TopologicalSpace Y] [TopologicalSpace Z]
  {a : S → Y → Y} {b : S → Z → Z} {L : S → Set Y}

/-- Mniejszą rodzinę w obrazie można cofnąć i przeciąć z rodziną wyjściową. -/
theorem MinimalFamily.image_of_equivariant [T2Space Z] (hL : MinimalFamily a L)
    {f : Y → Z} (hf : Continuous f) (he : ∀ t y, f (a t y) = b t (f y)) :
    MinimalFamily b (fun s => f '' L s) := by
  have h : CompactFamily a L := hL.1
  refine ⟨⟨⟨fun s t => image_mono (h.subset s t), ?_⟩,
    fun s => (h.nonempty s).image f, fun s => (h.compact s).image hf⟩, ?_⟩
  · rintro s t _ ⟨y, hy, rfl⟩
    exact ⟨a t y, h.maps s t hy, he t y⟩
  intro N hN hsub
  let D (s : S) := L s ∩ f ⁻¹' N s
  have hD : CompactFamily a D := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro s t y hy
      exact ⟨h.subset s t hy.1, hN.subset s t hy.2⟩
    · intro s t y hy
      refine ⟨h.maps s t hy.1, show f (a t y) ∈ N s from ?_⟩
      rw [he]
      exact hN.maps s t hy.2
    · intro s
      obtain ⟨z, hz⟩ := hN.nonempty s
      obtain ⟨y, hy, rfl⟩ := hsub s hz
      exact ⟨y, hy, hz⟩
    · exact fun s => (h.compact s).inter_right ((hN.compact s).isClosed.preimage hf)
  have hle : L ≤ D := hL.2 hD (fun _ => inter_subset_left)
  rintro s _ ⟨y, hy, rfl⟩
  exact (hle s hy).2

/-- Działanie diagonalne z wiersza 305. -/
def diagonalAction (a : S → Y → Y) (t : S) : Y × Y → Y × Y :=
  Prod.map (a t) (a t)

variable [T2Space Y] {M : S → Set (Y × Y)}

theorem MinimalFamily.projections (hM : MinimalFamily (diagonalAction a) M) :
    MinimalFamily a (fun s => Prod.fst '' M s) ∧
    MinimalFamily a (fun s => Prod.snd '' M s) :=
  ⟨hM.image_of_equivariant continuous_fst (fun _ _ => rfl),
   hM.image_of_equivariant continuous_snd (fun _ _ => rfl)⟩

variable {ι : Type}

/-- Każde dwa testy mają wspólne wzmocnienie. Dla testu docelowego
wolno wybrać inny test przed zastosowaniem działania. -/
structure FamilyTests (a : S → Y → Y) (K : S → Set Y) (P : S → ι → Set Y) : Prop where
  nonempty : ∀ s i, (P s i).Nonempty
  bounded : ∀ s i, P s i ⊆ K s
  directed : ∀ s, Directed (· ⊇ ·) (P s)
  subset : ∀ s t i, P (s * t) i ⊆ P t i
  maps : ∀ s t i, ∃ j, MapsTo (a t) (P (s * t) j) (P s i)

def testLimit (P : S → ι → Set Y) (s : S) : Set Y := ⋂ i, closure (P s i)

variable [Nonempty ι]

theorem FamilyTests.compactFamily {K : S → Set Y} {P : S → ι → Set Y}
    (h : FamilyTests a K P) (hc : ∀ t, Continuous (a t)) (hK : ∀ s, IsCompact (K s)) :
    CompactFamily a (testLimit P) ∧ testLimit P ≤ K := by
  have hb (s : S) (i : ι) : closure (P s i) ⊆ K s :=
    closure_minimal (h.bounded s i) (hK s).isClosed
  have hlim : testLimit P ≤ K := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact fun s => (iInter_subset _ i).trans (hb s i)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hlim⟩
  · intro s t x hx
    exact mem_iInter.mpr fun i => closure_mono (h.subset s t i) (mem_iInter.mp hx i)
  · intro s t x hx
    apply mem_iInter.mpr
    intro i
    obtain ⟨j, hj⟩ := h.maps s t i
    exact hj.closure (hc t) (mem_iInter.mp hx j)
  · intro s
    apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (t := fun i => closure (P s i)) _ (fun i => (h.nonempty s i).closure)
      (fun i => (hK s).of_isClosed_subset isClosed_closure (hb s i))
      (fun _ => isClosed_closure)
    intro i j
    obtain ⟨k, hi, hj⟩ := h.directed s i j
    exact ⟨k, closure_mono hi, closure_mono hj⟩
  · exact fun s => (hK s).of_isClosed_subset (isClosed_iInter fun _ => isClosed_closure) (hlim s)

/-- Ustalone ograniczenie na pierwszą współrzędną i zadana minimalna
rodzina na drugiej. Jedna rodzina par działa dla wszystkich testów. -/
theorem exists_minimalPairFamily {K : S → Set Y} {P : S → ι → Set (Y × Y)}
    (hc : ∀ t, Continuous (a t)) (hK : ∀ s, IsCompact (K s)) (hL : MinimalFamily a L)
    (h : FamilyTests (diagonalAction a) (fun s => K s ×ˢ L s) P) :
    ∃ M ≤ testLimit P, MinimalFamily (diagonalAction a) M ∧
      (∀ s, Prod.fst '' M s ⊆ K s) ∧ MinimalFamily a (fun s => Prod.fst '' M s) ∧
      (∀ s, Prod.snd '' M s = L s) := by
  obtain ⟨hlim, hb⟩ := h.compactFamily (fun t => (hc t).prodMap (hc t))
    (fun s => (hK s).prod (hL.1.compact s))
  obtain ⟨M, hM, hm⟩ := exists_minimalFamily hlim
  obtain ⟨hf, hs⟩ := hm.projections
  have hsub : (fun s => Prod.snd '' M s) ≤ L := by
    rintro s _ ⟨p, hp, rfl⟩
    exact (hb s (hM s hp)).2
  refine ⟨M, hM, hm, ?_, hf, fun s => congrFun (le_antisymm hsub (hL.2 hs.1 hsub)) s⟩
  rintro s _ ⟨p, hp, rfl⟩
  exact (hb s (hM s hp)).1

variable {I : Type} {u : S → I → I} {A : S → Set I}
  {U : S → Set (Ultrafilter I)} {Q : S → ι → Set (Ultrafilter I × Ultrafilter I)}

/-- Wersja dla βA. Każdy punkt starej rodziny można podnieść tak,
by jedna para należała do domknięć dla wszystkich testów naraz. -/
theorem exists_ultrafilterPairFamily (hU : MinimalFamily (liftAction u) U)
    (h : FamilyTests (diagonalAction (liftAction u)) (fun s => beta (A s) ×ˢ U s) Q) :
    ∃ V ≤ (fun s => beta (A s)), MinimalFamily (liftAction u) V ∧
      ∀ s, ∀ ν ∈ U s, ∃ η ∈ V s, ∀ i, (η, ν) ∈ closure (Q s i) := by
  have hc (t : S) : Continuous (liftAction u t) := by
    apply ultrafilterBasis_is_basis.continuous_iff.mpr
    rintro _ ⟨H, rfl⟩
    exact ultrafilter_isOpen_basic (u t ⁻¹' H)
  obtain ⟨M, hm, _, hb, hf, he⟩ := exists_minimalPairFamily hc
    (fun s => (ultrafilter_isClosed_basic (A s)).isCompact) hU h
  refine ⟨_, hb, hf, ?_⟩
  intro s ν hν
  rw [← he s] at hν
  obtain ⟨p, hp, rfl⟩ := hν
  exact ⟨p.1, mem_image_of_mem _ hp, mem_iInter.mp (hm s hp)⟩

end Publication9.Revision20261222
