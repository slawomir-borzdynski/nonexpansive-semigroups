module

public import Publication9.Revision20261222.PairFamilies
public import Publication9.Revision20261222.MinimalConvexFamilies
public import Publication9.Revision20261222.Trees
public import Publication9.WeakCurveLimits

/-! Lemat 3.5, krok 1, wiersze 293–307 w Main-2026-12-22.tex.
Konstrukcja rodziny par przy założeniu własności drzew dla ustalonego n. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X E : Type} [NormedAddCommGroup X] {C : Set X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n k m : ℕ}

/-- Test z wiersza 293. Słabo zwarty zbiór K zawiera cały obraz funkcji. -/
structure TreeTest (C : Set X) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) where
  f : C → E
  lip : ∀ x y, ‖f x - f y‖ ≤ (k : ℝ) * ‖(x : X) - y‖
  K : Set E
  compact : WeaklyCompact K
  values : ∀ x, f x ∈ K

namespace TreeTest

def value (F : TreeTest C E k) (ν : Ultrafilter C) : E :=
  (F.compact.exists_weak_ultrafilter_limit F.f F.values ν).choose

theorem limit (F : TreeTest C E k) (ν : Ultrafilter C) :
    WeakTendsto F.f (ν : Filter C) (F.value ν) := by
  exact (F.compact.exists_weak_ultrafilter_limit F.f F.values ν).choose_spec.2

/-- Wysokość drzewa i stała Lipschitza testu mogą się różnić. -/
def roots (F : TreeTest C E k) (n : ℕ) (ν : Ultrafilter C) : Prop :=
  ∀ H ∈ ν, HasTree univ (F.f '' H) (3 * Metric.diam C) n (F.value ν)

def precomp (F : TreeTest C E k) (g : C → C) (m : ℕ)
    (hg : ∀ x y, (k : ℝ) * ‖(g x : X) - g y‖ ≤ (m : ℝ) * ‖(x : X) - y‖) :
    TreeTest C E m where
  f := F.f ∘ g
  lip x y := (F.lip _ _).trans (hg x y)
  K := F.K
  compact := F.compact
  values x := F.values (g x)

variable (F : TreeTest C E k) (g : C → C)
  (hg : ∀ x y, (k : ℝ) * ‖(g x : X) - g y‖ ≤ (m : ℝ) * ‖(x : X) - y‖)

theorem value_map (ν : Ultrafilter C) :
    F.value (Ultrafilter.map g ν) = (F.precomp g m hg).value ν := by
  let : T2Space (WeakSpace ℝ E) := OAI.ReflexiveFixedPoints.weakSpaceT2Space
  have hl := F.limit (Ultrafilter.map g ν)
  rw [WeakTendsto, Ultrafilter.coe_map, Tendsto, Filter.map_map] at hl
  exact (toWeakSpace ℝ E).injective (tendsto_nhds_unique hl ((F.precomp g m hg).limit ν))

theorem roots_map {ν : Ultrafilter C} (h : (F.precomp g m hg).roots n ν) :
    F.roots n (Ultrafilter.map g ν) := by
  intro H hH
  rw [F.value_map g hg]
  have ht := h (g ⁻¹' H) (Ultrafilter.mem_map.mp hH)
  refine ht.mono Subset.rfl ?_ le_rfl
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨g x, hx, rfl⟩

end TreeTest

variable {S : Type} {A : S → Set X} {L : S → Set (Ultrafilter C)}

/-- Hipoteza dla ustalonej wysokości z wierszy 293–298. -/
def TreesAlong (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (L : S → Set (Ultrafilter C)) : Prop :=
  ∀ s, ∀ l : List (TreeTest C E n), ∃ ν ∈ L s, ∀ F ∈ l, F.roots n ν

/-- Zbiór Π_s(ℓ) przed domknięciem. -/
def TreePairTests (A : S → Set X) (L : S → Set (Ultrafilter C)) (n : ℕ) (s : S)
    (l : List (TreeTest C E (n + 1))) : Set (Ultrafilter C × Ultrafilter C) :=
  {p | p.1 ∈ beta (Subtype.val ⁻¹' A s) ∧ p.2 ∈ L s ∧
    ∀ F ∈ l, F.roots n p.1 ∧ ‖F.value p.1 - F.value p.2‖ ≤ Metric.diam C}

variable [NormedSpace ℝ X]

/-- Obie nierówności w postaci pomnożonej przez n+1, także gdy n = 0. -/
theorem exists_tree_contraction (n : ℕ) (hc : Convex ℝ C) (hb : Bornology.IsBounded C)
    {D : Set X} (hd : D ⊆ C) (hne : D.Nonempty) (hD : Convex ℝ D) :
    ∃ g : C → C, MapsTo g (Subtype.val ⁻¹' D) (Subtype.val ⁻¹' D) ∧
      (∀ x y, ((n + 1 : ℕ) : ℝ) * ‖(g x : X) - g y‖ ≤ (n : ℝ) * ‖(x : X) - y‖) ∧
      ∀ x, ((n + 1 : ℕ) : ℝ) * ‖(g x : X) - x‖ ≤ Metric.diam C := by
  obtain ⟨c, hcd⟩ := hne
  let r := (n : ℝ) / ((n + 1 : ℕ) : ℝ)
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hr : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) hn.le
  have hr1 : r ≤ 1 := (div_le_one hn).2 (Nat.cast_le.mpr (Nat.le_succ n))
  have he : ((n + 1 : ℕ) : ℝ) * r = n := mul_div_cancel₀ _ hn.ne'
  have he' : ((n + 1 : ℕ) : ℝ) * (1 - r) = 1 := by
    rw [mul_sub, mul_one, he, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
  have hmem {B : Set X} (hB : Convex ℝ B) (hcB : c ∈ B) {x : X} (hx : x ∈ B) :
      AffineMap.homothety c r x ∈ B := by
    rw [AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module]
    exact hB hcB hx (sub_nonneg.mpr hr1) hr (sub_add_cancel _ _)
  let g (x : C) : C := ⟨AffineMap.homothety c r (x : X), hmem hc (hd hcd) x.property⟩
  refine ⟨g, fun _ hx => hmem hD hcd hx, ?_, ?_⟩
  · intro x y
    change _ * ‖AffineMap.homothety c r (x : X) - AffineMap.homothety c r (y : X)‖ ≤ _
    rw [← dist_eq_norm, dist_homothety, Real.norm_of_nonneg hr, ← mul_assoc, he, dist_eq_norm]
  · intro x
    change _ * ‖AffineMap.homothety c r (x : X) - (x : X)‖ ≤ _
    rw [← dist_eq_norm, dist_comm, dist_self_homothety, Real.norm_of_nonneg (sub_nonneg.mpr hr1),
      ← mul_assoc, he', one_mul]
    exact Metric.dist_le_diam_of_mem hb (hd hcd) x.property

variable [Monoid S] {T : NonexpansiveAction S C}

theorem TreePairTests.nonempty (hc : Convex ℝ C) (hb : Bornology.IsBounded C)
    (hA : ClosedConvexFamily T A) (hs : L ≤ fun s => beta (Subtype.val ⁻¹' A s))
    (ht : TreesAlong E n L) (s : S) (l : List (TreeTest C E (n + 1))) :
    (TreePairTests A L n s l).Nonempty := by
  obtain ⟨g, hmap, hg, hd⟩ :=
    exists_tree_contraction n hc hb (hA.inside s) (hA.nonempty s) (hA.convex s)
  let pull (F : TreeTest C E (n + 1)) := F.precomp g n hg
  obtain ⟨ν, hν, hr⟩ := ht s (l.map pull)
  refine ⟨(Ultrafilter.map g ν, ν), ?_, hν, ?_⟩
  · change (Subtype.val ⁻¹' A s : Set C) ∈ Ultrafilter.map g ν
    rw [Ultrafilter.mem_map]
    exact mem_of_superset (show (Subtype.val ⁻¹' A s : Set C) ∈ ν from hs s hν) hmap
  · intro F hf
    refine ⟨F.roots_map g hg (hr (pull F) (List.mem_map_of_mem hf)), ?_⟩
    change ‖F.value (Ultrafilter.map g ν) - F.value ν‖ ≤ _
    rw [F.value_map g hg]
    exact norm_sub_le_of_weakTendsto ((pull F).limit ν) (F.limit ν)
      (Eventually.of_forall fun x => (F.lip (g x) x).trans (hd x))

theorem TreePairTests.family (hc : Convex ℝ C) (hb : Bornology.IsBounded C)
    (hA : ClosedConvexFamily T A) (hs : L ≤ fun s => beta (Subtype.val ⁻¹' A s))
    (hL : MinimalFamily (liftAction (onDomain T)) L) (ht : TreesAlong E n L) :
    FamilyTests (diagonalAction (liftAction (onDomain T)))
      (fun s => beta (Subtype.val ⁻¹' A s) ×ˢ L s) (TreePairTests (E := E) A L n) := by
  have hβ : CompactFamily (liftAction (onDomain T))
      (fun s => beta (Subtype.val ⁻¹' A s)) := by
    refine beta_compactFamily (A := fun s => Subtype.val ⁻¹' A s) ?_ ⟨?_, ?_⟩
    · intro s
      obtain ⟨x, hx⟩ := hA.nonempty s
      exact ⟨⟨x, hA.inside s hx⟩, hx⟩
    · exact fun s t _ hx => hA.subset s t hx
    · exact fun s t _ hx => hA.maps s t hx
  refine ⟨TreePairTests.nonempty hc hb hA hs ht, fun _ _ _ hp => ⟨hp.1, hp.2.1⟩,
    ?_, ?_, ?_⟩
  · intro s l k
    refine ⟨l ++ k, ?_, ?_⟩
    · exact fun _ hp => ⟨hp.1, hp.2.1, fun F hf => hp.2.2 F (List.mem_append_left _ hf)⟩
    · exact fun _ hp => ⟨hp.1, hp.2.1, fun F hf => hp.2.2 F (List.mem_append_right _ hf)⟩
  · intro s t l p hp
    exact ⟨hβ.subset s t hp.1, hL.1.subset s t hp.2.1, hp.2.2⟩
  · intro s t l
    let g := onDomain T t
    have hg (x y : C) : ((n + 1 : ℕ) : ℝ) * ‖(g x : X) - g y‖ ≤
        ((n + 1 : ℕ) : ℝ) * ‖(x : X) - y‖ :=
      mul_le_mul_of_nonneg_left (T.nonexpansive t _ x.property _ y.property) (Nat.cast_nonneg _)
    refine ⟨l.map (fun F => F.precomp g (n + 1) hg), ?_⟩
    intro p hp
    refine ⟨hβ.maps s t hp.1, hL.1.maps s t hp.2.1, ?_⟩
    intro F hf
    obtain ⟨hr, hd⟩ := hp.2.2 _ (List.mem_map_of_mem (f := fun F => F.precomp g (n + 1) hg) hf)
    refine ⟨F.roots_map g hg hr, ?_⟩
    change ‖F.value (Ultrafilter.map g p.1) - F.value (Ultrafilter.map g p.2)‖ ≤ _
    rw [F.value_map g hg, F.value_map g hg]
    exact hd

/-- Pierwszy rzut z wiersza 307 i wspólne podniesienie dla wszystkich list. -/
theorem exists_treePairFamily (hc : Convex ℝ C) (hb : Bornology.IsBounded C)
    (hA : ClosedConvexFamily T A) (hs : L ≤ fun s => beta (Subtype.val ⁻¹' A s))
    (hL : MinimalFamily (liftAction (onDomain T)) L) (ht : TreesAlong E n L) :
    ∃ V ≤ (fun s => beta (Subtype.val ⁻¹' A s)), MinimalFamily (liftAction (onDomain T)) V ∧
      ∀ s, ∀ ν ∈ L s, ∃ η ∈ V s, ∀ l : List (TreeTest C E (n + 1)),
        (η, ν) ∈ closure (TreePairTests A L n s l) := by
  exact exists_ultrafilterPairFamily hL (TreePairTests.family hc hb hA hs hL ht)

end Publication9.Revision20261222
