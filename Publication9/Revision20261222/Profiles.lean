module

public import Publication9.Revision20261222.Families
public import Publication9.Revision20261222.Convex
public import Publication9.SequenceProfileRadius

/-! Lemat 3.1 z Main-2026-12-22.tex i jego wersja dla rodzin ciągów.
Promień i granice limsup pochodzą z wcześniejszej formalizacji. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {S X Y : Type} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} {T : NonexpansiveAction S C}

/-- Zasada stałości dla profili na rodzinie minimalnej. Wystarczą nierówności
przesunięcia na odpowiednich składowych, bez niezmienniczości L₁. -/
theorem constant_profiles [TopologicalSpace Y] [T2Space Y]
    {a : S → Y → Y} {L : S → Set Y} (hL : MinimalFamily a L)
    (hact : ∀ s, Continuous (a s)) (hone : ∀ y, a 1 y = y)
    (hmul : ∀ s t y, a (s * t) y = a s (a t y))
    (hlift : ∀ s t, a t '' L (s * t) = L s)
    (hne : C.Nonempty) (hclosed : IsClosed C) (hmin : MinimalInvariant T)
    (f : Y → X → ℝ) (hcont : ∀ p, Continuous (fun w => f w p))
    (hcts : ∀ w, Continuous (f w)) (hconv : ∀ w, ConvexOn ℝ C (f w))
    (hshift : ∀ s w, w ∈ L s → ∀ p ∈ C, f (a s w) (T.map s p) ≤ f w p) :
    ∃ r : ℝ, ∀ w ∈ L 1, ∀ p ∈ C, f w p = r := by
  have H : CompactFamily a L := hL.1
  have sub (s : S) : L s ⊆ L 1 := by simpa only [mul_one] using H.subset s 1
  have lift (s : S) : a s '' L s = L 1 := by simpa only [one_mul] using hlift 1 s
  -- Minimalność dziedziny stosujemy bezpośrednio do podpoziomic maksimum.
  have propagate (p : X) (hp : p ∈ C) (r : ℝ) (hr : ∀ w ∈ L 1, f w p ≤ r) :
      ∀ q ∈ C, ∀ w ∈ L 1, f w q ≤ r := by
    let V := {q | q ∈ C ∧ ∀ w ∈ L 1, f w q ≤ r}
    have hcl : IsClosed V := by
      have eq : V = C ∩ ⋂ w ∈ L 1, {q | f w q ≤ r} := by ext; simp [V]
      rw [eq]
      exact hclosed.inter (isClosed_biInter fun w _ => isClosed_le (hcts w) continuous_const)
    have hcv : Convex ℝ V := by
      intro x hx y hy u v hu hv huv
      obtain ⟨z, _⟩ := H.nonempty 1
      refine ⟨(hconv z).1 hx.1 hy.1 hu hv huv, ?_⟩
      intro w hw
      exact ((hconv w).convex_le r ⟨hx.1, hx.2 w hw⟩ ⟨hy.1, hy.2 w hw⟩ hu hv huv).2
    have hi : Invariant T V := by
      intro s q hq
      refine ⟨T.mapsTo s hq.1, ?_⟩
      intro w hw
      rw [← lift s] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      exact (hshift s z hz q hq.1).trans (hq.2 z (sub s hz))
    have heq : V = C := hmin V (fun _ hx => hx.1) ⟨p, hp, hr⟩ hcl hcv hi
    exact fun q hq => (show q ∈ V from heq.symm ▸ hq).2
  obtain ⟨p₀, hp₀⟩ := hne
  have maxAt (p : X) := (H.compact 1).exists_isMaxOn (H.nonempty 1) (hcont p).continuousOn
  obtain ⟨w₀, hw₀, hmax⟩ := maxAt p₀
  let r := f w₀ p₀
  have upper (w : Y) (hw : w ∈ L 1) (p : X) (hp : p ∈ C) : f w p ≤ r :=
    propagate p₀ hp₀ r (fun _ h => hmax h) p hp w hw
  have att (p : X) (hp : p ∈ C) : ∃ w ∈ L 1, f w p = r := by
    obtain ⟨w, hw, h⟩ := maxAt p
    exact ⟨w, hw, le_antisymm (upper w hw p hp)
      (propagate p hp (f w p) (fun _ hz => h hz) p₀ hp₀ w₀ hw₀)⟩
  obtain ⟨w, hw, hflat⟩ := exists_constant_of_compact_max ⟨p₀, hp₀⟩ (H.compact 1)
    f r (fun p _ => (hcont p).continuousOn) (fun z _ => hconv z) upper att
  -- Płaskość po przesunięciu definiuje mniejszą rodzinę.
  let M (s : S) := {z | z ∈ L s ∧ ∀ p ∈ C, f (a s z) p = r}
  have hM : CompactFamily a M := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro s t z hz
      have ht := H.subset s t hz.1
      have hs := H.maps s t hz.1
      refine ⟨ht, fun p hp => le_antisymm (upper _ (sub s hs) p hp) ?_⟩
      have h := hshift s _ hs p hp
      rw [← hmul, hz.2 _ (T.mapsTo s hp)] at h
      exact h
    · intro s t z hz
      exact ⟨H.maps s t hz.1, fun p hp => by rw [← hmul]; exact hz.2 p hp⟩
    · intro s
      obtain ⟨z, hz, heq⟩ := (show w ∈ a s '' L s by rw [lift]; exact hw)
      exact ⟨z, hz, fun p hp => by rw [heq]; exact hflat p hp⟩
    · intro s
      have eq : M s = L s ∩ ⋂ p ∈ C, {z | f (a s z) p = r} := by ext; simp [M]
      rw [eq]
      exact (H.compact s).inter_right (isClosed_biInter fun p _ =>
        isClosed_eq ((hcont p).comp (hact s)) continuous_const)
  have heq : L = M := Minimal.eq_of_ge hL hM (fun _ _ hz => hz.1)
  refine ⟨r, fun z hz p hp => ?_⟩
  have hm : z ∈ M 1 := (congrFun heq 1).subset hz
  simpa only [hone] using hm.2 p hp

/-- βA jako domknięto-otwarty podzbiór ultrafiltrów na zbiorze indeksów. -/
def beta {I : Type} (A : Set I) : Set (Ultrafilter I) := {w | A ∈ w}

variable {I : Type} {b : S → I → I}

def liftAction (b : S → I → I) (s : S) : Ultrafilter I → Ultrafilter I :=
  Ultrafilter.map (b s)

theorem beta_compactFamily {A : S → Set I} (hn : ∀ s, (A s).Nonempty)
    (hA : FamilyLaws b A) : CompactFamily (liftAction b) (fun s => beta (A s)) := by
  refine ⟨⟨?_, ?_⟩, ?_, fun s => (ultrafilter_isClosed_basic (A s)).isCompact⟩
  · intro s t w hw
    exact mem_of_superset (show A (s * t) ∈ w from hw) (hA.subset s t)
  · intro s t w hw
    change A s ∈ Ultrafilter.map (b t) w
    rw [Ultrafilter.mem_map]
    exact mem_of_superset (show A (s * t) ∈ w from hw) (hA.maps s t)
  · intro s
    obtain ⟨i, hi⟩ := hn s
    exact ⟨pure i, Ultrafilter.mem_pure.mpr hi⟩

/-- Uogólniona wersja Goebla–Karlovitza. Ta sama rodzina obsługuje wszystkie
zgodne z działaniem układy ciągów, niezależnie od zbioru indeksów I. -/
theorem generalized_goebel [Nonempty I] (hLR : LeftReversible S)
    (hb1 : ∀ i, b 1 i = i) (hbmul : ∀ s t i, b (s * t) i = b s (b t i))
    (hne : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hmin : MinimalInvariant T) {L : S → Set (Ultrafilter I)}
    (hL : MinimalFamily (liftAction b) L) :
    (∀ s t, liftAction b t '' L (s * t) = L s) ∧
    ∀ u : I → ℕ → X, (∀ i n, u i n ∈ C) →
      (∀ s i n, u (b s i) n = T.map s (u i n)) →
      IsLeast {R : ℝ | ∃ c ∈ C, ∀ p ∈ C, dist c p ≤ R} (relativeChebyshevRadius C) ∧
      ∀ w ∈ L 1, ∀ p ∈ C,
        Tendsto (fun i => sequenceDistance (u i) p) (w : Filter I)
          (𝓝 (relativeChebyshevRadius C)) := by
  have hact (s : S) : Continuous (liftAction b s) := by
    apply ultrafilterBasis_is_basis.continuous_iff.mpr
    rintro _ ⟨U, rfl⟩
    exact ultrafilter_isOpen_basic (b s ⁻¹' U)
  have he (w : Ultrafilter I) : liftAction b 1 w = w := by
    have e : b 1 = id := funext hb1
    rw [liftAction, e, Ultrafilter.map_id]
  have hm (s t : S) (w : Ultrafilter I) :
      liftAction b (s * t) w = liftAction b s (liftAction b t w) := by
    have e : b (s * t) = b s ∘ b t := funext (hbmul s t)
    simp only [liftAction, Ultrafilter.map_map, e]
  have hlift := MinimalFamily.image_eq hL hLR hact hm
  refine ⟨hlift, ?_⟩
  intro u hu hequiv
  obtain ⟨F⟩ := exists_sequenceDistanceFamily hw.isBounded u hu
  have shift (s : S) (w : Ultrafilter I) (_ : w ∈ L s) (p : X) (hp : p ∈ C) :
      F.profile (liftAction b s w) (T.map s p) ≤ F.profile w p := by
    have ht := F.tendsto (liftAction b s w) (T.map s p)
    rw [liftAction, Ultrafilter.coe_map, Tendsto, Filter.map_map] at ht
    apply le_of_tendsto_of_tendsto
      (show Tendsto (fun i => sequenceDistance (u (b s i)) (T.map s p)) (w : Filter I)
        (𝓝 (F.profile (liftAction b s w) (T.map s p))) from ht) (F.tendsto w p)
    refine Eventually.of_forall fun i => ?_
    have hb : atTop.IsBoundedUnder (· ≤ ·) (fun n => dist p (u i n)) := by
      refine ⟨Metric.diam C, ?_⟩
      change ∀ᶠ n in atTop, dist p (u i n) ≤ Metric.diam C
      exact Eventually.of_forall fun n => Metric.dist_le_diam_of_mem hw.isBounded hp (hu i n)
    exact limsup_le_limsup (Eventually.of_forall fun n => by
      change dist (T.map s p) (u (b s i) n) ≤ dist p (u i n)
      rw [hequiv, dist_eq_norm, dist_eq_norm]
      exact T.nonexpansive s p hp (u i n) (hu i n))
      (isCoboundedUnder_le_of_le atTop (fun n => dist_nonneg)) hb
  obtain ⟨r, hr⟩ := constant_profiles hL hact he hm hlift hne hw.isClosed hmin
    F.profile F.continuous (fun w => (F.lipschitz w).continuous)
    (fun w => (F.convex w).subset (subset_univ C) hc) shift
  obtain ⟨w₀, hw₀⟩ := hL.1.nonempty 1
  have heq := F.radius_eq_of_constant hne hw hu w₀ r (hr w₀ hw₀)
  obtain ⟨c, hc', hcen⟩ := F.exists_center_of_constant hw hu w₀ r (hr w₀ hw₀)
  rw [← heq]
  refine ⟨⟨⟨c, hc', hcen⟩, ?_⟩, ?_⟩
  · rintro R ⟨p, hp, hR⟩
    rw [← hr w₀ hw₀ p hp]
    exact le_of_tendsto (F.tendsto w₀ p) (Eventually.of_forall fun i =>
      sequenceDistance_le hw.isBounded (u i) (hu i) p R (fun n => hR _ (hu i n)))
  · intro w hw' p hp
    rw [← hr w hw' p hp]
    exact F.tendsto w p

/-- Działanie ograniczone do typu punktów dziedziny. -/
def onDomain (T : NonexpansiveAction S C) (s : S) (x : C) : C :=
  ⟨T.map s x, T.mapsTo s x.property⟩

/-- Lemat 3.1 po dołączeniu jedynki, jak na początku §3. Wniosek o profilu
obowiązuje dla każdej rodziny minimalnej, nawet bez podania ograniczeń A. -/
theorem flat_distance_profiles (hLR : LeftReversible S)
    (hne : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hmin : MinimalInvariant T) (h1 : ∀ x ∈ C, T.map 1 x = x)
    (A : S → Set C) (hn : ∀ s, (A s).Nonempty) (hA : FamilyLaws (onDomain T) A) :
    (∃ L ≤ (fun s => beta (A s)), MinimalFamily (liftAction (onDomain T)) L) ∧
    ∀ L, MinimalFamily (liftAction (onDomain T)) L →
      (∀ s t, liftAction (onDomain T) t '' L (s * t) = L s) ∧
      IsLeast {R : ℝ | ∃ c ∈ C, ∀ p ∈ C, dist c p ≤ R} (relativeChebyshevRadius C) ∧
      ∀ w ∈ L 1, ∀ p ∈ C,
        Tendsto (fun x : C => ‖(x : X) - p‖) (w : Filter C)
          (𝓝 (relativeChebyshevRadius C)) := by
  let : Nonempty C := hne.to_subtype
  refine ⟨exists_minimalFamily (beta_compactFamily hn hA), ?_⟩
  intro L hL
  have he (x : C) : onDomain T 1 x = x := Subtype.ext (h1 _ x.property)
  have hm (s t : S) (x : C) : onDomain T (s * t) x = onDomain T s (onDomain T t x) :=
    Subtype.ext (T.mul_apply s t x x.property)
  obtain ⟨hlift, h⟩ := generalized_goebel hLR he hm hne hw hc hmin hL
  obtain ⟨hcenter, hlim⟩ := h (fun x _ => (x : X)) (fun x _ => x.property) (fun _ _ _ => rfl)
  refine ⟨hlift, hcenter, ?_⟩
  intro w hw p hp
  simpa only [sequenceDistance, limsup_const, dist_eq_norm, norm_sub_rev] using hlim w hw p hp

end Publication9.Revision20261222
