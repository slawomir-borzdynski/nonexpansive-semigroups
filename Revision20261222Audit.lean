module

import Publication9.Revision20261222
import Lean.Util.CollectAxioms

/-! Sprawdzenie 2.1, definicji 2.2, kryteriów po niej, lematu 2.3
z następującą po nim lokalizacją na ciągu oraz 3.1 wraz z wyborem A, sumą L
i profilem obrazu (3.3), definicji 3.2, (3.6) oraz lematów 3.3–3.4
i lematu 3.5 oraz definicji 4.1, lematu 4.2, twierdzenia 4.3, wniosku 4.4,
uwag 4.5–4.6 i argumentu od normy AUS oraz przykładu c₀ z propozycji 4.7
oraz lematu 4.8 i wiersza 513 oraz wierszy 516–518 i 523–528 propozycji 4.9 z Main-2026-12-22.tex
oraz trwałości RNP i lematu 4.2 dla NS_RNP z wiersza 537
oraz stabilności RNP dla sum względem G i propozycji 4.9 dla NS_RNP z wierszy 537–541
oraz przykładu 4.10 z wierszy 547–569
i przykładu 4.11 z wierszy 572–611.
Oraz sum ℓ_p z wierszy 36 i 497 i krótkich wniosków z wierszy 31–37, 49–51, 81 i 103.
Oraz krzywej w H₀ z akapitu po przykładzie 4.11, dodanego do Main.tex po tej migawce.
Oraz uwag 4.5–4.6 i braku skończonego pokrycia w 4.11 dla różnych czynników
i zbioru H w c₀ z redakcji z 25 XII 2026.
R115 obejmuje też uogólniony lemat Goebla–Karlovitza, jego wersję dla
ciągów przybliżonych punktów stałych i przypadek jednego odwzorowania.
Z katalogu projektu uruchomić ./scripts/lean.sh lake env lean Revision20261222Audit.lean.
-/
open Set Filter Topology
namespace Publication9.Revision20261222

-- Rodzina funkcji z topologią zbieżności punktowej.
example {V : Type} [AddCommGroup V] [Module ℝ V]
    {K : Set V} (hne : K.Nonempty) (F : Set (V → ℝ)) (hF : IsCompact F)
    (hc : ∀ f ∈ F, ConvexOn ℝ K f) (r : ℝ)
    (hm : ∀ p ∈ K, IsGreatest ((fun f : V → ℝ => f p) '' F) r) :
    ∃ f ∈ F, ∀ p ∈ K, f p = r := by
  exact exists_constant_of_compact_max hne hF (fun f => f) r
    (fun p _ => (continuous_apply p).continuousOn) hc
    (fun f hf p hp => (hm p hp).2 ⟨f, hf, rfl⟩) (fun p hp => (hm p hp).1)

-- W 2.1(b) przestrzeń jest czysto algebraiczna.
example {V : Type} [AddCommGroup V] [Module ℝ V] {K : Set V} (hK : Convex ℝ K)
    {φ : V → ℝ} {c : ℝ} (hφ : ConvexOn ℝ (affineSpan ℝ K : Set V) φ)
    (hc : ∀ x ∈ K, φ x = c) : ∀ y ∈ affineSpan ℝ K, c ≤ φ y :=
  fun _ hy => le_on_affineSpan_of_constant hK hφ hc hy

variable {S X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X}

-- Zastosowanie do funkcji wypukłej i ciągłej w całej przestrzeni.
example (hC : Convex ℝ C) {φ : X → ℝ} {c : ℝ} (hφ : ConvexOn ℝ univ φ)
    (hc : ∀ x ∈ C, φ x = c) (hcont : Continuous φ) :
    ∀ y ∈ closure (affineSpan ℝ C : Set X), c ≤ φ y :=
  fun _ hy => le_on_closure_affineSpan_of_constant hC
    (hφ.subset (subset_univ _) (affineSpan ℝ C).convex) hc hcont.continuousOn hy

-- Lemat 3.1 dla sieci po dowolnym niepustym zbiorze skierowanym.
-- Rodzina L jest ustalona przed wyborem indeksów i odwzorowań.
example [Monoid S] {I : Type} [Nonempty I] {b : S → I → I}
    (hLR : LeftReversible S) (hb1 : ∀ i, b 1 i = i)
    (hbmul : ∀ s t i, b (s * t) i = b s (b t i))
    (hne : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (T : NonexpansiveAction S C) (hmin : MinimalInvariant T)
    {A : S → Set I} (hn : ∀ s, (A s).Nonempty) (hA : FamilyLaws b A) :
    ∃ L ≤ (fun s => beta (A s)), MinimalFamily (liftAction b) L ∧
      (∀ s t, liftAction b t '' L (s * t) = L s) ∧
      ∀ (J : Type) [Preorder J] [IsDirectedOrder J] [Nonempty J] (φ : J → I → X),
        (∀ j i, φ j i ∈ C) →
        (∀ s i, Tendsto (fun j => ‖φ j (b s i) - T.map s (φ j i)‖) atTop (𝓝 0)) →
        ∀ w ∈ L 1, ∀ p ∈ C,
          Tendsto (fun i => limsup (fun j => ‖φ j i - p‖) atTop) (w : Filter I)
            (𝓝 (relativeChebyshevRadius C)) := by
  obtain ⟨⟨L, hsub, hL⟩, h⟩ := generalized_goebel_karlovitz hLR hb1 hbmul hne hw hc hmin hn hA
  exact ⟨L, hsub, hL, (h L hL).1, fun J _ _ _ => (h L hL).2 J atTop⟩

-- Działanie przez przesunięcia daje wariant ciągowy. Równość obrazów
-- dotyczy składowych L (s * t), bez zakładania niezmienniczości L 1.
example [Monoid S] (hLR : LeftReversible S)
    (hne : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (T : NonexpansiveAction S C) (hmin : MinimalInvariant T)
    {L : S → Set (Ultrafilter S)} (hL : MinimalFamily (LeftTranslate (S := S)) L) :
    ∀ u : ℕ → X, (∀ n, u n ∈ C) → ∀ w ∈ L 1, ∀ p ∈ C,
      Tendsto (fun s => limsup (fun n => ‖T.map s (u n) - p‖) atTop)
        (w : Filter S) (𝓝 (relativeChebyshevRadius C)) := by
  intro u hu w hw' p hp
  have h := generalized_goebel (b := fun s i : S => s * i) hLR one_mul mul_assoc
    hne hw hc hmin hL
  have ht := (h.2 (fun i n => T.map i (u n)) (fun i n => T.mapsTo i (hu n))
    (fun s t n => T.mul_apply s t _ (hu n))).2 w hw' p hp
  simpa only [sequenceDistance, dist_eq_norm, norm_sub_rev] using ht

-- Pełne kwantyfikatory 3.1 dla półgrupy po dołączeniu jedynki.
-- Warunki na A nie wymagają domkniętości, wypukłości ani minimalności.
example [Semigroup S] (hLR : LeftReversible S)
    (hne : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (T : NonexpansiveAction S C) (hmin : MinimalInvariant T)
    (A : WithOne S → Set C) (hn : ∀ s, (A s).Nonempty)
    (hsub : ∀ s t, A (s * t) ⊆ A t)
    (hmaps : ∀ s t, MapsTo (onDomain (adjoinIdentity T) t) (A (s * t)) (A s)) :
    let a := liftAction (onDomain (adjoinIdentity T))
    (∃ L ≤ (fun s => beta (A s)), MinimalFamily a L) ∧
    ∀ L ≤ (fun s => beta (A s)), MinimalFamily a L →
      (∀ s t, a t '' L (s * t) = L s) ∧
      IsLeast {R : ℝ | ∃ c ∈ C, ∀ p ∈ C, dist c p ≤ R} (relativeChebyshevRadius C) ∧
      ∀ w ∈ L 1, ∀ p ∈ C, Tendsto (fun x : C => ‖(x : X) - p‖) (w : Filter C)
        (𝓝 (relativeChebyshevRadius C)) := by
  obtain ⟨hex, h⟩ := flat_distance_profiles (withOne_leftReversible hLR) hne hw hc
    (minimal_adjoinIdentity hmin) (fun _ _ => rfl) A hn ⟨hsub, hmaps⟩
  exact ⟨hex, fun L _ hL => h L hL⟩

-- Po dołączeniu jedynki wybieramy A, po czym bierzemy sumę dla tego samego A.
example [Semigroup S] (hLR : LeftReversible S)
    (hne : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (T : NonexpansiveAction S C) (hmin : MinimalInvariant T) :
    let T' := adjoinIdentity T
    ∃ A, Minimal (ClosedConvexFamily T') A ∧
      let L := minimalProfileUnion T' A
      (∀ s, (L s).Nonempty) ∧ (∀ s, L s ⊆ beta (Subtype.val ⁻¹' A s)) ∧
      (∀ s t, L (s * t) ⊆ L t) ∧
      (∀ s t, liftAction (onDomain T') t '' L (s * t) = L s) ∧
      ∀ w ∈ L 1, ∀ p ∈ C, Tendsto (fun x : C => ‖(x : X) - p‖) (w : Filter C)
        (𝓝 (relativeChebyshevRadius C)) := by
  obtain ⟨A, hA⟩ := exists_minimal_convex_family (adjoinIdentity T) hne hw hc
  have hL := minimalProfileUnion_profiles (withOne_leftReversible hLR) hne hw hc
    (minimal_adjoinIdentity hmin) (fun _ _ => rfl) hA.prop
  exact ⟨A, hA, hL.nonempty, hL.support, hL.subset, hL.image_eq, hL.profile 1⟩

-- Oszacowanie w innej przestrzeni docelowej oraz pełne (3.3) dla T_d h.
section
variable [Monoid S] {T : NonexpansiveAction S C} {A : S → Set X}
    {L : S → Set (Ultrafilter C)} {d : S} {k : ℝ}

omit [NormedSpace ℝ X] in
example {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hL : ProfileFamily T A L) (U : C → Y)
    (hlip : ∀ b x : C, ‖U b - U x‖ ≤ k * ‖(b : X) - x‖)
    (hw : WeaklyCompact (imageHull U)) (ν : Ultrafilter C) (hν : ν ∈ L d)
    (y : Y) (hy : y ∈ closure (convexHull ℝ (range U))) :
    ∃ R ≤ k * relativeChebyshevRadius C,
      Tendsto (fun b => ‖U b - y‖) (ν : Filter C) (𝓝 R) :=
  image_profile_le hL U hlip
    (hw.isBounded.subset ((subset_convexHull ℝ _).trans subset_closure)) hν hy

example (hL : ProfileFamily T A L) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (c : C) (hk : 0 < k) (hk1 : k ≤ 1) (d : S) :
    let U := fun b : C => T.map d ((1 - k) • (c : X) + k • (b : X))
    imageHull U ⊆ C ∧ WeaklyCompact (imageHull U) ∧
    (∀ b x : C, ‖U b - U x‖ ≤ k * ‖(b : X) - x‖) ∧
    ∀ ν ∈ L d, ∀ y ∈ imageHull U,
      Tendsto (fun b => ‖U b - y‖) (ν : Filter C) (𝓝 (k * relativeChebyshevRadius C)) := by
  obtain ⟨hsub, hU⟩ := homothety_image_profile hL hw hc c hk hk1 d
  have heq : homothetyImage T d c k =
      fun b : C => T.map d ((1 - k) • (c : X) + k • (b : X)) := by
    funext b
    rw [homothetyImage, AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module]
  rw [heq] at hsub hU
  exact ⟨hsub, hU.compact, hU.lipschitz, hU.profile⟩

end

-- Definicja 3.2 i obie części (3.6) w przestrzeni różnic obrazu.
section
variable [Monoid S] {T : NonexpansiveAction S C} {A : S → Set X}
    {L : S → Set (Ultrafilter C)}

omit [NormedSpace ℝ X] in
example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hL : ProfileFamily T A L) {Q : C → E} (D : IncrementRepresentation L Q) :
    (∀ x, Q x ∈ D.K) ∧ (∀ x y, ‖Q x - Q y‖ ≤ ‖(x : X) - y‖) ∧
      ∀ x, ‖Q x‖ ≤ relativeChebyshevRadius C :=
  ⟨D.mem_compact, D.nonexpansive_limit, D.norm_le hL⟩

omit [NormedSpace ℝ X] in
example {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hL : ProfileFamily T A L) {d : S} {k : ℝ} {U : C → Y} (hU : HasImageProfile L d k U) :
    let E₀ := differenceSpan (imageHull U)
    let 𝒬 := increments E₀ L
    (𝒬 d).Nonempty ∧ ∀ s t, 𝒬 t ∪ (fun Q => Q ∘ onDomain T t) '' 𝒬 s ⊆ 𝒬 (s * t) :=
  ⟨increments_nonempty hL hU, increments_action _ hL⟩

-- Wszystkie części 3.3 dla jednego wyboru rodziny Qᵢ. Porównujemy także
-- kombinacje różnej długości, bez założenia zgodności punktów xᵢ.
open IncrementRepresentation in
example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hL : ProfileFamily T A L) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    {Q : C → E} (D : IncrementRepresentation L Q) {s : S} (he : Escapes L s Q)
    {n : ℕ} (w : Weights n) (x : Fin n → C) :
    Q (barycenter hc w x) = ∑ i, w.val i • D.piece hc w x i (x i) ∧
    ∀ i, D.piece hc w x i ∈ increments E L s ∧
      Continuous (fun v : Weights n => v.val i • D.boundedPiece hc v x i hw.isBounded) ∧
      (∀ y, D.boundedPiece hc w x i hw.isBounded y = D.piece hc w x i y) ∧
      ∀ {m : ℕ} (v : Weights m) (p : Fin m → C) (k : Fin m), i.val = k.val →
        (∀ (j : Fin n) (l : Fin m), j.val = l.val → j ≤ i → w.val j = v.val l) →
        (∀ (j : Fin n) (l : Fin m), j.val = l.val → j < i → x j = p l) →
        D.piece hc w x i = D.piece hc v p k :=
  ⟨D.splitting hc w x, fun i => ⟨D.piece_mem hc w x i hL he,
    D.continuous_weighted hc x i hw.isBounded, fun _ => rfl,
    fun v p k => D.piece_congr hc w x i v p k⟩⟩

end

-- R46–R48 w jednym zastosowaniu, od półgrupy do przyrostu dla T_d h.
example [Semigroup S] (hLR : LeftReversible S) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (T : NonexpansiveAction S C) (hmin : MinimalInvariant T) (c : C)
    {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (d : WithOne S) :
    let T' := adjoinIdentity T
    let E₀ := differenceSpan (imageHull (homothetyImage T' d c k))
    ∃ A, Minimal (ClosedConvexFamily T') A ∧
      let L := minimalProfileUnion T' A
      ∃ Q ∈ increments E₀ L d, (∀ x, ‖Q x‖ ≤ relativeChebyshevRadius C) ∧
        ∀ ν ∈ L d, ∀ z : E₀, ∃ R ≥ relativeChebyshevRadius C,
          Tendsto (fun b => ‖Q b - z‖) (ν : Filter C) (𝓝 R) := by
  have hn : C.Nonempty := ⟨c, c.property⟩
  obtain ⟨A, hA⟩ := exists_minimal_convex_family (adjoinIdentity T) hn hw hc
  have hL := minimalProfileUnion_profiles (withOne_leftReversible hLR) hn hw hc
    (minimal_adjoinIdentity hmin) (fun _ _ => rfl) hA.prop
  obtain ⟨_, hU⟩ := homothety_image_profile hL hw hc c hk hk1 d
  obtain ⟨Q, hQ⟩ := increments_nonempty hL hU
  obtain ⟨D⟩ := hQ.1
  exact ⟨A, hA, Q, hQ, D.norm_le hL, hQ.2⟩

-- Definicja 2.2 z rozpisanym przekrojem, wspólnym N i ścisłą nierównością.
example [CompleteSpace X] (h : HasRNP X) (D : Set X) (hne : D.Nonempty)
    (hb : Bornology.IsBounded D) (ε : ℝ) (he : 0 < ε) :
    ∃ (f : StrongDual ℝ X) (a : ℝ), {x ∈ D | a < f x}.Nonempty ∧
      ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ v : List ℕ → X,
        IsTree {x ∈ D | a < f x} (1 / (n : ℝ)) n v →
        ∃ τ : List ℕ, τ.length = n ∧ ‖v τ - v []‖ < ε := by
  obtain ⟨_, ⟨hn, f, a, rfl⟩, N, hN, ht⟩ := hasStar_of_rnp h D hne hb ε he
  exact ⟨f, a, hn, N, hN, ht⟩

-- Wysokość zero. Korzeń jest zarazem liściem.
example (D L : Set X) (δ : ℝ) (x : X) : HasTree D L δ 0 x ↔ x ∈ D ∩ L := by
  constructor
  · intro h
    obtain ⟨v, rfl, ht, hl⟩ := hasTree_iff.mp h
    exact ⟨ht.mem [] le_rfl, hl [] rfl⟩
  · exact fun h => .leaf h.1 h.2

-- Najpierw dane są tylko ograniczenia na liście. Domknięcie, przycinanie
-- i obraz liniowy zachowują wysokość oraz odpowiedni warunek na liście.
example {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D L V : Set X} {δ : ℝ} {n : ℕ} {x : X}
    (h : HasTree univ L δ n x) (hD : IsClosed (toWeakSpace ℝ X '' D))
    (hl : L ⊆ D) (ho : IsOpen (toWeakSpace ℝ X '' V)) (hx : x ∈ V)
    (f : X →L[ℝ] Y) : x ∈ D ∧ HasTree (f '' (D ∩ V)) (f '' L) (‖f‖ * δ) n (f x) := by
  have hd : HasTree D L δ n x := (h.inter_of_leaves hD hl).mono inter_subset_right
    Subset.rfl le_rfl
  exact ⟨hd.root_mem, (hd.prune ho hx).map f⟩

-- Wersja rekurencyjna wyklucza również równość z ε na wszystkich liściach.
example (h : HasStar X) (D : Set X) (hne : D.Nonempty) (hb : Bornology.IsBounded D)
    (ε : ℝ) (he : 0 < ε) :
    ∃ A, IsSlice D A ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ x : X, ¬ HasTree A {y | ε ≤ ‖y - x‖} (1 / (n : ℝ)) n x :=
  hasStarOn_iff_no_far_tree.mp (h D hne hb ε he)

-- Redukcja nie nakłada na wyjściowy zbiór ani wypukłości, ani domkniętości.
example (h : ∀ D : Set X, D.Nonempty → Bornology.IsBounded D → IsClosed D → Convex ℝ D →
    ∀ ε : ℝ, 0 < ε → HasStarOn D ε) (D : Set X) (hn : D.Nonempty)
    (hb : Bornology.IsBounded D) (ε : ℝ) (he : 0 < ε) : HasStarOn D ε :=
  hasStar_of_closed_convex_test h D hn hb ε he

-- Hipoteza z akapitu o Slice PCP dla dowolnych niepustych ograniczonych D.
example (h : ∀ D : Set X, D.Nonempty → Bornology.IsBounded D →
    ∀ ε : ℝ, 0 < ε → ∃ A, IsSlice D A ∧ ∀ x ∈ A, ∃ V ∈ 𝓝 (toWeakSpace ℝ X x),
      Metric.diam (D ∩ (toWeakSpace ℝ X) ⁻¹' V) < ε) : HasStar X :=
  hasStar_of_small_weak_neighborhoods (fun D hn hb _ _ => h D hn hb)

-- Wniosek o liściu dotyczy oryginalnego indeksowania, także przy dowolnej granicy kroku.
example {D : Set X} (hb : Bornology.IsBounded D) {n : ℕ} {δ ε : ℝ}
    {v : List ℕ → X} (ht : IsTree D δ n v)
    {V : Set (WeakSpace ℝ X)} (ho : IsOpen V) (hx : toWeakSpace ℝ X (v []) ∈ V)
    (hd : Metric.diam (D ∩ (toWeakSpace ℝ X) ⁻¹' V) < ε) :
    ∃ τ : List ℕ, τ.length = n ∧ ‖v τ - v []‖ < ε :=
  ht.exists_leaf_of_small_weak_nhd Subset.rfl (ho.mem_nhds hx) hd hb

-- Początek dowodu 2.3 obejmuje także podprzestrzeń zerową.
example (hX : HasStar X) (E : Submodule ℝ X) : HasStar E :=
  hX.submodule E

example (hX : HasStar X) : HasStar (⊥ : Submodule ℝ X) :=
  hX.submodule ⊥

example {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y) :
    HasStar X ↔ HasStar Y :=
  hasStar_iff_of_equiv e

-- Wystarczy operator z ciągłą lewą odwrotnością, bez założenia surjektywności.
example {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hX : HasStar X) (J : Y →L[ℝ] X) (P : X →L[ℝ] Y)
    (hPJ : ∀ y, P (J y) = y) : HasStar Y := by
  apply hasStar_of_bounded_below hX J (show 0 < 1 + ‖P‖ by positivity)
  intro y
  have h := P.le_opNorm (J y)
  rw [hPJ y] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))

-- Dla każdego progu domknięta otoczka korzeni dokładnie odtwarza D.
example {ε : ℝ} (hd : IsClosed C) (hc : Convex ℝ C) :
    ¬ HasStarOn C ε ↔ ∀ N : ℕ, 1 ≤ N → closure (convexHull ℝ (farRoots C ε N)) = C := by
  refine ⟨fun h _ hN => closure_convexHull_farRoots hd hc h hN, fun h => ?_⟩
  exact not_hasStarOn_of_farRoots fun N hN => (h N hN).ge

-- Świadectwo w podprzestrzeni nie traci nic z pierwotnej tolerancji.
example {ε : ℝ} (hne : C.Nonempty) (hb : Bornology.IsBounded C)
    (hd : IsClosed C) (hc : Convex ℝ C) (h : ¬ HasStarOn C ε) :
    ∃ E : Submodule ℝ X, IsClosed (E : Set X) ∧ TopologicalSpace.SeparableSpace E ∧
      ∃ B : Set E, B.Nonempty ∧ Bornology.IsBounded B ∧ E.subtype '' B ⊆ C ∧
        ¬ HasStarOn B ε :=
  exists_separable_not_hasStarOn hne hb hd hc h

example : HasStar X ↔ ∀ E : Submodule ℝ X, IsClosed (E : Set X) →
    TopologicalSpace.SeparableSpace E → HasStar E :=
  hasStar_iff_separable

-- Druga teza 2.3. Rozwijamy warunek na liście w konkretnym drzewie.
example {ε : ℝ} (hd : IsClosed C) (hc : Convex ℝ C)
    (hε : 0 < ε) (hf : ¬ HasStarOn C ε) (f g : StrongDual ℝ X) (a b : ℝ)
    (hne : (C ∩ {y | a < f y ∧ b < g y}).Nonempty) {N : ℕ} (hN : 1 ≤ N) :
    ∃ n : ℕ, N ≤ n ∧ ∃ v : List ℕ → X,
      IsTree (C ∩ {y | a < f y ∧ b < g y}) (1 / (n : ℝ)) n v ∧
      ∀ τ, τ.length = n → ε / 3 ≤ ‖v τ - v []‖ := by
  obtain ⟨n, hn, x, ht⟩ := exists_farTree_two_halfSpaces hd hc hε hf f g a b hne hN
  obtain ⟨v, rfl, hv, hl⟩ := hasTree_iff.mp ht
  exact ⟨n, hn, v, hv, hl⟩

-- Produkty z normą maksimum, także dla różnych przestrzeni na współrzędnych.
example {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hX : HasStar X) (hY : HasStar Y) : HasStar (X × Y) :=
  hX.prod hY

example {ι : Type} [Fintype ι] (E : ι → Type)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (h : ∀ i, HasStar (E i)) : HasStar (∀ i, E i) :=
  hasStar_pi E h

example : HasStar (Fin 0 → X) :=
  hasStar_pi (fun _ : Fin 0 => X) (fun i => Fin.elim0 i)

-- Akapit po 2.3. Rozwijamy V(B) i sprawdzamy dowolną dodatnią granicę średnicy.
open scoped Pointwise in
example (hn : C.Nonempty) :
    HasStar (Submodule.span ℝ C).topologicalClosure ↔
      HasStar (Submodule.span ℝ (C - C)).topologicalClosure :=
  hasStar_closedSpan_iff_differenceSpan hn

example (hn : C.Nonempty) (hc : Convex ℝ C) (h : ¬ HasStar (differenceSpan C))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : ℕ → X, (∀ n, x n ∈ C) ∧ Tendsto x atTop (𝓝 (x 0)) ∧
      Metric.diam (range x) < δ ∧ ¬ HasStar (differenceSpan (range x)) := by
  obtain ⟨x, hx, ht, hd, hf⟩ := exists_small_sequence_not_hasStar hn hc h hδ
  exact ⟨x, fun n => hx (mem_range_self n), ht, hd, hf⟩

-- Lemat 3.4. Długość historii koduje numer kroku, jej zawartość
-- może wpływać na cały zbiór dopuszczalnych kolejnych punktów.
example (hC : WeaklyCompact C) (ν : Ultrafilter C) {x : X}
    (hx : WeakTendsto (fun c : C => (c : X)) (ν : Filter C) x)
    (H : ℕ → List C → Set C) (hH : ∀ n l, l.length = n → H n l ∈ ν) :
    ∃ b : ℕ → C, (∀ n, b n ∈ H n ((List.range n).map b)) ∧
      WeakTendsto (fun n => (b n : X)) atTop x := by
  obtain ⟨b, hb, hw⟩ := adaptive_selection hC ν hx (fun l => H l.length l)
    (fun l => hH _ l rfl)
  exact ⟨b, fun n => by simpa only [List.length_map, List.length_range] using hb n, hw⟩

-- Lemat 3.5, wiersze 305–307. Testy indeksowane listami, przed działaniem
-- zmieniamy każdy element listy. Podniesienie działa jednocześnie dla wszystkich list.
example [Semigroup S] {I F : Type} {u : S → I → I} {A : S → Set I}
    {U : S → Set (Ultrafilter I)} (hU : MinimalFamily (liftAction u) U)
    (Q : S → List F → Set (Ultrafilter I × Ultrafilter I)) (ρ : S → F → F)
    (hn : ∀ s l, (Q s l).Nonempty)
    (hb : ∀ s l, Q s l ⊆ beta (A s) ×ˢ U s)
    (hd : ∀ s l k, l ⊆ k → Q s k ⊆ Q s l)
    (hs : ∀ s t l, Q (s * t) l ⊆ Q t l)
    (hm : ∀ s t l, MapsTo (diagonalAction (liftAction u) t)
      (Q (s * t) (l.map (ρ t))) (Q s l)) :
    ∃ V ≤ (fun s => beta (A s)), MinimalFamily (liftAction u) V ∧
      ∀ s, ∀ ν ∈ U s, ∃ η ∈ V s, ∀ l, (η, ν) ∈ closure (Q s l) := by
  refine exists_ultrafilterPairFamily hU ⟨hn, hb, ?_, hs, fun s t l => ⟨_, hm s t l⟩⟩
  intro s l k
  exact ⟨l ++ k, hd s l _ (fun _ hx => List.mem_append_left _ hx),
    hd s k _ (fun _ hx => List.mem_append_right _ hx)⟩

-- R52. Dla n = 0 testy w zbiorze par są już 1-lipschitzowskie.
-- Przed domknięciem dostajemy jeden konkretny zbiór par dla całej listy.
example [Monoid S] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : NonexpansiveAction S C} {A : S → Set X} {L : S → Set (Ultrafilter C)}
    (hc : Convex ℝ C) (hw : WeaklyCompact C) (hA : ClosedConvexFamily T A)
    (hs : L ≤ fun s => beta (Subtype.val ⁻¹' A s)) (ht : TreesAlong E 0 L)
    (s : S) (l : List (TreeTest C E 1)) :
    ∃ η ∈ beta (Subtype.val ⁻¹' A s : Set C), ∃ ν ∈ L s, ∀ F ∈ l,
      (∀ H ∈ η, HasTree univ (F.f '' H) (3 * Metric.diam C) 0 (F.value η)) ∧
        ‖F.value η - F.value ν‖ ≤ Metric.diam C := by
  obtain ⟨p, hη, hν, hp⟩ := TreePairTests.nonempty hc hw.isBounded hA hs ht s l
  exact ⟨p.1, hη, p.2, hν, hp⟩

-- Po domknięciu wybór η dla danego ν poprzedza wybór listy.
example [Monoid S] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : NonexpansiveAction S C} {A : S → Set X} {L : S → Set (Ultrafilter C)}
    (hc : Convex ℝ C) (hw : WeaklyCompact C) (hA : ClosedConvexFamily T A)
    (hs : L ≤ fun s => beta (Subtype.val ⁻¹' A s))
    (hL : MinimalFamily (liftAction (onDomain T)) L) {n : ℕ} (ht : TreesAlong E n L)
    (s : S) (ν : Ultrafilter C) (hν : ν ∈ L s) :
    ∃ η ∈ beta (Subtype.val ⁻¹' A s : Set C), ∀ l : List (TreeTest C E (n + 1)),
      (η, ν) ∈ closure (TreePairTests A L n s l) := by
  obtain ⟨V, hV, _, hl⟩ := exists_treePairFamily hc hw.isBounded hA hs hL ht
  obtain ⟨η, hη, hp⟩ := hl s ν hν
  exact ⟨η, hV s hη, hp⟩

-- R53. Lewe i prawe strony oszacowań używają tego samego punktu dla całej listy.
example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {L : Set (Ultrafilter C)} (hc : IsCompact L) (hne : L.Nonempty)
    (F G : TreeTest C E k) (hδ : 0 < Metric.diam C) :
    ∃ ν ∈ L, ∀ᶠ μ in 𝓝[L] ν, ‖F.value μ - F.value ν‖ ≤ Metric.diam C ∧
      ‖G.value μ - G.value ν‖ ≤ Metric.diam C := by
  obtain ⟨ν, hν, h⟩ := exists_treeTest_neighborhood hc hne [F, G] hδ
  exact ⟨ν, hν, h.mono fun _ hy => ⟨hy F (by simp), hy G (by simp)⟩⟩

-- Krok 1 lematu 3.5. Jeden ultrafiltr wystarcza dla wszystkich H i całej listy.
example [Monoid S] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : NonexpansiveAction S C} {A : S → Set X} (hA : ClosedConvexFamily T A)
    (hc : Convex ℝ C) (hb : Bornology.IsBounded C) (hδ : 0 < Metric.diam C)
    (n : ℕ) (s : S) (l : List (TreeTest C E n)) :
    ∃ ν ∈ minimalProfileUnion T A s, ∀ F ∈ l, ∀ H ∈ ν,
      HasTree univ (F.f '' H) (3 * Metric.diam C) n (F.value ν) := by
  obtain ⟨M, hM, hm, ht⟩ := exists_treesAlong E hc hb hδ hA n
  obtain ⟨ν, hν, hr⟩ := ht s l
  exact ⟨ν, ⟨M, hM, hm, hν⟩, hr⟩

-- Krok 2 lematu 3.5. Sprawdzamy jednocześnie obie skale oraz wniosek po przycięciu.
example (h : HasStar X) {D : Set X} (hn : D.Nonempty) (hb : Bornology.IsBounded D)
    {Δ r : ℝ} (hd : 0 < Δ) (hr : 0 < r) :
    ∃ (g : SliceScore X) (n : ℕ), IsLUB (g '' D) 1 ∧ 1 ≤ n ∧
      ∀ x : X, HasTree D {y | r / 2 ≤ ‖y - x‖} (3 * Δ / n) n x → g x ≤ 0 := by
  obtain ⟨g, n, hs⟩ := h.exists_treeSlice hn hb
    (show 0 < 3 * Δ by positivity) (half_pos hr)
  exact ⟨g, n, hs.normalized, hs.positive, fun _ ht => hs.nonpos ht⟩

-- Krok 2 z niepustością dostarczoną przez (3.6).
example [Monoid S] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : NonexpansiveAction S C} {A : S → Set X} {L : S → Set (Ultrafilter C)}
    {U : C → Y} {k : ℝ} {d : S} (hU : HasImageProfile L d k U)
    (h : HasStar (differenceSpan (imageHull U))) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hA : Minimal (ClosedConvexFamily T) A) (hL : ProfileFamily T A L)
    (hd : 0 < Metric.diam C) (hr : 0 < relativeChebyshevRadius C) :
    ∃ (g : SliceScore (differenceSpan (imageHull U))) (s : S),
      ∀ x : C, (x : X) ∈ A s →
        ∃ Q ∈ increments (differenceSpan (imageHull U)) L s, 1/2 < g (Q x) := by
  obtain ⟨g, _, s, _, hh⟩ := h.exists_high_increment hw.isClosed hc hA hL
    (increments_nonempty hL hU) hd hr
  exact ⟨g, s, hh⟩

-- W wierszu 331 otrzymujemy faktyczną granicę każdego Q, z jednym ν dla wszystkich Q.
example [Monoid S] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : NonexpansiveAction S C} {A : S → Set X} (hA : ClosedConvexFamily T A)
    (hc : Convex ℝ C) (hw : WeaklyCompact C) (hd : 0 < Metric.diam C)
    (hr : 0 < relativeChebyshevRadius C) {g : SliceScore E} {n : ℕ}
    (ht : TreeSlice (incrementHull E A (minimalProfileUnion T A))
      (3 * Metric.diam C) (relativeChebyshevRadius C / 2) g n) (s : S) :
    ∃ ν ∈ minimalProfileUnion T A s, ∀ Q ∈ increments E (minimalProfileUnion T A) s,
      ∃ z, WeakTendsto Q (ν : Filter C) z ∧ g z ≤ 0 := by
  obtain ⟨ν, hν, _, h⟩ := ht.exists_common_ultrafilter hc hw.isBounded hd hr hA le_rfl s
  exact ⟨ν, hν, h⟩

-- R58. Jeden zbiór dla każdej historii, jeszcze przed wyborem długości kombinacji.
example [Monoid S] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : NonexpansiveAction S C} {A : S → Set X} {L : S → Set (Ultrafilter C)}
    {s : S} {Q : C → E} {g : SliceScore E} {ν : Ultrafilter C}
    (D : IncrementRepresentation L Q) (hc : Convex ℝ C) (hb : Bornology.IsBounded C)
    (hL : ProfileFamily T A L) (he : Escapes L s Q)
    (hν : ∀ P ∈ increments E L s, ∃ z, WeakTendsto P (ν : Filter C) z ∧ g z ≤ 0)
    (l : List C) : D.historySet hc g l ((1/2 : ℝ) ^ (l.length + 2)) ∈ ν :=
  D.historySet_mem hc hb hL he hν l (by positivity)

-- Ostatnia nierówność w lemacie 3.5 dotyczy każdego przyrostu składowej s.
example [Monoid S] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : NonexpansiveAction S C} {A : S → Set X} {L : S → Set (Ultrafilter C)}
    {s : S} {g : SliceScore E} {ν : Ultrafilter C} {x : C}
    (hc : Convex ℝ C) (hw : WeaklyCompact C) (hL : ProfileFamily T A L)
    (hν : ∀ P ∈ increments E L s, ∃ z, WeakTendsto P (ν : Filter C) z ∧ g z ≤ 0)
    (hx : WeakTendsto (fun y : C => (y : X)) (ν : Filter C) (x : X)) :
    ∀ Q ∈ increments E L s, g (Q x) ≤ 1/2 := by
  rintro Q ⟨⟨D⟩, he⟩
  exact D.score_le_at_limit hc hw hL he hν hx

-- Lemat 3.5 dla przykładu po (3.3), z wyborem rodziny A.
example [Monoid S] (hLR : LeftReversible S)
    (hne : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    {T : NonexpansiveAction S C} (hmin : MinimalInvariant T)
    (h1 : ∀ x ∈ C, T.map 1 x = x) (c : C) {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (d : S)
    (hr : 0 < relativeChebyshevRadius C) :
    ¬ HasStar (differenceSpan (imageHull (homothetyImage T d c k))) := by
  obtain ⟨A, hA⟩ := exists_minimal_convex_family T hne hw hc
  have hL := minimalProfileUnion_profiles hLR hne hw hc hmin h1 hA.1
  exact trees_of_increments hLR hne hw hc hmin h1 hA
    (homothety_image_profile hL hw hc c hk hk1 d).2 hr

-- Pierwsza implikacja lematu 4.2 nie wymaga słabej zwartości A.
example {A : Set X} (hb : Bornology.IsBounded A) (h : FlatProfileCriterion A)
    {B : Set X} (hB : B ⊆ A) (hn : B.Nonempty) (hcl : IsClosed B) (hc : Convex ℝ B)
    (hd : ∀ x ∈ B, IsDiametral B x) : HasStar (differenceSpan B) :=
  h.normalStructureStar hb B hB hn hcl hc hd

-- W wierszu 374 domkniętość i wypukłość wystarczają do obu testów ciągowych.
example {A : Set X} (h : HasNormalStructureStar A) (hcl : IsClosed A) (hc : Convex ℝ A) :
    WeakDiametralSequenceCriterion A :=
  (h.sequenceCriterion hcl hc).weak

-- H₀ z wierszy 378–379 nie wymaga słabej zwartości B.
example [CompleteSpace X] {B : Set X} {ω : Ultrafilter B} {r : ℝ}
    (h : FlatDistanceProfile B ω r) (hn : B.Nonempty) (hb : Bornology.IsBounded B)
    (hcl : IsClosed B) (hc : Convex ℝ B) (hf : ¬ HasStar (differenceSpan B)) :
    ∃ H ⊆ B, IsCompact H ∧ Convex ℝ H ∧ 0 < Metric.diam H ∧
      Metric.diam H < r ∧ ¬ HasStar (differenceSpan H) := by
  obtain ⟨_, H, hH⟩ := h.exists_seed isSubspaceProperty_star hn hb hcl hc hf
  exact ⟨H, hH.subset, hH.compact, hH.convex,
    diam_pos_of_not_hasStar (hb.subset hH.subset) hH.fails, hH.small, hH.fails⟩

-- Lewe oszacowanie jest wspólne dla całego H, a następna otoczka zawiera H.
example {B H : Set X} {ω : Ultrafilter B} {r t : ℝ} {q : X}
    (h : FlatProfileSeed starProperty B r H) (hp : FlatDistanceProfile B ω r)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hq : q ∈ H) (ht : 0 < t) :
    ∃ a : B, ∃ K : Set X, H ⊆ K ∧ profilePoint q t a ∈ K ∧
      FlatProfileSeed starProperty B r K ∧
      ∀ y ∈ H, (1-t)*r < dist (profilePoint q t a) y := by
  obtain ⟨a, ha, hk⟩ := (h.step isSubspaceProperty_star hp hb hc hq ht).exists
  exact ⟨a, _, (subset_insert _ _).trans (subset_convexHull ℝ _),
    subset_convexHull ℝ _ (mem_insert _ _), hk, ha⟩

-- Pierwsza równoważność lematu 4.2 działa także dla A niedomkniętego.
example [CompleteSpace X] {A : Set X} (hb : Bornology.IsBounded A)
    (h : HasNormalStructureStar A) {B : Set X} (hB : B ⊆ A)
    (hn : B.Nonempty) (hcl : IsClosed B) (hc : Convex ℝ B)
    {ω : Ultrafilter B} {r : ℝ} (hp : FlatDistanceProfile B ω r) :
    HasStar (differenceSpan B) :=
  (normalStructureStar_iff_flatProfile hb).mp h B hB hn hcl hc ω r hp

example {B K : Set X} {r : ℝ} {ω : Ultrafilter B} {u : X}
    (hK : FlatProfileSeed starProperty B r K) (hp : FlatDistanceProfile B ω r)
    (hb : WeaklyCompact B) (hc : Convex ℝ B)
    (hu : WeakTendsto (fun a : B => (a : X)) (ω : Filter B) u) :
    Nonempty (AdaptiveProfile starProperty B K r u) :=
  hK.adaptive isSubspaceProperty_star hp hb hc hu

example {B K : Set X} {r : ℝ} {u : X} (p : AdaptiveProfile starProperty B K r u) :
    Tendsto p.t atTop (𝓝 0) ∧ WeakTendsto p.x atTop u ∧
      ¬ HasStar (Submodule.span ℝ (range p.x)).topologicalClosure :=
  ⟨p.tendsto_zero, p.weak_x, p.fails isSubspaceProperty_star⟩

example [CompleteSpace X] (hw : WeaklyCompact C) (hc : Convex ℝ C) :
    (HasNormalStructureStar C ↔ FlatProfileCriterion C) ∧
    (HasNormalStructureStar C ↔ DiametralSequenceCriterion C) ∧
    (HasNormalStructureStar C ↔ WeakDiametralSequenceCriterion C) :=
  ⟨(flat_rnp hw.isBounded hc).1, (flat_rnp hw.isBounded hc).2 hw⟩

-- Lemat 4.2 z RNP w miejsce (*), wiersz 537. RNP w sensie gęstości miar wektorowych.
example [CompleteSpace X] (hw : WeaklyCompact C) (hc : Convex ℝ C) :
    (∀ B ⊆ C, B.Nonempty → IsClosed B → Convex ℝ B → (∀ x ∈ B, IsDiametral B x) →
      HasRNP (differenceSpan B)) ↔
    ∀ x : ℕ → X, range x ⊆ C → DiametralSequence x → ∀ u, WeakTendsto x atTop u →
      HasRNP (Submodule.span ℝ (range x)).topologicalClosure :=
  ((flat_profile_equivalences_rnp hw.isBounded hc).2 hw).2

open BruckIdeal in
example [Semigroup S] (T : NonexpansiveAction S C) (hw : WeaklyCompact C) :
    ∃ J, MinimalIdeal T J ∧ ∀ I ⊆ J, I.Nonempty →
      (∀ R ∈ I, ∀ hR : R ∈ Bruck.Family T, principal hR ⊆ I) → I = J := by
  obtain ⟨J, h⟩ := exists_minimalIdeal T hw
  exact ⟨J, h, fun _ hs hi hl => h.minimal hi hs fun R hR => hl R hR _⟩

example [Semigroup S] {T : NonexpansiveAction S C} {R : Bruck.Map C}
    (h : R ∈ Bruck.Family T) (V : Set X) (hs : V ⊆ C) (hcl : IsClosed V)
    (hc : Convex ℝ V) (hi : Invariant T V) (x : C) (hx : (x : X) ∈ V) :
    Bruck.value R x ∈ V :=
  (BruckIdeal.family_iff.mp h).2.2 V hs hcl hc hi x hx

example [Semigroup S] (T : NonexpansiveAction S C) (hn : C.Nonempty)
    (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hmin : ∀ D (hs : D ⊆ C), D.Nonempty → WeaklyCompact D → Convex ℝ D →
      ∀ hi : Invariant T D, MinimalInvariant (T.restrict D hs hi) → D.Subsingleton) :
    (CommonFixed T).Nonempty ∧ ∃ R : X → X, IsRetraction C (CommonFixed T) R ∧
      ∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant T V → MapsTo R V V :=
  BruckIdeal.retraction_of_minimal_subsingleton T hn hw hc hmin

example [CompleteSpace X] {ι : Type} [Countable ι]
    (hn : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (A : ι → Set X) (hA : C ⊆ ⋃ i, A i) :
    ∃ (i : ι) (c : C) (k : ℝ), 0 < k ∧ k ≤ 1 ∧
      MapsTo (AffineMap.homothety (c : X) k) C (C ∩ closure (A i)) :=
  baire_homothety hn hw hc A hA

example [Semigroup S] {Y : Type} [MetricSpace Y] [CompleteSpace Y]
    {A : Set X} {D : Set Y} (T : NonexpansiveAction S C) (d : S)
    (hC : IsClosed C) (ha : A ⊆ C) {W : X → Y} {L : Y → X}
    (hW : LipschitzOnWith 1 W A) (hm : MapsTo W A D) (hd : IsClosed D)
    (hL : LipschitzOnWith 1 L D) (he : EqOn (T.map d) (L ∘ W) A) :
    ∃ F : X → Y, EqOn F W A ∧ LipschitzOnWith 1 F (closure A) ∧
      MapsTo F (closure A) D ∧ EqOn (T.map d) (L ∘ F) (closure A) :=
  action_factor_closure T d hC ha hW hm hd hL he

example [Monoid S] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : NonexpansiveAction S C} {A : S → Set X} {L : S → Set (Ultrafilter C)}
    {D : Set Y} {d : S} {k : ℝ} {P : Y → X} (hL : ProfileFamily T A L)
    (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hd : WeaklyCompact D) (hcv : Convex ℝ D)
    {E : Set X} {W : X → Y} (hW : LipschitzOnWith 1 W E) (hm : MapsTo W E D)
    (hp : IsAffineOn D P) (hl : LipschitzOnWith 1 P D) (he : EqOn (T.map d) (P ∘ W) E)
    (c : C) (hk : 0 < k) (hk1 : k ≤ 1) (hh : MapsTo (AffineMap.homothety (c : X) k) C E) :
    ∃ U : C → Y, imageHull U ⊆ D ∧ HasImageProfile L d k U := by
  obtain ⟨U, _, hu⟩ := factor_homothety_profile hL hw hc hd hcv hW hm hp hl he c hk hk1 hh
  exact ⟨U, hu⟩

example {ι : Type} [Fintype ι] {D : ι → Set X} (hw : ∀ i, WeaklyCompact (D i))
    (hc : ∀ i, Convex ℝ (D i)) :
    WeaklyCompact (univ.pi D) ∧ Convex ℝ (univ.pi D) :=
  weaklyCompact_convex_pi hw hc

example {ι : Type} [Fintype ι] {D : ι → Set X} {K : Set (ι → X)}
    (hw : WeaklyCompact K) (hc : Convex ℝ K) (hs : K ⊆ univ.pi D) (i : ι) :
    coordinateImage K i ⊆ D i ∧ IsClosed (coordinateImage K i) ∧ Convex ℝ (coordinateImage K i) := by
  obtain ⟨h, hw', hc'⟩ := coordinateImage_properties hw hc hs i
  exact ⟨h, hw'.isClosed, hc'⟩

example [CompleteSpace X] {ι I : Type} [Fintype ι] [Nonempty ι]
    {D : ι → Set X} {K : Set (ι → X)} {U : I → ι → X} {ν : Ultrafilter I} {r : ℝ}
    (hd : ∀ i, WeaklyCompact (D i)) (hs : ∀ i, HasNormalStructureStar (D i))
    (hw : WeaklyCompact K) (hc : Convex ℝ K) (hk : K ⊆ univ.pi D) (hu : range U ⊆ K)
    (hp : ∀ y ∈ K, Tendsto (fun b => ‖U b - y‖) (ν : Filter I) (𝓝 r)) :
    ∃ i, HasStar (differenceSpan (coordinateImage K i)) ∧
      ∀ y ∈ K, Tendsto (fun b => ‖U b i - y i‖) (ν : Filter I) (𝓝 r) :=
  exists_star_coordinate hd hs hw hc hk hu hp

open scoped Classical in
example {ι : Type} [Fintype ι] (K : Set (ι → X)) :
    HasStar (differenceSpan (starProjection K '' K)) :=
  hasStar_starProjection K

example [Monoid S] {ι Y : Type} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {T : NonexpansiveAction S C} {A : S → Set X} {d : S} {k : ℝ} {U : C → ι → Y}
    {D : ι → Set Y} (hLR : LeftReversible S)
    (hn : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hmin : MinimalInvariant T) (h1 : ∀ x ∈ C, T.map 1 x = x)
    (hA : Minimal (ClosedConvexFamily T) A)
    (hU : HasImageProfile (minimalProfileUnion T A) d k U)
    (hd : ∀ i, WeaklyCompact (D i)) (hs : ∀ i, HasNormalStructureStar (D i))
    (hk : imageHull U ⊆ univ.pi D) : C.Subsingleton :=
  subsingleton_of_product_profile hLR hn hw hc hmin h1 hA hU hd hs hk

example [Semigroup S] [CompleteSpace X] {Y ι : Type} [Countable ι]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {B : Set Y}
    (T : NonexpansiveAction S C) (hLR : LeftReversible S)
    (hn : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hb : WeaklyCompact B) (hcv : Convex ℝ B) (hs : HasNormalStructureStar B)
    (A : ι → Set X) (hcov : C = ⋃ i, A i)
    (ha : ∀ i, ∃ (d : S) (m : ℕ), 0 < m ∧ ∃ (W : X → Fin m → Y) (L : (Fin m → Y) → X),
      LipschitzOnWith 1 W (A i) ∧ MapsTo W (A i) (univ.pi fun _ => B) ∧
      LipschitzOnWith 1 L (univ.pi fun _ => B) ∧ IsAffineOn (univ.pi fun _ => B) L ∧
      EqOn (T.map d) (L ∘ W) (A i)) :
    (CommonFixed T).Nonempty ∧ ∃ R : X → X, IsRetraction C (CommonFixed T) R ∧
      ∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant T V → MapsTo R V V :=
  factor_retraction T hLR hn hw hc hb hcv hs A hcov ha

example [CompleteSpace X] (hn : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C) :
    (HasNormalStructureStar C → HasRF0InvLR C) ∧ (HasNormalStructure C → HasRF0InvLR C) ∧
      (HasStar X → HasRF0InvLR C) :=
  ⟨rf0InvLR_of_normalStructureStar hn hw hc, rf0InvLR_of_normalStructure hn hw hc,
    rf0InvLR_of_hasStar hn hw hc⟩

example [Semigroup S] [CompleteSpace X] (T : NonexpansiveAction S C)
    (hLR : LeftReversible S) (hn : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (d : S) (hs : HasNormalStructureStar (closure (convexHull ℝ (T.map d '' C)))) :
    (CommonFixed T).Nonempty ∧ ∃ R : X → X, IsRetraction C (CommonFixed T) R ∧
      ∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant T V → MapsTo R V V :=
  retraction_of_action_imageHull T hLR hn hw hc d hs

example [Semigroup S] [Nonempty S] [CompleteSpace X] {Y ι : Type} [Countable ι]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {B : Set Y} {D : Set X} {R : X → X}
    (T : NonexpansiveAction S D) (hR : IsRetraction C D R)
    (hLR : LeftReversible S) (hr : RightAmenable S)
    (hn : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hb : WeaklyCompact B) (hcv : Convex ℝ B) (hs : HasNormalStructureStar B)
    (A : ι → Set X) (hcov : D = ⋃ i, A i) (ha : ∀ i, FactorsThroughPower T (A i) B) :
    ∃ P, IsRetraction C (CommonFixed T) P ∧ IsRetraction D (CommonFixed T) P ∧
      (∀ V ⊆ D, IsClosed V → Convex ℝ V → Invariant T V → MapsTo P V V) ∧
      ∀ s, ∀ x ∈ C, T.map s (P x) = P x ∧ P (T.map s (R x)) = P x := by
  obtain ⟨_, P, hp, he⟩ :=
    rightAmenable_factor_retraction T hR hLR hr hn hw hc hb hcv hs A hcov ha
  exact ⟨P, hp.ambient, hp.restricted, hp.preserves, he⟩

example (Y : Submodule ℝ X) [IsClosed (Y : Set X)] [FiniteDimensional ℝ (X ⧸ Y)]
    {u : ℕ → X} (hu : WeakTendsto u atTop 0) (hb : ∀ n, ‖u n‖ ≤ 1) :
    Tendsto (fun n => Metric.infDist (u n) {y | y ∈ Y ∧ ‖y‖ ≤ 1}) atTop (𝓝 0) :=
  tendsto_infDist_submoduleBall Y hu hb

example (h : IsAUS X) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ (z : X) (u : ℕ → X), WeakTendsto u atTop 0 → (∀ n, ‖u n‖ ≤ 1) →
      ∃ n, ‖z + u n‖ ≤ max (R + 1) (‖z‖ + 2 * η) := by
  obtain ⟨R, hr, hR⟩ := h.radius hη
  exact ⟨R, hr, fun z _ hu hb => hR.step hr hη z hu hb⟩

example [CompleteSpace X] (h : AdmitsAUSRenorming X) :
    HasStar X ∧ ∀ D : Set X, D.Nonempty → WeaklyCompact D → Convex ℝ D → HasRF0InvLR D :=
  ⟨h.hasStar, fun _ => h.rf0InvLR⟩

open scoped ZeroAtInfty in
example {D : Set C₀(ℕ, ℝ)} (hn : D.Nonempty) (hw : WeaklyCompact D) (hc : Convex ℝ D) :
    HasStar C₀(ℕ, ℝ) ∧ HasRF0InvLR D :=
  ⟨hasStar_cZero, cZero_rf0InvLR hn hw hc⟩

example (h : ∀ D : Set X, D.Nonempty → Bornology.IsBounded D → IsClosed D → Convex ℝ D →
    ∀ δ : ℝ, 0 < δ → ∃ (P : X →L[ℝ] X) (A : Set X),
      ‖P‖ ≤ 1 ∧ HasStar P.range ∧ IsSlice D A ∧ ∀ x ∈ A, ‖x - P x‖ < δ) :
    HasStar X :=
  hasStar_of_slice_approximation h

example {ι : Type} {P : ι → X →L[ℝ] X} (h : NormingFamily P)
    (ht : SmallProjectionTails P) (hp : ∀ i, ‖P i‖ ≤ 1) (hs : ∀ i, HasStar (P i).range) :
    HasStar X :=
  h.hasStar ht hp hs

example {ι : Type} {P : ι → X →L[ℝ] X} (hn : NormingFamily P)
    (ha : ∀ i x, ‖P i x‖ + ‖x - P i x‖ = ‖x‖)
    (hs : ∀ i, HasStar (P i).range) : HasStar X :=
  hn.hasStar_of_additive ha hs

example {G ι : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [UniformConvexSpace G]
    {P : ι → X →L[ℝ] X} {v : X → G} {Q : ι → G →L[ℝ] G}
    (h : ProjectionNorms P v Q) (hn : NormingFamily P) (hs : ∀ i, HasStar (P i).range) :
    HasStar X :=
  h.hasStar hn hs

example {ι : Type} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] (p : SumCoordinates X E) (hs : ∀ i, HasStar (E i))
    (ha : ∀ s x, ‖p.cut s x‖ + ‖x - p.cut s x‖ = ‖x‖) : HasStar X :=
  p.hasStar_of_additive hs ha

example {ι : Type} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] (hs : ∀ i, HasStar (E i)) : HasStar (lp E 1) :=
  hasStar_lone hs

open scoped ZeroAtInfty in
example [CompleteSpace X] (e : X ≃L[ℝ] lp (fun _ : ℕ => C₀(ℕ, ℝ)) 1)
    (hn : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C) : HasRF0InvLR C :=
  lone_cZero_rf0InvLR e hn hw hc

example {ι G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [UniformConvexSpace G]
    {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (p : SumCoordinates X E) (g : SumCoordinates G (fun _ : ι => ℝ)) (v : X → G)
    (ha : ∀ x y, (∀ i, ‖g.coord i x‖ = ‖g.coord i y‖) → ‖x‖ = ‖y‖)
    (hc : ∀ i x, g.coord i (v x) = ‖p.coord i x‖)
    (hn : ∀ x, ‖v x‖ = ‖x‖) (hs : ∀ i, HasStar (E i)) : HasStar X :=
  (show AbsoluteSum p g v from ⟨ha, hc, hn⟩).hasStar hs

example {ι G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {p : SumCoordinates X E} {g : SumCoordinates G (fun _ : ι => ℝ)}
    {v : X → G} (h : AbsoluteSum p g v) (x y : X) : ‖x + y‖ ≤ ‖v x + v y‖ :=
  h.norm_add_le x y

example {ι G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [UniformConvexSpace G]
    {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {p : SumCoordinates X E} {g : SumCoordinates G (fun _ : ι => ℝ)}
    {v : X → G} (h : AbsoluteSum p g v) {a : ℕ → X} (ha : DiametralSequence a)
    {y z : X} (hy : y ∈ imageHull a) (hz : z ∈ imageHull a) (i : ι) :
    Tendsto (fun n => dist (p.coord i y) (p.coord i (a n)) - dist (p.coord i z) (p.coord i (a n)))
      atTop (𝓝 0) :=
  h.tendsto_coordinate_dist_sub ha hy hz i

example {ι G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [UniformConvexSpace G]
    {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)] {p : SumCoordinates X E} {g : SumCoordinates G (fun _ : ι => ℝ)}
    {v : X → G} {a : ℕ → X} (h : AbsoluteSum p g v) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hs : ∀ i, HasNormalStructureStar (p.coord i '' C)) (ha : DiametralSequence a)
    (hu : range a ⊆ C) (i : ι) : HasStar (differenceSpan (p.coord i '' imageHull a)) :=
  h.hasStar_coordinate hw hc hs ha hu i

example {ι G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [UniformConvexSpace G]
    {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {p : SumCoordinates X E} {g : SumCoordinates G (fun _ : ι => ℝ)} {v : X → G}
    (h : AbsoluteSum p g v) (hs : ∀ i, HasStar (differenceSpan (p.coord i '' C))) :
    HasStar (differenceSpan C) :=
  h.hasStar_differenceSpan hs

example {ι G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [UniformConvexSpace G]
    {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [CompleteSpace X] [∀ i, CompleteSpace (E i)] {p : SumCoordinates X E}
    {g : SumCoordinates G (fun _ : ι => ℝ)} {v : X → G}
    (h : AbsoluteSum p g v) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hs : ∀ i, HasNormalStructureStar (p.coord i '' C)) :
    HasNormalStructureStar C ∧ (C.Nonempty → HasRF0InvLR C) :=
  ⟨h.normalStructureStar hw hc hs, fun hn => h.rf0InvLR hn hw hc hs⟩

-- Stabilność RNP dla sum względem G, wiersze 537–541. Zbiór indeksów jest dowolny.
example {ι Y G : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [UniformConvexSpace G]
    {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)] (p : SumCoordinates Y E)
    (g : SumCoordinates G (fun _ : ι => ℝ)) (v : Y → G)
    (ha : ∀ x y, (∀ i, ‖g.coord i x‖ = ‖g.coord i y‖) → ‖x‖ = ‖y‖)
    (hc : ∀ i x, g.coord i (v x) = ‖p.coord i x‖) (hn : ∀ x, ‖v x‖ = ‖x‖)
    (hr : ∀ i, HasRNP (E i)) : HasRNP Y :=
  (show AbsoluteSum p g v from ⟨ha, hc, hn⟩).hasRNP hr

-- Propozycja 4.9 z RNP w miejsce (*), z rozpisaną definicją NS_RNP.
example {ι G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [UniformConvexSpace G]
    {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [CompleteSpace X] [∀ i, CompleteSpace (E i)] {p : SumCoordinates X E}
    {g : SumCoordinates G (fun _ : ι => ℝ)} {v : X → G}
    (h : AbsoluteSum p g v) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hs : ∀ i, ∀ B ⊆ p.coord i '' C, B.Nonempty → IsClosed B → Convex ℝ B →
      (∀ x ∈ B, IsDiametral B x) → HasRNP (differenceSpan B)) :
    (∀ B ⊆ C, B.Nonempty → IsClosed B → Convex ℝ B →
      (∀ x ∈ B, IsDiametral B x) → HasRNP (differenceSpan B)) ∧
    (C.Nonempty → HasRF0InvLR C) :=
  ⟨h.normalStructureRNP hw hc hs, fun hn => h.rf0InvLR_of_rnp hn hw hc hs⟩

-- Przykład 4.10, wiersze 547–550. Elementy X, ich norma i zupełność.
open scoped ZeroAtInfty in
example : CompleteSpace ExampleX ∧
    (∀ x : ExampleX, Tendsto (fun m => ∑ i, ‖x.1 m i‖) atTop (𝓝 0)) ∧
    (∀ x : ∀ m : ℕ, PiLp 1 fun _ : Fin (m + 1) => C₀(ℕ, ℝ),
      Tendsto (fun m => ∑ i, ‖x m i‖) atTop (𝓝 0) → ∃ y : ExampleX, ∀ m, y.1 m = x m) ∧
    ∀ (x : ExampleX) (r : ℝ), 0 ≤ r → (‖x‖ ≤ r ↔ ∀ m, ∑ i, ‖x.1 m i‖ ≤ r) := by
  refine ⟨inferInstance, fun x => ?_, fun x hx => ?_, fun x r hr => exampleX_norm_le_iff hr⟩
  · have h : Tendsto (fun m => ‖x.1 m‖) cofinite (𝓝 0) := x.2
    simpa only [Nat.cofinite_eq_atTop, PiLp.norm_eq_of_L1] using h
  · simp only [← PiLp.norm_eq_of_L1] at hx
    refine ⟨⟨⟨x, memℓp_infty hx.bddAbove_range⟩, ?_⟩, fun _ => rfl⟩
    change Tendsto (fun m => ‖x m‖) cofinite (𝓝 0)
    rwa [Nat.cofinite_eq_atTop]

-- X i ogony od wiersza j nie spełniają (*).
example : ¬ HasStar ExampleX ∧ ∀ (j : ℕ) (T : Submodule ℝ ExampleX),
    (∀ x, x ∈ T ↔ ∀ m < j, x.1 m = 0) → ¬ HasStar T := by
  refine ⟨not_hasStar_exampleX, fun j T hT => ?_⟩
  have h : T = exampleTail j := Submodule.ext hT
  exact h ▸ not_hasStar_exampleTail j

end Publication9.Revision20261222

open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let roots : Array Name := #[
    `Publication9.Revision20261222.normalStructureStar_of_star_or_weakNormal,
    `Publication9.Revision20261222.AbsoluteSum.normalStructureStar,
    `Publication9.Revision20261222.AbsoluteSum.normalStructureStar_of_factors,
    `Publication9.Revision20261222.AbsoluteSum.rf0InvLR,
    `Publication9.Revision20261222.SumCoordinates.put_mem_subspaceSum,
    `Publication9.Revision20261222.SumCoordinates.restrict_expansion,
    `Publication9.Revision20261222.AbsoluteSum.restrictSum,
    `Publication9.Revision20261222.AbsoluteSum.hasStar_differenceSpan,
    `Publication9.Revision20261222.flat_of_dist_sub,
    `Publication9.Revision20261222.AbsoluteSum.flat_coordinate,
    `Publication9.Revision20261222.AbsoluteSum.hasStar_coordinate,
    `Publication9.Revision20261222.AbsoluteSum.midpoint_lower,
    `Publication9.Revision20261222.AbsoluteSum.tendsto_norm_sum,
    `Publication9.Revision20261222.AbsoluteSum.tendsto_vector_sub,
    `Publication9.Revision20261222.AbsoluteSum.tendsto_coordinate_dist_sub,
    `Publication9.Revision20261222.exists_sign_for_dual,
    `Publication9.Revision20261222.AbsoluteNorm.dual_cut_le,
    `Publication9.Revision20261222.AbsoluteNorm.mono,
    `Publication9.Revision20261222.AbsoluteSum.norm_add_le,
    `Publication9.Revision20261222.AbsoluteNorm,
    `Publication9.Revision20261222.AbsoluteSum,
    `Publication9.Revision20261222.AbsoluteNorm.cut_le,
    `Publication9.Revision20261222.AbsoluteSum.project,
    `Publication9.Revision20261222.AbsoluteSum.tail,
    `Publication9.Revision20261222.AbsoluteSum.projectionNorms,
    `Publication9.Revision20261222.AbsoluteSum.hasStar,
    `Publication9.Revision20261222.loneCoordinates,
    `Publication9.Revision20261222.lone_additive,
    `Publication9.Revision20261222.hasStar_lone,
    `Publication9.Revision20261222.hasStar_lone_cZero,
    `Publication9.Revision20261222.lone_cZero_rf0InvLR,
    `Publication9.Revision20261222.SumCoordinates.coord_cut_mem,
    `Publication9.Revision20261222.SumCoordinates.coord_cut_notMem,
    `Publication9.Revision20261222.SumCoordinates.eq_of_coord,
    `Publication9.Revision20261222.SumCoordinates.cut_idem,
    `Publication9.Revision20261222.SumCoordinates.norming,
    `Publication9.Revision20261222.SumCoordinates.hasStar_cut_range,
    `Publication9.Revision20261222.SumCoordinates.hasStar_of_additive,
    `Publication9.Revision20261222.smallProjectionTails_of_additive,
    `Publication9.Revision20261222.NormingFamily.hasStar_of_additive,
    `Publication9.Revision20261222.ProjectionNorms.norm_le,
    `Publication9.Revision20261222.ProjectionNorms.two_mul_le,
    `Publication9.Revision20261222.ProjectionNorms.small_tails,
    `Publication9.Revision20261222.ProjectionNorms.hasStar,
    `Publication9.Revision20261222.NormingFamily,
    `Publication9.Revision20261222.SmallProjectionTails,
    `Publication9.Revision20261222.NormingFamily.slice,
    `Publication9.Revision20261222.NormingFamily.small_slice,
    `Publication9.Revision20261222.NormingFamily.hasStar,
    `Publication9.Revision20261222.projected_leaf_lower,
    `Publication9.Revision20261222.hasStarOn_of_slice_approximation,
    `Publication9.Revision20261222.hasStar_of_slice_approximation,
    `Publication9.Revision20261222.cZeroRead,
    `Publication9.Revision20261222.cZero_finite_large,
    `Publication9.Revision20261222.cZero_ausRadius,
    `Publication9.Revision20261222.hasStar_cZero,
    `Publication9.Revision20261222.cZero_rf0InvLR,
    `Publication9.Revision20261222.IsTree.aus_branch,
    `Publication9.Revision20261222.hasStar_of_ausRadius,
    `Publication9.Revision20261222.IsAUS.hasStar,
    `Publication9.Revision20261222.AdmitsAUSRenorming,
    `Publication9.Revision20261222.AdmitsAUSRenorming.hasStar,
    `Publication9.Revision20261222.AdmitsAUSRenorming.rf0InvLR,
    `Publication9.Revision20261222.IsAUS,
    `Publication9.Revision20261222.AUSRadius,
    `Publication9.Revision20261222.IsAUS.radius,
    `Publication9.Revision20261222.AUSRadius.eventually_le,
    `Publication9.Revision20261222.AUSRadius.step,
    `Publication9.Revision20261222.tendsto_of_weakTendsto_finite,
    `Publication9.Revision20261222.exists_near_submoduleBall,
    `Publication9.Revision20261222.infDist_submoduleBall_le,
    `Publication9.Revision20261222.tendsto_infDist_submoduleBall,
    `Publication9.Revision20261222.FactorsThroughPower.retractLift,
    `Publication9.Revision20261222.RetractConclusion,
    `Publication9.Revision20261222.retractConclusion_of_lift,
    `Publication9.Revision20261222.factor_retraction_on_retract,
    `Publication9.Revision20261222.rightAmenable_factor_retraction,
    `Publication9.Revision20261222.HasNormalStructure,
    `Publication9.Revision20261222.HasRF0InvLR,
    `Publication9.Revision20261222.HasNormalStructure.star,
    `Publication9.Revision20261222.HasStar.normalStructureStar,
    `Publication9.Revision20261222.factorsThroughPower_one,
    `Publication9.Revision20261222.retraction_of_image_subset,
    `Publication9.Revision20261222.rf0InvLR_of_normalStructureStar,
    `Publication9.Revision20261222.rf0InvLR_of_normalStructure,
    `Publication9.Revision20261222.rf0InvLR_of_hasStar,
    `Publication9.Revision20261222.retraction_of_action_imageHull,
    `Publication9.Revision20261222.FactorsThroughPower,
    `Publication9.Revision20261222.FactorsThroughPower.closure,
    `Publication9.Revision20261222.FactorsThroughPower.subsingleton,
    `Publication9.Revision20261222.factor_retraction,
    `Publication9.Revision20261222.imageHull_linear_subset,
    `Publication9.Revision20261222.ProfileFamily.subsingleton_of_radius_nonpos,
    `Publication9.Revision20261222.HasImageProfile.starProjection_profile,
    `Publication9.Revision20261222.subsingleton_of_product_profile,
    `Publication9.Revision20261222.maps_differenceSpan,
    `Publication9.Revision20261222.hasStar_projected_differenceSpan,
    `Publication9.Revision20261222.hasStar_starProjection,
    `Publication9.Revision20261222.exists_eventually_norm_coordinate,
    `Publication9.Revision20261222.exists_constant_coordinate,
    `Publication9.Revision20261222.coordinate_flat_profile,
    `Publication9.Revision20261222.exists_star_coordinate,
    `Publication9.Revision20261222.weaklyCompact_linear_image,
    `Publication9.Revision20261222.weaklyCompact_pi,
    `Publication9.Revision20261222.weaklyCompact_convex_pi,
    `Publication9.Revision20261222.coordinateImage_properties,
    `Publication9.Revision20261222.IsAffineOn.maps_imageHull,
    `Publication9.Revision20261222.HasImageProfile.of_affine_factor,
    `Publication9.Revision20261222.factor_homothety_profile,
    `Publication9.Revision20261222.exists_nonexpansive_extension,
    `Publication9.Revision20261222.factor_closure,
    `Publication9.Revision20261222.action_factor_closure,
    `Publication9.Revision20261222.exists_homothety_in_ball,
    `Publication9.Revision20261222.baire_homothety,
    `Publication9.Revision20261222.BruckIdeal.MinimalIdeal.orbit_eq,
    `Publication9.Revision20261222.BruckIdeal.MinimalIdeal.orbit_subset,
    `Publication9.Revision20261222.BruckIdeal.MinimalIdeal.orbit_properties,
    `Publication9.Revision20261222.BruckIdeal.MinimalIdeal.retraction,
    `Publication9.Revision20261222.BruckIdeal.retraction_of_minimal_subsingleton,
    `Publication9.Revision20261222.BruckIdeal.family_iff,
    `Publication9.Revision20261222.BruckIdeal.principal_compact,
    `Publication9.Revision20261222.BruckIdeal.principal_mono,
    `Publication9.Revision20261222.BruckIdeal.exists_minimalIdeal,
    `Publication9.Revision20261222.BruckIdeal.MinimalIdeal.minimal,
    `Publication9.Revision20261222.FlatDistanceProfile.exists_weak_diametral_sequence,
    `Publication9.Revision20261222.WeakDiametralSequenceCriterion.flatProfileCriterion,
    `Publication9.Revision20261222.normalStructureStar_iff_weakDiametralSequence,
    `Publication9.Revision20261222.normalStructureStar_iff_diametralSequence,
    `Publication9.Revision20261222.flat_rnp,
    `Publication9.Revision20261222.mem_closedSubmodule_of_weakTendsto,
    `Publication9.Revision20261222.AdaptiveProfile.antitone_t,
    `Publication9.Revision20261222.AdaptiveProfile.smul_mem,
    `Publication9.Revision20261222.AdaptiveProfile.tendsto_zero,
    `Publication9.Revision20261222.AdaptiveProfile.subset_limit,
    `Publication9.Revision20261222.AdaptiveProfile.weak_x,
    `Publication9.Revision20261222.AdaptiveProfile.subset_span,
    `Publication9.Revision20261222.AdaptiveProfile.fails,
    `Publication9.Revision20261222.hasStar_finiteDimensional,
    `Publication9.Revision20261222.FlatProfileSeed.farthest,
    `Publication9.Revision20261222.adaptive_path,
    `Publication9.Revision20261222.FlatProfileSeed.adaptive,
    `Publication9.Revision20261222.FlatProfileChain,
    `Publication9.Revision20261222.FlatProfileChain.diam_le,
    `Publication9.Revision20261222.FlatProfileChain.limits,
    `Publication9.Revision20261222.FlatProfileChain.diametral,
    `Publication9.Revision20261222.FlatProfileChain.sequence,
    `Publication9.Revision20261222.FlatProfileSeed.chain,
    `Publication9.Revision20261222.HasNormalStructureStar.flatProfileCriterion,
    `Publication9.Revision20261222.normalStructureStar_iff_flatProfile,
    `Publication9.Revision20261222.profilePoint,
    `Publication9.Revision20261222.profilePoint_mem,
    `Publication9.Revision20261222.FlatDistanceProfile.step_limit,
    `Publication9.Revision20261222.FlatDistanceProfile.step_eventually,
    `Publication9.Revision20261222.compact_convexHull_insert,
    `Publication9.Revision20261222.FlatProfileSeed.enlarge,
    `Publication9.Revision20261222.FlatProfileSeed.step,
    `Publication9.Revision20261222.FlatDistanceProfile.half_diam_le,
    `Publication9.Revision20261222.diam_pos_of_not_hasStar,
    `Publication9.Revision20261222.FlatProfileSeed,
    `Publication9.Revision20261222.FlatDistanceProfile.exists_seed,
    `Publication9.Revision20261222.prefixHull,
    `Publication9.Revision20261222.DiametralSequence,
    `Publication9.Revision20261222.DiametralSequenceCriterion,
    `Publication9.Revision20261222.WeakDiametralSequenceCriterion,
    `Publication9.Revision20261222.eventually_mem_prefixHull,
    `Publication9.Revision20261222.DiametralSequence.tendsto_dist,
    `Publication9.Revision20261222.DiametralSequence.diametral,
    `Publication9.Revision20261222.HasNormalStructureStar.sequenceCriterion,
    `Publication9.Revision20261222.DiametralSequenceCriterion.weak,
    `Publication9.Revision20261222.IsDiametral,
    `Publication9.Revision20261222.HasNormalStructureStar,
    `Publication9.Revision20261222.FlatDistanceProfile,
    `Publication9.Revision20261222.FlatProfileCriterion,
    `Publication9.Revision20261222.IsDiametral.exists_max_profile,
    `Publication9.Revision20261222.exists_flat_profile_of_diametral,
    `Publication9.Revision20261222.FlatProfileCriterion.normalStructureStar,
    `Publication9.Revision20261222.ClosedConvexFamily.exists_limit,
    `Publication9.Revision20261222.ProfileFamily.radius_le_diam,
    `Publication9.Revision20261222.not_hasStar_of_increment,
    `Publication9.Revision20261222.trees_of_increments,
    `Publication9.Revision20261222.IncrementRepresentation.Selected,
    `Publication9.Revision20261222.IncrementRepresentation.select_sequence,
    `Publication9.Revision20261222.IncrementRepresentation.score_prefix,
    `Publication9.Revision20261222.IncrementRepresentation.score_convexHull,
    `Publication9.Revision20261222.IncrementRepresentation.score_le_at_limit,
    `Publication9.Revision20261222.eventually_uniform_score,
    `Publication9.Revision20261222.IncrementRepresentation.eventually_weights,
    `Publication9.Revision20261222.IncrementRepresentation.complete_weights,
    `Publication9.Revision20261222.IncrementRepresentation.historySet,
    `Publication9.Revision20261222.IncrementRepresentation.historySet_mem,
    `Publication9.Revision20261222.IncrementRepresentation.treeTest,
    `Publication9.Revision20261222.IncrementRepresentation.unscale,
    `Publication9.Revision20261222.IncrementRepresentation.root,
    `Publication9.Revision20261222.IncrementRepresentation.root_limit,
    `Publication9.Revision20261222.IncrementRepresentation.continuous_score,
    `Publication9.Revision20261222.IncrementRepresentation.root_nonpos,
    `Publication9.Revision20261222.exists_nonpos_of_lists,
    `Publication9.Revision20261222.TreeSlice.exists_common_ultrafilter,
    `Publication9.Revision20261222.incrementValues,
    `Publication9.Revision20261222.incrementHull,
    `Publication9.Revision20261222.mem_incrementHull,
    `Publication9.Revision20261222.incrementHull_subset,
    `Publication9.Revision20261222.lowFamily,
    `Publication9.Revision20261222.SliceScore.weighted,
    `Publication9.Revision20261222.lowFamily.closed,
    `Publication9.Revision20261222.lowFamily.convex,
    `Publication9.Revision20261222.lowFamily.laws,
    `Publication9.Revision20261222.exists_empty_lowFamily,
    `Publication9.Revision20261222.HasStar.exists_high_increment,
    `Publication9.Revision20261222.HasStar.exists_scaled_slice,
    `Publication9.Revision20261222.SliceScore,
    `Publication9.Revision20261222.SliceScore.weak,
    `Publication9.Revision20261222.IsSlice.normalize,
    `Publication9.Revision20261222.TreeSlice,
    `Publication9.Revision20261222.HasStar.exists_treeSlice,
    `Publication9.Revision20261222.TreeSlice.nonpos,
    `Publication9.Revision20261222.TreeTest.roots_of_closure,
    `Publication9.Revision20261222.TreeTest.roots_zero,
    `Publication9.Revision20261222.TreesAlong.succ,
    `Publication9.Revision20261222.exists_treesAlong,
    `Publication9.Revision20261222.TreeTest.continuous_value,
    `Publication9.Revision20261222.Oscillation.avoid,
    `Publication9.Revision20261222.Oscillation.cluster_mem,
    `Publication9.Revision20261222.Oscillation.small_open,
    `Publication9.Revision20261222.Oscillation.finite_list,
    `Publication9.Revision20261222.exists_treeTest_neighborhood,
    `Publication9.Revision20261222.TreeTest,
    `Publication9.Revision20261222.TreeTest.value,
    `Publication9.Revision20261222.TreeTest.limit,
    `Publication9.Revision20261222.TreeTest.roots,
    `Publication9.Revision20261222.TreeTest.precomp,
    `Publication9.Revision20261222.TreeTest.value_map,
    `Publication9.Revision20261222.TreeTest.roots_map,
    `Publication9.Revision20261222.TreesAlong,
    `Publication9.Revision20261222.TreePairTests,
    `Publication9.Revision20261222.exists_tree_contraction,
    `Publication9.Revision20261222.TreePairTests.nonempty,
    `Publication9.Revision20261222.TreePairTests.family,
    `Publication9.Revision20261222.exists_treePairFamily,
    `Publication9.Revision20261222.MinimalFamily.image_of_equivariant,
    `Publication9.Revision20261222.diagonalAction,
    `Publication9.Revision20261222.MinimalFamily.projections,
    `Publication9.Revision20261222.FamilyTests,
    `Publication9.Revision20261222.testLimit,
    `Publication9.Revision20261222.FamilyTests.compactFamily,
    `Publication9.Revision20261222.exists_minimalPairFamily,
    `Publication9.Revision20261222.exists_ultrafilterPairFamily,
    `Publication9.Revision20261222.exists_finite_norming,
    `Publication9.Revision20261222.Selection.choose_sequence,
    `Publication9.Revision20261222.Selection.converge,
    `Publication9.Revision20261222.weakly_convergent_selection,
    `Publication9.Revision20261222.adaptive_selection,
    `Publication9.Revision20261222.withOne_leftReversible,
    `Publication9.Revision20261222.invariant_adjoinIdentity,
    `Publication9.Revision20261222.minimal_adjoinIdentity,
    `Publication9.Revision20261222.commonFixed_adjoinIdentity,
    `Publication9.Revision20261222.exists_minimalFamily,
    `Publication9.Revision20261222.MinimalFamily.image_eq,
    `Publication9.Revision20261222.exists_constant_of_compact_max,
    `Publication9.Revision20261222.exists_affine_extrapolation,
    `Publication9.Revision20261222.le_on_affineSpan_of_constant,
    `Publication9.Revision20261222.le_on_closure_affineSpan_of_constant,
    `Publication9.Revision20261222.constant_profiles,
    `Publication9.Revision20261222.beta_compactFamily,
    `Publication9.Revision20261222.generalized_goebel,
    `Publication9.Revision20261222.asymptotic_profiles,
    `Publication9.Revision20261222.generalized_goebel_karlovitz,
    `Publication9.Revision20261222.flat_distance_profiles,
    `Publication9.semigroup_afps_radius,
    `Publication9.goebel_karlovitz_of_minimal,
    `Publication9.Revision20261222.ClosedConvexFamily,
    `Publication9.Revision20261222.exists_minimal_convex_family,
    `Publication9.Revision20261222.minimalProfileUnion,
    `Publication9.Revision20261222.ProfileFamily,
    `Publication9.Revision20261222.minimalProfileUnion_profiles,
    `Publication9.Revision20261222.imageHull,
    `Publication9.Revision20261222.HasImageProfile,
    `Publication9.Revision20261222.image_profile_le,
    `Publication9.Revision20261222.homothetyImage,
    `Publication9.Revision20261222.homothety_image_profile,
    `Publication9.Revision20261222.IncrementRepresentation,
    `Publication9.Revision20261222.Escapes,
    `Publication9.Revision20261222.increments,
    `Publication9.Revision20261222.IncrementRepresentation.mem_compact,
    `Publication9.Revision20261222.IncrementRepresentation.nonexpansive_limit,
    `Publication9.Revision20261222.IncrementRepresentation.norm_le,
    `Publication9.Revision20261222.IncrementRepresentation.comp,
    `Publication9.Revision20261222.increments_action,
    `Publication9.Revision20261222.scaledDifference,
    `Publication9.Revision20261222.scaledDifference_limits,
    `Publication9.Revision20261222.add_mem_closure_affineSpan,
    `Publication9.Revision20261222.inImageHull,
    `Publication9.Revision20261222.HasImageProfile.escapes,
    `Publication9.Revision20261222.increments_nonempty,
    `Publication9.Revision20261222.IncrementRepresentation.partialPoint,
    `Publication9.Revision20261222.IncrementRepresentation.piece,
    `Publication9.Revision20261222.IncrementRepresentation.weighted_piece,
    `Publication9.Revision20261222.IncrementRepresentation.piece_congr,
    `Publication9.Revision20261222.IncrementRepresentation.piece_rep,
    `Publication9.Revision20261222.IncrementRepresentation.comparison,
    `Publication9.Revision20261222.IncrementRepresentation.piece_mem,
    `Publication9.Revision20261222.IncrementRepresentation.value_bound,
    `Publication9.Revision20261222.IncrementRepresentation.continuous_piece,
    `Publication9.Revision20261222.IncrementRepresentation.boundedPiece,
    `Publication9.Revision20261222.IncrementRepresentation.continuous_weighted,
    `Publication9.Revision20261222.IncrementRepresentation.splitting,
    `Publication9.Revision20261222.IsTree,
    `Publication9.Revision20261222.HasTree,
    `Publication9.Revision20261222.hasTree_iff,
    `Publication9.Revision20261222.HasTree.root_mem,
    `Publication9.Revision20261222.HasTree.mono,
    `Publication9.Revision20261222.IsTree.inter_of_leaves,
    `Publication9.Revision20261222.HasTree.inter_of_leaves,
    `Publication9.Revision20261222.selectPath,
    `Publication9.Revision20261222.selectPath_nil,
    `Publication9.Revision20261222.selectPath_snoc,
    `Publication9.Revision20261222.length_selectPath,
    `Publication9.Revision20261222.IsTree.subtree,
    `Publication9.Revision20261222.IsTree.prune,
    `Publication9.Revision20261222.HasTree.prune,
    `Publication9.Revision20261222.IsTree.map,
    `Publication9.Revision20261222.HasTree.map,
    `Publication9.Revision20261222.IsSlice,
    `Publication9.Revision20261222.HasStarOn,
    `Publication9.Revision20261222.HasStar,
    `Publication9.Revision20261222.hasStarOn_iff_no_far_tree,
    `Publication9.Revision20261222.hasStarOn_of_small_slice,
    `Publication9.Revision20261222.hasStar_of_boundedSetDentability,
    `Publication9.Revision20261222.hasStar_of_rnp,
    `Publication9.Revision20261222.IsSlice.inter_of_closure_convexHull,
    `Publication9.Revision20261222.HasStarOn.of_closure_convexHull,
    `Publication9.Revision20261222.hasStar_of_closed_convex_test,
    `Publication9.Revision20261222.hasStar_iff_closed_convex_test,
    `Publication9.Revision20261222.IsTree.exists_leaf_of_small_weak_nhd,
    `Publication9.Revision20261222.hasStarOn_of_small_weak_neighborhoods,
    `Publication9.Revision20261222.hasStar_of_small_weak_neighborhoods,
    `Publication9.Revision20261222.IsSlice.pullback,
    `Publication9.Revision20261222.hasStar_of_embedding,
    `Publication9.Revision20261222.hasStar_of_bounded_below,
    `Publication9.Revision20261222.HasStar.submodule,
    `Publication9.Revision20261222.HasStar.of_equiv,
    `Publication9.Revision20261222.hasStar_iff_of_equiv,
    `Publication9.Revision20261222.farRoots,
    `Publication9.Revision20261222.farRoots_mono,
    `Publication9.Revision20261222.farRoots_subset,
    `Publication9.Revision20261222.closure_convexHull_farRoots,
    `Publication9.Revision20261222.not_hasStarOn_of_farRoots,
    `Publication9.Revision20261222.exists_countable_tree_of_farRoot,
    `Publication9.Revision20261222.exists_countable_farRoots_witness,
    `Publication9.Revision20261222.exists_countable_farRoots,
    `Publication9.Revision20261222.exists_countable_not_hasStarOn,
    `Publication9.Revision20261222.HasTree.toSubmodule,
    `Publication9.Revision20261222.hasStarOn_of_submodule,
    `Publication9.Revision20261222.exists_separable_not_hasStarOn,
    `Publication9.Revision20261222.hasStar_iff_separable,
    `Publication9.Revision20261222.exists_weight_ge_third,
    `Publication9.Revision20261222.exists_affine_of_plane_convexHull,
    `Publication9.Revision20261222.HasTree.affine_far,
    `Publication9.Revision20261222.exists_farTree_two_halfSpaces,
    `Publication9.Revision20261222.HasTree.leaf_dichotomy,
    `Publication9.Revision20261222.HasStar.exists_slice_on_image,
    `Publication9.Revision20261222.HasStar.prod,
    `Publication9.Revision20261222.hasStar_subsingleton,
    `Publication9.Revision20261222.hasStar_pi_option,
    `Publication9.Revision20261222.hasStar_pi,
    `Publication9.Revision20261222.differenceSpan,
    `Publication9.Revision20261222.sub_mem_differenceSpan,
    `Publication9.Revision20261222.differenceSpan_mono,
    `Publication9.Revision20261222.closedSpan_eq_differenceSpan_sup,
    `Publication9.Revision20261222.HasStar.of_submodule_le,
    `Publication9.Revision20261222.hasStar_real,
    `Publication9.Revision20261222.HasStar.sup_singleton,
    `Publication9.Revision20261222.hasStar_closedSpan_iff_differenceSpan,
    `Publication9.Revision20261222.exists_countable_closedSpan,
    `Publication9.Revision20261222.exists_sequence_differenceSpan,
    `Publication9.Revision20261222.exists_sequence_not_hasStar,
    `Publication9.Revision20261222.differenceSpan_range_le,
    `Publication9.Revision20261222.differenceSpan_range_rescale,
    `Publication9.Revision20261222.exists_small_sequence_same_differenceSpan,
    `Publication9.Revision20261222.exists_small_sequence_not_hasStar,
    `Publication9.Revision20261222.SzlenkSmall,
    `Publication9.Revision20261222.szlenkDeriv,
    `Publication9.Revision20261222.szlenkSmall_iff_ediam,
    `Publication9.Revision20261222.szlenkDeriv_subset,
    `Publication9.Revision20261222.exists_small_of_notMem_szlenkDeriv,
    `Publication9.Revision20261222.szlenkDeriv_mono,
    `Publication9.Revision20261222.szlenkDeriv_eq_diff,
    `Publication9.Revision20261222.isCompact_szlenkDeriv,
    `Publication9.Revision20261222.szlenkIter,
    `Publication9.Revision20261222.mem_szlenkIter_zero,
    `Publication9.Revision20261222.szlenkIter_succ,
    `Publication9.Revision20261222.szlenkIter_antitone,
    `Publication9.Revision20261222.isCompact_szlenkIter,
    `Publication9.Revision20261222.norm_le_one_of_mem_szlenkIter,
    `Publication9.Revision20261222.abs_apply_le_of_mem_szlenkIter,
    `Publication9.Revision20261222.szlenkIter_eq_empty_of_le,
    `Publication9.Revision20261222.SzlenkLEOmega,
    `Publication9.Revision20261222.iInter_szlenkIter_eq_empty_iff,
    `Publication9.Revision20261222.szlenkLEOmega_iff_iInter,
    `Publication9.Revision20261222.pos_of_szlenkIter_eq_empty,
    `Publication9.Revision20261222.SzlenkBound,
    `Publication9.Revision20261222.SzlenkBound.norm_le,
    `Publication9.Revision20261222.szlenkBound_zero,
    `Publication9.Revision20261222.SzlenkBound.eventually_level,
    `Publication9.Revision20261222.SzlenkBound.eventually_add,
    `Publication9.Revision20261222.IsTree.szlenk_branch,
    `Publication9.Revision20261222.SzlenkLEOmega.hasStar,
    `Publication9.Revision20261222.SzlenkLEOmega.rf0InvLR,
    `Publication9.Revision20261222.HasNormalStructureStar.image,
    `Publication9.Revision20261222.FactorsThroughProduct,
    `Publication9.Revision20261222.FactorsThroughPower.product,
    `Publication9.Revision20261222.FactorsThroughProduct.common,
    `Publication9.Revision20261222.subsingleton_of_common_factor,
    `Publication9.Revision20261222.FactorsThroughProduct.subsingleton,
    `Publication9.Revision20261222.product_factor_retraction,
    `Publication9.Revision20261222.rf0InvLR_pi,
    `Publication9.Revision20261222.rf0InvLR_pi_of_factors,
    `Publication9.Revision20261222.farPoints,
    `Publication9.Revision20261222.farPoints_mono,
    `Publication9.Revision20261222.dentability_of_bounded_below,
    `Publication9.Revision20261222.dentability_innerProductSpace,
    `Publication9.Revision20261222.dentability_finiteDimensional,
    `Publication9.Revision20261222.hasRNP_of_bounded_below,
    `Publication9.Revision20261222.hasRNP_submodule,
    `Publication9.Revision20261222.hasRNP_of_submodule_le,
    `Publication9.Revision20261222.hasRNP_of_equiv,
    `Publication9.Revision20261222.hasRNP_iff_of_equiv,
    `Publication9.Revision20261222.hasRNP_finiteDimensional,
    `Publication9.Revision20261222.variation_mapRangeL_lt_top,
    `Publication9.Revision20261222.hasRNP_prod,
    `Publication9.Revision20261222.hasRNP_sup_singleton,
    `Publication9.Revision20261222.hasRNP_closedSpan_iff_differenceSpan,
    `Publication9.Revision20261222.exists_countable_farPoints,
    `Publication9.Revision20261222.not_dentability_of_farPoints,
    `Publication9.Revision20261222.exists_countable_not_hasRNP,
    `Publication9.Revision20261222.hasRNP_iff_separable,
    `Publication9.Revision20261222.exists_sequence_not_hasRNP,
    `Publication9.Revision20261222.exists_small_sequence_not_hasRNP,
    `Publication9.Revision20261222.IsSubspaceProperty,
    `Publication9.Revision20261222.isClosed_differenceSpan,
    `Publication9.Revision20261222.IsSubspaceProperty.differenceSpan_mono,
    `Publication9.Revision20261222.starProperty,
    `Publication9.Revision20261222.isSubspaceProperty_star,
    `Publication9.Revision20261222.HasNormalStructureRel,
    `Publication9.Revision20261222.FlatProfileCriterionRel,
    `Publication9.Revision20261222.FlatProfileCriterionRel.normalStructure,
    `Publication9.Revision20261222.DiametralSequenceCriterionRel,
    `Publication9.Revision20261222.WeakDiametralSequenceCriterionRel,
    `Publication9.Revision20261222.HasNormalStructureRel.sequenceCriterion,
    `Publication9.Revision20261222.DiametralSequenceCriterionRel.weak,
    `Publication9.Revision20261222.IsSubspaceProperty.diam_pos,
    `Publication9.Revision20261222.HasNormalStructureRel.flatProfileCriterion,
    `Publication9.Revision20261222.normalStructureRel_iff_flatProfile,
    `Publication9.Revision20261222.FlatDistanceProfile.exists_weak_diametral_sequence_rel,
    `Publication9.Revision20261222.WeakDiametralSequenceCriterionRel.flatProfileCriterion,
    `Publication9.Revision20261222.normalStructureRel_iff_weakDiametralSequence,
    `Publication9.Revision20261222.normalStructureRel_iff_diametralSequence,
    `Publication9.Revision20261222.flat_profile_equivalences,
    `Publication9.Revision20261222.rnpProperty,
    `Publication9.Revision20261222.isSubspaceProperty_rnp,
    `Publication9.Revision20261222.HasNormalStructureRNP,
    `Publication9.Revision20261222.hasNormalStructureRNP_iff_rel,
    `Publication9.Revision20261222.flat_profile_equivalences_rnp,
    `Publication9.Revision20261222.HasNormalStructureRNP.star,
    `Publication9.Revision20261222.HasNormalStructureRNP.of_hasRNP,
    `Publication9.Revision20261222.ProjectionNorms.cauchySeq,
    `Publication9.Revision20261222.lintegral_eNorm_le_variation,
    `Publication9.Revision20261222.SumCoordinates.coord_sum_mem,
    `Publication9.Revision20261222.SumCoordinates.coord_sum_notMem,
    `Publication9.Revision20261222.SumCoordinates.cut_sum,
    `Publication9.Revision20261222.SumCoordinates.countable_support,
    `Publication9.Revision20261222.AbsoluteSum.hasRNP_of_exhaustion,
    `Publication9.Revision20261222.AbsoluteSum.hasRNP_of_countable,
    `Publication9.Revision20261222.AbsoluteSum.hasRNP,
    `Publication9.Revision20261222.SumCoordinates.isClosed_subspaceSum,
    `Publication9.Revision20261222.AbsoluteSum.differenceSpan_coordinate_rel,
    `Publication9.Revision20261222.HasNormalStructure.rnp,
    `Publication9.Revision20261222.normalStructureRNP_of_rnp_or_weakNormal,
    `Publication9.Revision20261222.AbsoluteSum.hasRNP_differenceSpan,
    `Publication9.Revision20261222.AbsoluteSum.normalStructureRNP,
    `Publication9.Revision20261222.AbsoluteSum.normalStructureRNP_of_factors,
    `Publication9.Revision20261222.AbsoluteSum.rf0InvLR_of_rnp,
    `Publication9.Revision20261222.rf0InvLR_pi_of_rnp,
    `Publication9.Revision20261222.cZeroSubmodule,
    `Publication9.Revision20261222.CZeroSum,
    `Publication9.Revision20261222.isClosed_cZeroSubmodule,
    `Publication9.Revision20261222.cZeroSum_norm_coord_le,
    `Publication9.Revision20261222.cZeroSum_norm_le_iff,
    `Publication9.Revision20261222.cZeroPut,
    `Publication9.Revision20261222.cZeroPut_same,
    `Publication9.Revision20261222.cZeroPut_other,
    `Publication9.Revision20261222.norm_cZeroPut,
    `Publication9.Revision20261222.cZeroSum_expansion,
    `Publication9.Revision20261222.cZeroCoordinates,
    `Publication9.Revision20261222.cZeroCoordinates_coord,
    `Publication9.Revision20261222.norm_cZero_cut_le,
    `Publication9.Revision20261222.cZeroVanish,
    `Publication9.Revision20261222.isClosed_cZeroVanish,
    `Publication9.Revision20261222.cut_mem_cZeroVanish,
    `Publication9.Revision20261222.cZeroPut_mem_cZeroVanish,
    `Publication9.Revision20261222.cZeroSum_norm_add_put_le,
    `Publication9.Revision20261222.weakTendsto_of_dual,
    `Publication9.Revision20261222.cZeroUnit,
    `Publication9.Revision20261222.cZeroUnit_apply,
    `Publication9.Revision20261222.cZero_norm_le,
    `Publication9.Revision20261222.norm_cZeroUnit,
    `Publication9.Revision20261222.norm_sum_cZeroUnit_le,
    `Publication9.Revision20261222.tendsto_dual_cZeroUnit,
    `Publication9.Revision20261222.weakTendsto_cZeroUnit,
    `Publication9.Revision20261222.rowPut,
    `Publication9.Revision20261222.rowPut_same,
    `Publication9.Revision20261222.rowPut_other,
    `Publication9.Revision20261222.norm_rowPut,
    `Publication9.Revision20261222.norm_add_rowPut,
    `Publication9.Revision20261222.LoneRow,
    `Publication9.Revision20261222.weakTendsto_add_cZeroUnit,
    `Publication9.Revision20261222.hasTree_of_row,
    `Publication9.Revision20261222.not_hasStar_of_ball_trees,
    `Publication9.Revision20261222.RowSum,
    `Publication9.Revision20261222.ExampleX,
    `Publication9.Revision20261222.exampleX_norm_le_iff,
    `Publication9.Revision20261222.exampleTail,
    `Publication9.Revision20261222.isOpen_weak_halfSpace,
    `Publication9.Revision20261222.isClosed_exampleTail,
    `Publication9.Revision20261222.exampleTail_far_tree,
    `Publication9.Revision20261222.not_hasStar_exampleTail,
    `Publication9.Revision20261222.not_hasStar_exampleX,
    `Publication9.Revision20261222.subWeights,
    `Publication9.Revision20261222.subWeights_le_one,
    `Publication9.Revision20261222.subWeights_summable,
    `Publication9.Revision20261222.subWeights_tsum_le,
    `Publication9.Revision20261222.isCompact_subWeights,
    `Publication9.Revision20261222.convex_subWeights,
    `Publication9.Revision20261222.zero_mem_subWeights,
    `Publication9.Revision20261222.single_mem_subWeights,
    `Publication9.Revision20261222.nullSimplex,
    `Publication9.Revision20261222.zero_mem_nullSimplex,
    `Publication9.Revision20261222.mem_nullSimplex_self,
    `Publication9.Revision20261222.convex_nullSimplex,
    `Publication9.Revision20261222.isClosed_nullSimplex,
    `Publication9.Revision20261222.weakTendsto_dual,
    `Publication9.Revision20261222.exists_norm_le_of_weakNull,
    `Publication9.Revision20261222.summable_subWeights_smul,
    `Publication9.Revision20261222.continuous_weighted_tsum,
    `Publication9.Revision20261222.weaklyCompact_weighted_sums,
    `Publication9.Revision20261222.nullSimplex_eq_image,
    `Publication9.Revision20261222.weaklyCompact_nullSimplex,
    `Publication9.Revision20261222.RealL2,
    `Publication9.Revision20261222.ExampleY,
    `Publication9.Revision20261222.exampleYVal,
    `Publication9.Revision20261222.exampleYEmbed,
    `Publication9.Revision20261222.exampleYEmbed_injective,
    `Publication9.Revision20261222.exampleY_norm,
    `Publication9.Revision20261222.exampleY_coord_le,
    `Publication9.Revision20261222.exampleY_norm_le_iff,
    `Publication9.Revision20261222.exampleY_norm_le,
    `Publication9.Revision20261222.exampleY_val_norm_le,
    `Publication9.Revision20261222.exampleYEquiv,
    `Publication9.Revision20261222.l2Unit,
    `Publication9.Revision20261222.l2Unit_apply,
    `Publication9.Revision20261222.tendsto_l2_coord,
    `Publication9.Revision20261222.weakTendsto_l2Unit,
    `Publication9.Revision20261222.exampleYUnit,
    `Publication9.Revision20261222.exampleYUnit_apply,
    `Publication9.Revision20261222.weakTendsto_exampleYUnit,
    `Publication9.Revision20261222.exampleHY,
    `Publication9.Revision20261222.weaklyCompact_exampleHY,
    `Publication9.Revision20261222.exampleYCoord,
    `Publication9.Revision20261222.exampleYVal_tsum,
    `Publication9.Revision20261222.mem_exampleHY_iff,
    `Publication9.Revision20261222.exampleHY_dist_le,
    `Publication9.Revision20261222.one_sub_le_dist_unit,
    `Publication9.Revision20261222.isLUB_dist_exampleHY,
    `Publication9.Revision20261222.diam_exampleHY,
    `Publication9.Revision20261222.isDiametral_exampleHY,
    `Publication9.Revision20261222.mem_nullSimplex_iff,
    `Publication9.Revision20261222.ExampleIndex,
    `Publication9.Revision20261222.exampleEnum,
    `Publication9.Revision20261222.cZero_norm_apply_le,
    `Publication9.Revision20261222.exampleX_index_le,
    `Publication9.Revision20261222.exampleXCoord,
    `Publication9.Revision20261222.exampleXCoord_le,
    `Publication9.Revision20261222.exampleX_ext,
    `Publication9.Revision20261222.exampleXPlace,
    `Publication9.Revision20261222.exampleXPlace_apply,
    `Publication9.Revision20261222.norm_sum_cZeroPut_le,
    `Publication9.Revision20261222.finite_exampleXPlace_large,
    `Publication9.Revision20261222.exampleXUnit,
    `Publication9.Revision20261222.exampleXCoord_unit,
    `Publication9.Revision20261222.norm_exampleXUnit,
    `Publication9.Revision20261222.weakTendsto_exampleXUnit,
    `Publication9.Revision20261222.exampleHX,
    `Publication9.Revision20261222.weaklyCompact_exampleHX,
    `Publication9.Revision20261222.mem_exampleHX_iff,
    `Publication9.Revision20261222.exampleZWeight,
    `Publication9.Revision20261222.exampleZWeight_pos,
    `Publication9.Revision20261222.hasSum_exampleZWeight,
    `Publication9.Revision20261222.exampleZ_term_le,
    `Publication9.Revision20261222.summable_exampleZ,
    `Publication9.Revision20261222.tsum_exampleZ_le,
    `Publication9.Revision20261222.exampleZ_sq,
    `Publication9.Revision20261222.exampleZWeighted,
    `Publication9.Revision20261222.exampleZWeighted_norm_sq,
    `Publication9.Revision20261222.ExampleZ,
    `Publication9.Revision20261222.exampleZVal,
    `Publication9.Revision20261222.exampleZEmbed,
    `Publication9.Revision20261222.exampleZEmbed_injective,
    `Publication9.Revision20261222.exampleZ_norm_sq_eq,
    `Publication9.Revision20261222.exampleZ_norm_sq,
    `Publication9.Revision20261222.exampleZ_val_norm_le,
    `Publication9.Revision20261222.exampleZ_norm_le,
    `Publication9.Revision20261222.exampleZEquiv,
    `Publication9.Revision20261222.exampleZUnit,
    `Publication9.Revision20261222.weakTendsto_exampleZUnit,
    `Publication9.Revision20261222.exampleHZ,
    `Publication9.Revision20261222.weaklyCompact_exampleHZ,
    `Publication9.Revision20261222.mem_exampleHZ_iff,
    `Publication9.Revision20261222.mem_exampleHZ_iff_val,
    `Publication9.Revision20261222.half_sum_norm_sq_le,
    `Publication9.Revision20261222.exampleZ_midpoint_sq,
    `Publication9.Revision20261222.exampleZ_midpoint_diam,
    `Publication9.Revision20261222.exampleZ_iSup_midpoint,
    `Publication9.Revision20261222.exampleZ_gap_pos,
    `Publication9.Revision20261222.hasNormalStructure_exampleZ,
    `Publication9.Revision20261222.hasWeakNormalStructure_exampleZ,
    `Publication9.Revision20261222.not_hasStar_exampleZ,
    `Publication9.Revision20261222.PairFamily,
    `Publication9.Revision20261222.pairInl,
    `Publication9.Revision20261222.pairInr,
    `Publication9.Revision20261222.pairInl_add_pairInr,
    `Publication9.Revision20261222.norm_pairInl,
    `Publication9.Revision20261222.norm_pairInr,
    `Publication9.Revision20261222.pairCoordinates,
    `Publication9.Revision20261222.planeCoordinates,
    `Publication9.Revision20261222.pairNorms,
    `Publication9.Revision20261222.pair_absoluteSum,
    `Publication9.Revision20261222.weaklyCompact_add,
    `Publication9.Revision20261222.pairSet,
    `Publication9.Revision20261222.weaklyCompact_pairSet,
    `Publication9.Revision20261222.convex_pairSet,
    `Publication9.Revision20261222.weaklyCompact_prod,
    `Publication9.Revision20261222.normalStructureStar_pair,
    `Publication9.Revision20261222.rf0InvLR_prod,
    `Publication9.Revision20261222.ltwoCoordinates,
    `Publication9.Revision20261222.l2Coordinates,
    `Publication9.Revision20261222.l2_norm_sq,
    `Publication9.Revision20261222.l2_absoluteNorm,
    `Publication9.Revision20261222.l2Abs,
    `Publication9.Revision20261222.hasStar_l2,
    `Publication9.Revision20261222.hasStar_exampleY,
    `Publication9.Revision20261222.eq_top_of_exampleYUnit_mem,
    `Publication9.Revision20261222.eq_top_of_cZeroUnit_mem,
    `Publication9.Revision20261222.eq_top_of_exampleXUnit_mem,
    `Publication9.Revision20261222.eq_top_of_exampleZUnit_mem,
    `Publication9.Revision20261222.norm_exampleZVal_le,
    `Publication9.Revision20261222.exampleHZ_dist_le,
    `Publication9.Revision20261222.diam_exampleHZ_le,
    `Publication9.Revision20261222.exampleC,
    `Publication9.Revision20261222.exampleCMax,
    `Publication9.Revision20261222.weaklyCompact_exampleC,
    `Publication9.Revision20261222.convex_exampleC,
    `Publication9.Revision20261222.zero_mem_exampleC,
    `Publication9.Revision20261222.weaklyCompact_exampleCMax,
    `Publication9.Revision20261222.convex_exampleCMax,
    `Publication9.Revision20261222.hasNormalStructureStar_exampleC,
    `Publication9.Revision20261222.rf0InvLR_exampleC,
    `Publication9.Revision20261222.IsDiametral.image,
    `Publication9.Revision20261222.not_hasNormalStructure_exampleC,
    `Publication9.Revision20261222.differenceSpan_exampleC,
    `Publication9.Revision20261222.not_hasStar_differenceSpan_exampleC,
    `Publication9.Revision20261222.exampleThird,
    `Publication9.Revision20261222.exampleThird_subset,
    `Publication9.Revision20261222.zero_mem_exampleThird,
    `Publication9.Revision20261222.convex_exampleThird,
    `Publication9.Revision20261222.isClosed_exampleThird,
    `Publication9.Revision20261222.exampleThird_dist_le,
    `Publication9.Revision20261222.isLUB_dist_exampleThird,
    `Publication9.Revision20261222.diam_exampleThird,
    `Publication9.Revision20261222.isDiametral_exampleThird,
    `Publication9.Revision20261222.not_hasStar_differenceSpan_exampleThird,
    `Publication9.Revision20261222.not_hasNormalStructureStar_exampleCMax,
    `Publication9.Revision20261222.rf0InvLR_exampleCMax,
    `Publication9.Revision20261222.exists_smul_sub_of_mem_span,
    `Publication9.Revision20261222.exists_linearPart,
    `Publication9.Revision20261222.powerSub,
    `Publication9.Revision20261222.exists_power_linearPart,
    `Publication9.Revision20261222.powerComponent,
    `Publication9.Revision20261222.sum_powerComponent,
    `Publication9.Revision20261222.sum_norm_powerComponent_le,
    `Publication9.Revision20261222.powerComponent_eq_norm,
    `Publication9.Revision20261222.InclusionFactorization,
    `Publication9.Revision20261222.exists_inclusionFactorization,
    `Publication9.Revision20261222.factorHull,
    `Publication9.Revision20261222.mem_factorHull,
    `Publication9.Revision20261222.factorHull_subset,
    `Publication9.Revision20261222.InclusionFactorization.exists_norming,
    `Publication9.Revision20261222.HasNormalStructureStar.hasStar_of_tendsto_dist,
    `Publication9.Revision20261222.InclusionFactorization.hasStar_factorHull,
    `Publication9.Revision20261222.exampleRow,
    `Publication9.Revision20261222.norm_exampleXCoord_le,
    `Publication9.Revision20261222.exampleHX_norm_le,
    `Publication9.Revision20261222.norm_exampleXUnit_sub_le,
    `Publication9.Revision20261222.exampleXCoord_unit_sub,
    `Publication9.Revision20261222.norm_exampleXUnit_sub,
    `Publication9.Revision20261222.dense_exampleHX_finite,
    `Publication9.Revision20261222.activeCoordinates,
    `Publication9.Revision20261222.InclusionFactorization.hasStar_of_active,
    `Publication9.Revision20261222.exampleHX_factorization,
    `Publication9.Revision20261222.gridMean,
    `Publication9.Revision20261222.gridMean_apply,
    `Publication9.Revision20261222.gridMean_mem,
    `Publication9.Revision20261222.norm_gridMean_le,
    `Publication9.Revision20261222.gridMean_map,
    `Publication9.Revision20261222.gridMean_update,
    `Publication9.Revision20261222.gridPoint,
    `Publication9.Revision20261222.gridPoint_mem,
    `Publication9.Revision20261222.facePoint,
    `Publication9.Revision20261222.facePoint_self,
    `Publication9.Revision20261222.facePoint_ne,
    `Publication9.Revision20261222.gridIncrement,
    `Publication9.Revision20261222.sum_fin_shift,
    `Publication9.Revision20261222.gridMean_shift_single,
    `Publication9.Revision20261222.gridMean_shift,
    `Publication9.Revision20261222.norm_sum_gridIncrement_le,
    `Publication9.Revision20261222.boxPoint,
    `Publication9.Revision20261222.boxPoint_sub,
    `Publication9.Revision20261222.gridFloor,
    `Publication9.Revision20261222.tendsto_gridFloor,
    `Publication9.Revision20261222.gridFloor_zero,
    `Publication9.Revision20261222.floor_mul_le,
    `Publication9.Revision20261222.exists_grid_differences,
    `Publication9.Revision20261222.exists_box_linearization,
    `Publication9.Revision20261222.HasStar.of_le,
    `Publication9.Revision20261222.hasStar_of_box_lift,
    `Publication9.Revision20261222.exampleTailMap,
    `Publication9.Revision20261222.exampleTailMap_row,
    `Publication9.Revision20261222.exampleTailMap_eq_self,
    `Publication9.Revision20261222.exampleXUnit_mem_tail,
    `Publication9.Revision20261222.exampleTail_le_span,
    `Publication9.Revision20261222.sum_smul_mem_exampleHX,
    `Publication9.Revision20261222.exists_tail_inactive,
    `Publication9.Revision20261222.hasStar_pi_submodule,
    `Publication9.Revision20261222.box_weights_sum_le,
    `Publication9.Revision20261222.InclusionFactorization.false_of_exampleHX,
    `Publication9.Revision20261222.not_exists_exampleHX_factorization,
    `Publication9.Revision20261222.cZeroMk,
    `Publication9.Revision20261222.cZeroBox,
    `Publication9.Revision20261222.convex_cZeroBox,
    `Publication9.Revision20261222.norm_sub_cut_le,
    `Publication9.Revision20261222.weaklyCompact_cZeroBox,
    `Publication9.Revision20261222.cZero_abs_le,
    `Publication9.Revision20261222.cZero_tendsto,
    `Publication9.Revision20261222.otherSup,
    `Publication9.Revision20261222.le_otherSup,
    `Publication9.Revision20261222.otherSup_le,
    `Publication9.Revision20261222.otherSup_nonneg,
    `Publication9.Revision20261222.otherSup_sub_le,
    `Publication9.Revision20261222.shiftValue,
    `Publication9.Revision20261222.shiftValue_nonneg,
    `Publication9.Revision20261222.shiftValue_le,
    `Publication9.Revision20261222.shiftMap,
    `Publication9.Revision20261222.shiftMap_apply,
    `Publication9.Revision20261222.norm_shiftMap_sub_le,
    `Publication9.Revision20261222.shiftMap_support,
    `Publication9.Revision20261222.exists_shiftMap_eq,
    `Publication9.Revision20261222.otherSup_smul_unit_same,
    `Publication9.Revision20261222.shiftMap_smul_unit_succ,
    `Publication9.Revision20261222.shiftMap_smul_unit_zero,
    `Publication9.Revision20261222.shiftMap_zero,
    `Publication9.Revision20261222.shiftMap_iterate_unit,
    `Publication9.Revision20261222.exists_shiftMap_iterate_eq_zero,
    `Publication9.Revision20261222.exampleHZero,
    `Publication9.Revision20261222.weaklyCompact_exampleHZero,
    `Publication9.Revision20261222.norm_le_one_of_mem_nullSimplex,
    `Publication9.Revision20261222.shiftMap_mem_exampleHZero,
    `Publication9.Revision20261222.CoverSpace,
    `Publication9.Revision20261222.coverBox,
    `Publication9.Revision20261222.coverSet,
    `Publication9.Revision20261222.norm_le_of_mem_coverFactor,
    `Publication9.Revision20261222.weaklyCompact_coverBox,
    `Publication9.Revision20261222.convex_coverSet,
    `Publication9.Revision20261222.weaklyCompact_coverSet,
    `Publication9.Revision20261222.zero_mem_coverFactor,
    `Publication9.Revision20261222.zero_mem_coverSet,
    `Publication9.Revision20261222.dampFactor,
    `Publication9.Revision20261222.dampFactor_mem,
    `Publication9.Revision20261222.dampFactor_sub_le,
    `Publication9.Revision20261222.damp,
    `Publication9.Revision20261222.damp_apply,
    `Publication9.Revision20261222.damp_zero_left,
    `Publication9.Revision20261222.damp_mem,
    `Publication9.Revision20261222.norm_damp_sub_le,
    `Publication9.Revision20261222.coverMap,
    `Publication9.Revision20261222.coverMap_mapsTo,
    `Publication9.Revision20261222.coverMap_nonexpansive,
    `Publication9.Revision20261222.coverMap_iterate_fst,
    `Publication9.Revision20261222.exists_coverMap_iterate_eq_zero,
    `Publication9.Revision20261222.coverAction,
    `Publication9.Revision20261222.coverAction_map,
    `Publication9.Revision20261222.leftReversible_coverAction,
    `Publication9.Revision20261222.coverPart,
    `Publication9.Revision20261222.coverSet_eq_iUnion,
    `Publication9.Revision20261222.coverPart_factorization,
    `Publication9.Revision20261222.coverPart_factorsThroughPower,
    `Publication9.Revision20261222.hasNormalStructureStar_singleton,
    `Publication9.Revision20261222.coverSet_countable_cover,
    `Publication9.Revision20261222.dist_smul_nonneg,
    `Publication9.Revision20261222.differenceSpan_smul,
    `Publication9.Revision20261222.IsDiametral.smul,
    `Publication9.Revision20261222.HasNormalStructureStar.smul,
    `Publication9.Revision20261222.coverMap_iterate_snd,
    `Publication9.Revision20261222.coverFibre,
    `Publication9.Revision20261222.coverFibre_mem,
    `Publication9.Revision20261222.dist_coverFibre,
    `Publication9.Revision20261222.continuous_coverFibre,
    `Publication9.Revision20261222.coverCoord,
    `Publication9.Revision20261222.dist_coverCoord_le,
    `Publication9.Revision20261222.not_mapsTo_coverFibre,
    `Publication9.Revision20261222.not_exists_finite_cover,
    `Publication9.Revision20261222.lpCoordinates,
    `Publication9.Revision20261222.lpNorms,
    `Publication9.Revision20261222.lp_norm_eq_of_coord,
    `Publication9.Revision20261222.lp_absoluteSum,
    `Publication9.Revision20261222.hasStar_lp,
    `Publication9.Revision20261222.normalStructureStar_lp,
    `Publication9.Revision20261222.normalStructureStar_lp_of_factors,
    `Publication9.Revision20261222.rf0InvLR_lp,
    `Publication9.Revision20261222.uniformConvexSpace_ltwo,
    `Publication9.Revision20261222.hasStar_ltwo,
    `Publication9.Revision20261222.normalStructureStar_ltwo,
    `Publication9.Revision20261222.normalStructureStar_ltwo_of_factors,
    `Publication9.Revision20261222.rf0InvLR_ltwo,
    `Publication9.Revision20261222.normalStructureStar_of_rnp_or_szlenk,
    `Publication9.Revision20261222.factor_retraction_of_rnp_or_szlenk,
    `Publication9.Revision20261222.rf0InvLR_of_rnp,
    `Publication9.Revision20261222.group_leftReversible,
    `Publication9.Revision20261222.rf0InvLR_of_bounded_below_cZero,
    `Publication9.Revision20261222.constant_of_continuous_convex,
    `Publication9.Revision20261222.rnp_iff_small_slices,
    `Publication9.Revision20261222.rpowGap,
    `Publication9.Revision20261222.rpowGap_pos,
    `Publication9.Revision20261222.rpowGap_nonneg,
    `Publication9.Revision20261222.rpowGap_mul,
    `Publication9.Revision20261222.exists_abs_sub_rpow_le,
    `Publication9.Revision20261222.uniformConvexSpace_lp,
    `Publication9.Revision20261222.hasStar_lpSum,
    `Publication9.Revision20261222.normalStructureStar_lpSum,
    `Publication9.Revision20261222.normalStructureStar_lpSum_of_factors,
    `Publication9.Revision20261222.rf0InvLR_lpSum,
    `Publication9.Revision20261222.dyadicGrid,
    `Publication9.Revision20261222.dyadicDist,
    `Publication9.Revision20261222.dyadicDist_nonneg,
    `Publication9.Revision20261222.dyadicDist_lipschitz,
    `Publication9.Revision20261222.dyadicDist_eq,
    `Publication9.Revision20261222.exists_dyadic_near,
    `Publication9.Revision20261222.dyadicDist_le,
    `Publication9.Revision20261222.exists_hasDerivAt_dyadicDist,
    `Publication9.Revision20261222.sum_dyadicDist_le,
    `Publication9.Revision20261222.dyadicCurve,
    `Publication9.Revision20261222.dyadicCurve_lipschitz,
    `Publication9.Revision20261222.cZeroCoord,
    `Publication9.Revision20261222.mem_exampleHZero_iff,
    `Publication9.Revision20261222.dyadicCurve_mem,
    `Publication9.Revision20261222.not_differentiableAt_dyadicCurve,
    `Publication9.Revision20261222.volume_differentiable_dyadicCurve,
    `Publication9.Revision20261222.LipschitzCurveCondition,
    `Publication9.Revision20261222.not_lipschitzCurveCondition_exampleHZero,
    `Publication9.Revision20261222.exampleHZero_dist_le,
    `Publication9.Revision20261222.one_sub_le_dist_cZeroUnit,
    `Publication9.Revision20261222.isLUB_dist_exampleHZero,
    `Publication9.Revision20261222.diam_exampleHZero,
    `Publication9.Revision20261222.isDiametral_exampleHZero,
    `Publication9.Revision20261222.not_hasNormalStructure_exampleHZero,
    `Publication9.Revision20261222.FactorsThroughProduct.retractLift,
    `Publication9.Revision20261222.product_factor_retraction_on_retract,
    `Publication9.Revision20261222.rightAmenable_product_factor_retraction,
    `Publication9.Revision20261222.ltwoBox,
    `Publication9.Revision20261222.convex_ltwoBox,
    `Publication9.Revision20261222.weaklyCompact_ltwoBox,
    `Publication9.Revision20261222.hasNormalStructureStar_ltwoBox,
    `Publication9.Revision20261222.FactorsThroughProduct.power,
    `Publication9.Revision20261222.not_exists_finite_product_cover,
    `Publication9.Revision20261222.product_factor_retraction_of_sequences,
    `Publication9.Revision20261222.product_factor_retraction_of_rnp_or_szlenk,
    `Publication9.Revision20261222.HasSchur,
    `Publication9.Revision20261222.weakTendsto_clm,
    `Publication9.Revision20261222.hasSchur_finiteDimensional,
    `Publication9.Revision20261222.HasSchur.of_bounded_below,
    `Publication9.Revision20261222.IsTree.norm_branch,
    `Publication9.Revision20261222.hasStar_of_norm_step,
    `Publication9.Revision20261222.cZeroSum_eventually_norm_add_le,
    `Publication9.Revision20261222.cZeroSum_limsup_norm_add_le,
    `Publication9.Revision20261222.hasStar_cZeroSum_of_schur,
    `Publication9.Revision20261222.hasStar_of_bounded_below_cZeroSum,
    `Publication9.Revision20261222.rf0InvLR_of_bounded_below_cZeroSum,
    `Publication9.Revision20261222.cZeroSumMap,
    `Publication9.Revision20261222.loneRowExtend,
    `Publication9.Revision20261222.hasStar_loneRow,
    `Publication9.Revision20261222.not_hasStar_cZeroSum_lone,
    `Publication9.Revision20261222.IsNonexpansiveOn.iterate,
    `Publication9.Revision20261222.powerAction,
    `Publication9.Revision20261222.powerAction_map,
    `Publication9.Revision20261222.fixed_of_mem_commonFixed,
    `Publication9.Revision20261222.FixedPointFree,
    `Publication9.Revision20261222.FixedPointFree.not_commonFixed,
    `Publication9.Revision20261222.FixedPointFree.not_rf0InvLR,
    `Publication9.Revision20261222.FixedPointFree.exists_normalized,
    `Publication9.Revision20261222.FixedPointFree.not_normalStructureStar,
    `Publication9.Revision20261222.FixedPointFree.not_hasStar,
    `Publication9.Revision20261222.FixedPointFree.not_exists_factorization,
    `Publication9.Revision20261222.hasNormalStructure_of_isCompact,
    `Publication9.Revision20261222.HasNormalStructureStar.mono,
    `Publication9.Revision20261222.hasNormalStructureStar_of_isCompact,
    `Publication9.Revision20261222.isCompact_nullSimplex,
    `Publication9.Revision20261222.norm_le_of_mem_nullSimplex,
    `Publication9.Revision20261222.dist_le_one_of_mem_nullSimplex,
    `Publication9.Revision20261222.diam_nullSimplex_le,
    `Publication9.Revision20261222.differenceSpan_nullSimplex_eq_top,
    `Publication9.Revision20261222.exists_null_sequence_dense_span,
    `Publication9.Revision20261222.rf0InvLR_prod_of_projections,
    `Publication9.Revision20261222.exampleSum,
    `Publication9.Revision20261222.exampleSumMax,
    `Publication9.Revision20261222.zero_mem_exampleSum,
    `Publication9.Revision20261222.zero_mem_exampleSumMax,
    `Publication9.Revision20261222.convex_exampleSum,
    `Publication9.Revision20261222.convex_exampleSumMax,
    `Publication9.Revision20261222.weakTendsto_of_tendsto,
    `Publication9.Revision20261222.not_hasNormalStructure_exampleSum,
    `Publication9.Revision20261222.differenceSpan_exampleSum,
    `Publication9.Revision20261222.not_hasStar_cZero_pair,
    `Publication9.Revision20261222.not_hasStar_differenceSpan_exampleSum,
    `Publication9.Revision20261222.exampleSumMax_dist_le,
    `Publication9.Revision20261222.isLUB_dist_exampleSumMax,
    `Publication9.Revision20261222.diam_exampleSumMax,
    `Publication9.Revision20261222.isDiametral_exampleSumMax,
    `Publication9.Revision20261222.weaklyCompact_exampleSum,
    `Publication9.Revision20261222.weaklyCompact_exampleSumMax,
    `Publication9.Revision20261222.hasNormalStructureStar_exampleSum,
    `Publication9.Revision20261222.not_hasNormalStructureStar_exampleSumMax,
    `Publication9.Revision20261222.rf0InvLR_exampleSumMax,
    `Publication9.Revision20261222.example_sum_of_fixedPointFree,
    `Publication9.Revision20261222.UnitSet,
    `Publication9.Revision20261222.ParamCover.Space,
    `Publication9.Revision20261222.ParamCover.box,
    `Publication9.Revision20261222.ParamCover.carrier,
    `Publication9.Revision20261222.ParamCover.norm_le_of_mem_factor,
    `Publication9.Revision20261222.ParamCover.weaklyCompact_box,
    `Publication9.Revision20261222.ParamCover.convex_carrier,
    `Publication9.Revision20261222.ParamCover.weaklyCompact_carrier,
    `Publication9.Revision20261222.ParamCover.zero_mem_factor,
    `Publication9.Revision20261222.ParamCover.zero_mem_carrier,
    `Publication9.Revision20261222.ParamCover.damp,
    `Publication9.Revision20261222.ParamCover.damp_apply,
    `Publication9.Revision20261222.ParamCover.damp_zero_left,
    `Publication9.Revision20261222.ParamCover.damp_mem,
    `Publication9.Revision20261222.ParamCover.norm_damp_sub_le,
    `Publication9.Revision20261222.ParamCover.map,
    `Publication9.Revision20261222.ParamCover.map_mapsTo,
    `Publication9.Revision20261222.ParamCover.map_nonexpansive,
    `Publication9.Revision20261222.ParamCover.map_iterate_fst,
    `Publication9.Revision20261222.ParamCover.exists_map_iterate_eq_zero,
    `Publication9.Revision20261222.ParamCover.action,
    `Publication9.Revision20261222.ParamCover.part,
    `Publication9.Revision20261222.ParamCover.carrier_eq_iUnion,
    `Publication9.Revision20261222.ParamCover.part_factorsThroughProduct,
    `Publication9.Revision20261222.ParamCover.map_iterate_snd,
    `Publication9.Revision20261222.ParamCover.fibre,
    `Publication9.Revision20261222.ParamCover.fibre_mem,
    `Publication9.Revision20261222.ParamCover.dist_fibre,
    `Publication9.Revision20261222.ParamCover.continuous_fibre,
    `Publication9.Revision20261222.ParamCover.coord,
    `Publication9.Revision20261222.ParamCover.dist_coord_le,
    `Publication9.Revision20261222.ParamCover.not_mapsTo_fibre,
    `Publication9.Revision20261222.ParamCover.not_exists_finite_cover,
    `Publication9.Revision20261222.example_cover_of_fixedPointFree,
    `Publication9.Revision20261222.AbsNorm,
    `Publication9.Revision20261222.AbsNorm.nonneg,
    `Publication9.Revision20261222.AbsNorm.add_le,
    `Publication9.Revision20261222.AbsNorm.smul,
    `Publication9.Revision20261222.AbsNorm.congr_abs,
    `Publication9.Revision20261222.AbsNorm.update_le,
    `Publication9.Revision20261222.AbsNorm.mono,
    `Publication9.Revision20261222.AbsNorm.axis,
    `Publication9.Revision20261222.AbsNorm.single,
    `Publication9.Revision20261222.AbsNorm.axis_pos,
    `Publication9.Revision20261222.AbsNorm.abs_mul_axis_le,
    `Publication9.Revision20261222.AbsNorm.le_sum,
    `Publication9.Revision20261222.NormSum,
    `Publication9.Revision20261222.NormSum.norm_def,
    `Publication9.Revision20261222.NormSum.core,
    `Publication9.Revision20261222.NormSum.norm_coord_mul_le,
    `Publication9.Revision20261222.NormSum.equivPi,
    `Publication9.Revision20261222.NormSum.equivPi_apply,
    `Publication9.Revision20261222.NormSum.equivPi_symm_apply,
    `Publication9.Revision20261222.NormSum.coordinates,
    `Publication9.Revision20261222.NormSum.coordinates_apply,
    `Publication9.Revision20261222.NormSum.Plane,
    `Publication9.Revision20261222.NormSum.norm_plane,
    `Publication9.Revision20261222.NormSum.absoluteSum,
    `Publication9.Revision20261222.uniformConvexSpace_of_strictConvexSpace,
    `Publication9.Revision20261222.normalStructureStar_normSum,
    `Publication9.Revision20261222.AbsNorm.exists_flat_pair,
    `Publication9.Revision20261222.AbsNorm.exists_flat_segment,
    `Publication9.Revision20261222.ConeBase,
    `Publication9.Revision20261222.AbsoluteConverse.Factor,
    `Publication9.Revision20261222.AbsoluteConverse.cZeroIncl,
    `Publication9.Revision20261222.AbsoluteConverse.cZeroIncl_apply,
    `Publication9.Revision20261222.AbsoluteConverse.pair,
    `Publication9.Revision20261222.AbsoluteConverse.norm_pair,
    `Publication9.Revision20261222.AbsoluteConverse.pair_add,
    `Publication9.Revision20261222.AbsoluteConverse.pair_sub,
    `Publication9.Revision20261222.AbsoluteConverse.smul_pair,
    `Publication9.Revision20261222.AbsoluteConverse.norm_pair_sub,
    `Publication9.Revision20261222.AbsoluteConverse.fst,
    `Publication9.Revision20261222.AbsoluteConverse.snd,
    `Publication9.Revision20261222.AbsoluteConverse.pair_fst_snd,
    `Publication9.Revision20261222.AbsoluteConverse.norm_eq,
    `Publication9.Revision20261222.AbsoluteConverse.inl,
    `Publication9.Revision20261222.AbsoluteConverse.inr,
    `Publication9.Revision20261222.AbsoluteConverse.fstL,
    `Publication9.Revision20261222.AbsoluteConverse.sndL,
    `Publication9.Revision20261222.AbsoluteConverse.inl_apply,
    `Publication9.Revision20261222.AbsoluteConverse.inr_apply,
    `Publication9.Revision20261222.AbsoluteConverse.norm_inl,
    `Publication9.Revision20261222.AbsoluteConverse.pair_eq,
    `Publication9.Revision20261222.AbsoluteConverse.level,
    `Publication9.Revision20261222.AbsoluteConverse.level_apply,
    `Publication9.Revision20261222.AbsoluteConverse.point,
    `Publication9.Revision20261222.AbsoluteConverse.negPart_le,
    `Publication9.Revision20261222.AbsoluteConverse.coeff_nonneg,
    `Publication9.Revision20261222.AbsoluteConverse.norm_point_sub_le,
    `Publication9.Revision20261222.AbsoluteConverse.le_norm_point_sub,
    `Publication9.Revision20261222.AbsoluteConverse.exists_point_combo,
    `Publication9.Revision20261222.isDiametral_of_isLUB,
    `Publication9.Revision20261222.AbsoluteConverse.carrier,
    `Publication9.Revision20261222.AbsoluteConverse.convex_carrier,
    `Publication9.Revision20261222.AbsoluteConverse.place,
    `Publication9.Revision20261222.AbsoluteConverse.sum_place,
    `Publication9.Revision20261222.AbsoluteConverse.point_eq,
    `Publication9.Revision20261222.AbsoluteConverse.weaklyCompact_carrier,
    `Publication9.Revision20261222.AbsoluteConverse.dist_carrier_le,
    `Publication9.Revision20261222.AbsoluteConverse.isDiametral_carrier,
    `Publication9.Revision20261222.AbsoluteConverse.zero_mem_carrier,
    `Publication9.Revision20261222.AbsoluteConverse.lift,
    `Publication9.Revision20261222.AbsoluteConverse.lift_apply,
    `Publication9.Revision20261222.AbsoluteConverse.not_hasStar_differenceSpan_carrier,
    `Publication9.Revision20261222.hasNormalStructureStar_of_subset,
    `Publication9.Revision20261222.AbsoluteConverse.cZeroPart,
    `Publication9.Revision20261222.AbsoluteConverse.convergentPart,
    `Publication9.Revision20261222.AbsoluteConverse.isClosed_range_cZeroPart,
    `Publication9.Revision20261222.AbsoluteConverse.isClosed_convergentPart,
    `Publication9.Revision20261222.AbsoluteConverse.hasStar_convergentPart,
    `Publication9.Revision20261222.AbsoluteConverse.eventually_norm_sub_le,
    `Publication9.Revision20261222.AbsoluteConverse.snd_eq_of_flat,
    `Publication9.Revision20261222.AbsoluteConverse.slice,
    `Publication9.Revision20261222.AbsoluteConverse.slice_subset_convergentPart,
    `Publication9.Revision20261222.AbsoluteConverse.slice_of_pos,
    `Publication9.Revision20261222.AbsoluteConverse.hasNormalStructureStar_slice,
    `Publication9.Revision20261222.AbsoluteConverse.conePoint,
    `Publication9.Revision20261222.AbsoluteConverse.norm_conePoint_le,
    `Publication9.Revision20261222.AbsoluteConverse.coneSeq,
    `Publication9.Revision20261222.AbsoluteConverse.coneSeq_tendsto,
    `Publication9.Revision20261222.AbsoluteConverse.nullSimplex_coneSeq_subset,
    `Publication9.Revision20261222.AbsoluteConverse.dense_coneSeq,
    `Publication9.Revision20261222.AbsoluteConverse.coneBase_coneSeq,
    `Publication9.Revision20261222.AbsoluteConverse.not_hasStar_coneSpace,
    `Publication9.Revision20261222.exists_not_normalStructureStar_normSum,
    `Publication9.Revision20261222.strictConvexSpace_iff_normalStructureStar_normSum,
    `Publication9.Revision20261222.chain_finset,
    `Publication9.Revision20261222.chain_small,
    `Publication9.Revision20261222.AffinePieces,
    `Publication9.Revision20261222.AffinePieces.mono,
    `Publication9.Revision20261222.AffinePieces.congr,
    `Publication9.Revision20261222.AffinePieces.append,
    `Publication9.Revision20261222.affinePieces_line,
    `Publication9.Revision20261222.exists_glue,
    `Publication9.Revision20261222.exists_affinePieces_of_mem_convexHull,
    `Publication9.Revision20261222.AffinePieces.norm_sub_le,
    `Publication9.Revision20261222.AffinePieces.lipschitzOnWith,
    `Publication9.Revision20261222.le_eVariationOn_of_pieces,
    `Publication9.Revision20261222.eVariationOn_le_of_control,
    `Publication9.Revision20261222.curveVariation,
    `Publication9.Revision20261222.StableInVariation,
    `Publication9.Revision20261222.Dentable,
    `Publication9.Revision20261222.slopeFamily,
    `Publication9.Revision20261222.extendUnitCurve_apply,
    `Publication9.Revision20261222.curveVariation_eq,
    `Publication9.Revision20261222.unitCurve,
    `Publication9.Revision20261222.extendUnitCurve_unitCurve,
    `Publication9.Revision20261222.curveVariation_unitCurve_sub,
    `Publication9.Revision20261222.exists_nondentable,
    `Publication9.Revision20261222.exists_oscillating_refinement,
    `Publication9.Revision20261222.not_stable_slopeFamily,
    `Publication9.Revision20261222.stable_slopeFamily,
    `Publication9.Revision20261222.dentable_iff_stable_slopeFamily,
    `Publication9.Revision20261222.rnp_iff_stable_slopeFamily,
    `Publication9.Revision20261222.movableCore,
    `Publication9.Revision20261222.movableCore_subset,
    `Publication9.Revision20261222.convex_movableCore,
    `Publication9.Revision20261222.exists_move_mem,
    `Publication9.Revision20261222.mem_of_hasSum_weights,
    `Publication9.Revision20261222.movableCore_nonempty,
    `Publication9.Revision20261222.SlopeData,
    `Publication9.Revision20261222.exists_normalized_nondentable,
    `Publication9.Revision20261222.mem_convexHull_thickening,
    `Publication9.Revision20261222.exists_slopeData,
    `Publication9.Revision20261222.AffinePieces.scale,
    `Publication9.Revision20261222.AffinePieces.exists_nodes,
    `Publication9.Revision20261222.SlopeData.exists_uniform_move,
    `Publication9.Revision20261222.Refines,
    `Publication9.Revision20261222.slope_congr_ends,
    `Publication9.Revision20261222.Refines.trans,
    `Publication9.Revision20261222.SlopeData.exists_refines_piece,
    `Publication9.Revision20261222.SlopeData.exists_refinement,
    `Publication9.Revision20261222.not_differentiableWithinAt_of_secants,
    `Publication9.Revision20261222.SlopeData.exists_nowhere_differentiable,
    `Publication9.Revision20261222.eVariationOn_sub_le,
    `Publication9.Revision20261222.lipschitzWith_extendUnitCurve,
    `Publication9.Revision20261222.shiftedCurve,
    `Publication9.Revision20261222.lipschitzWith_shiftedCurve,
    `Publication9.Revision20261222.ae_differentiable_of_rnp,
    `Publication9.Revision20261222.stable_of_rnp,
    `Publication9.Revision20261222.oscFactor,
    `Publication9.Revision20261222.oscFactor_nonneg,
    `Publication9.Revision20261222.oscFactor_pos,
    `Publication9.Revision20261222.oscFactor_le,
    `Publication9.Revision20261222.hasDerivAt_oscFactor,
    `Publication9.Revision20261222.abs_oscFactor_sub_le,
    `Publication9.Revision20261222.exists_sequence_sin_log,
    `Publication9.Revision20261222.dampedLoop,
    `Publication9.Revision20261222.not_differentiable_dampedLoop_zero,
    `Publication9.Revision20261222.not_differentiable_dampedLoop,
    `Publication9.Revision20261222.lipschitzOnWith_dampedLoop,
    `Publication9.Revision20261222.UnitLoop,
    `Publication9.Revision20261222.NowhereDifferentiable,
    `Publication9.Revision20261222.PiecewiseAffine,
    `Publication9.Revision20261222.lipschitzWith_unitCurve,
    `Publication9.Revision20261222.SlopeData.exists_ne,
    `Publication9.Revision20261222.SlopeData.exists_nowhere_differentiable_loop,
    `Publication9.Revision20261222.loopFamily,
    `Publication9.Revision20261222.SlopeData.const_mem_loopFamily,
    `Publication9.Revision20261222.SlopeData.exists_oscillating_loop,
    `Publication9.Revision20261222.eVariationOn_const_smul,
    `Publication9.Revision20261222.continuous_extendUnitCurve,
    `Publication9.Revision20261222.basedLoop,
    `Publication9.Revision20261222.extendUnitCurve_of_le,
    `Publication9.Revision20261222.extendUnitCurve_of_ge,
    `Publication9.Revision20261222.basedLoop_first,
    `Publication9.Revision20261222.basedLoop_middle,
    `Publication9.Revision20261222.basedLoop_last,
    `Publication9.Revision20261222.AffinePieces.smul_add,
    `Publication9.Revision20261222.unitLoop_basedLoop,
    `Publication9.Revision20261222.piecewiseAffine_basedLoop,
    `Publication9.Revision20261222.basedLoop_sub,
    `Publication9.Revision20261222.curveVariation_basedLoop_sub,
    `Publication9.Revision20261222.SlopeData.exists_unstable_loops,
    `Publication9.Revision20261222.exists_loops_of_not_rnp,
    `Publication9.Revision20261222.curves_in_convex_set_tfae,
    `Publication9.Revision20261222.HasImageProfile.not_normalStructureStar,
    `Publication9.Revision20261222.minimal_loops_of_one,
    `Publication9.Revision20261222.minimal_loops,
    `Publication9.Revision20261222.minimal_loops_self,
    `Publication9.Revision20261222.HasVariationDensity,
    `Publication9.Revision20261222.HasDominatedDensity,
    `Publication9.Revision20261222.eq_zero_of_variation_eq_zero,
    `Publication9.Revision20261222.rnp_definitions_tfae,
    `Publication9.Revision20261222.exists_norming_sequence,
    `Publication9.Revision20261222.measurable_of_measurable_dist,
    `Publication9.Revision20261222.ae_hasDerivAt_of_reflexive,
    `Publication9.Revision20261222.differenceSpan_univ,
    `Publication9.Revision20261222.hasRNP_of_reflexive,
    `Publication9.Revision20261222.closedRealSpan,
    `Publication9.Revision20261222.lipschitzCurveCondition_of_ae,
    `Publication9.Revision20261222.goel_conditions_tfae,
    `Publication9.Revision20261222.hasRNP_closedRealSpan_of_reflexive,
    `Publication9.Revision20261222.GoelCondition,
    `Publication9.Revision20261222.goelCondition_iff,
    `Publication9.Revision20261222.GoelCondition.normalStructureStar,
    `Publication9.Revision20261222.goel_proposition_B1,
    `Publication9.Revision20261222.goel_theorem_1_1,
    `Publication9.Revision20261222.goel_theorem_1_4,
    `Publication9.Revision20261222.goel_question_10_2,
    `Publication9.Revision20261222.goel_conditions_fail_exampleHZero,
    `Publication9.Revision20261222.weakSpaceRealification,
    `Publication9.Revision20261222.weaklyCompact_iff_complex,
    `Publication9.Revision20261222.goel_theorem_1_1_complex,
    `Publication9.Revision20261222.LOne,
    `Publication9.Revision20261222.intervalIndicator,
    `Publication9.Revision20261222.intervalIndicator_add,
    `Publication9.Revision20261222.norm_intervalIndicator,
    `Publication9.Revision20261222.norm_add_le_norm_sub_intervalIndicator,
    `Publication9.Revision20261222.indicatorCurve,
    `Publication9.Revision20261222.indicatorCurve_sub,
    `Publication9.Revision20261222.lipschitzOnWith_indicatorCurve,
    `Publication9.Revision20261222.not_differentiableWithinAt_indicatorCurve,
    `Publication9.Revision20261222.not_hasRNP_lOne,
    `Publication9.Revision20261222.hasRNP_of_eq_top,
    `Publication9.Revision20261222.exists_isCompact_not_rnp_differenceSpan,
    `Publication9.Revision20261222.isLeast_chebyshevRadius,
    `Publication9.Revision20261222.exists_chebyshev_center,
    `Publication9.Revision20261222.variationDensity_iff_dentable,
    `Publication9.Revision20261222.single_map_of_rnp,
    `Publication9.Revision20261222.exists_hasStar_not_hasStar_cZeroSum]
  let env ← getEnv
  for n in roots do
    unless env.contains n do throwError "Brak deklaracji {n}"
  let names ← env.constants.foldM (init := (#[] : Array Name)) fun ns n _ => do
    return if (`Publication9).isPrefixOf n || n.toString.startsWith "_private.Publication9."
      then ns.push n else ns
  for n in names do
    for ax in ← Lean.collectAxioms n do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "Niedozwolony aksjomat {ax} w {n}"
  logInfo m!"Sprawdzono {roots.size} wskazanych deklaracji i {names.size} wczytanych deklaracji Publication9. Tylko standardowe aksjomaty."
