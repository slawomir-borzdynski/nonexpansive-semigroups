module

public import Publication9.Revision20261222.SumNormalStructure

/-! Propozycja 4.9, ostatnie zdanie, oraz wiersze 530–534 w Main-2026-12-22.tex.
Faktoryzacja przez skończony iloczyn różnych zbiorów. Czynniki mogą zależeć
od części pokrycia. -/

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace Publication9.Revision20261222

section Isometry
variable {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {B : Set Y}

/-- NS_* przechodzi na obraz przez izometryczne włożenie liniowe
z ciągłą lewą odwrotnością. -/
theorem HasNormalStructureStar.image (h : HasNormalStructureStar B) (J : Y →L[ℝ] Z)
    (P : Z →L[ℝ] Y) (hJ : ∀ y, ‖J y‖ = ‖y‖) (hP : ∀ y, P (J y) = y) :
    HasNormalStructureStar (J '' B) := by
  intro K hK hn hcl hc hd
  let K' : Set Y := J ⁻¹' K
  have hdist (x y : Y) : dist (J x) (J y) = dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hJ]
  have him : J '' K' = K := by
    refine image_preimage_eq_of_subset (hK.trans (image_subset_range J B))
  have hsub : K' ⊆ B := by
    intro x hx
    obtain ⟨y, hy, he⟩ := hK hx
    have hxy : y = x := by rw [← hP y, he, hP]
    exact hxy ▸ hy
  have hn' : K'.Nonempty := by
    obtain ⟨_, hz⟩ := hn
    obtain ⟨y, _, rfl⟩ := hK hz
    exact ⟨y, hz⟩
  have hdiam : Metric.diam K = Metric.diam K' := by
    rw [← him]
    exact (Isometry.of_dist_eq hdist).diam_image K'
  have hstar : HasStar (differenceSpan K') := by
    refine h K' hsub hn' (hcl.preimage J.continuous) (hc.linear_preimage J.toLinearMap) ?_
    intro x hx
    refine ⟨hx, ?_⟩
    have hl := (hd (J x) hx).2
    rw [hdiam, ← him, image_image] at hl
    simpa only [hdist] using hl
  have hfix : ∀ z ∈ differenceSpan K, J (P z) = z := by
    have hle : differenceSpan K ≤ (J.comp P - ContinuousLinearMap.id ℝ Z).ker := by
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        rintro _ ⟨x, hx, y, hy, rfl⟩
        rw [← him] at hx hy
        obtain ⟨x, _, rfl⟩ := hx
        obtain ⟨y, _, rfl⟩ := hy
        simp [hP]
      · exact ContinuousLinearMap.isClosed_ker _
    intro z hz
    exact sub_eq_zero.mp (hle hz)
  have hm : MapsTo P K K' := by
    intro z hz
    rw [← him] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [hP]
    exact hy
  let F : differenceSpan K →L[ℝ] differenceSpan K' :=
    (P.domRestrict (differenceSpan K)).codRestrict (differenceSpan K')
      fun z => maps_differenceSpan P hm z.property
  apply hasStar_of_bounded_below hstar F (c := 1) zero_lt_one
  intro z
  rw [one_mul]
  change ‖(z : Z)‖ ≤ ‖P (z : Z)‖
  rw [← hJ, hfix z z.property]

end Isometry

variable {S X κ : Type} [Semigroup S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype κ] {Y : κ → Type} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
    {C E A : Set X} {T : NonexpansiveAction S C} {B : ∀ j, Set (Y j)}

/-- Dane faktoryzacji jednej części pokrycia przez iloczyn z normą maksimum.
Czynniki mogą leżeć w różnych przestrzeniach. -/
def FactorsThroughProduct (T : NonexpansiveAction S C) (A : Set X) (B : ∀ j, Set (Y j)) : Prop :=
  ∃ (d : S) (W : X → ∀ j, Y j) (L : (∀ j, Y j) → X),
    LipschitzOnWith 1 W A ∧ MapsTo W A (univ.pi B) ∧
    LipschitzOnWith 1 L (univ.pi B) ∧ IsAffineOn (univ.pi B) L ∧
    EqOn (T.map d) (L ∘ W) A

/-- Dawna faktoryzacja przez potęgę jest przypadkiem szczególnym. -/
theorem FactorsThroughPower.product {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {D : Set Z} (h : FactorsThroughPower T A D) :
    ∃ m : ℕ, 0 < m ∧ FactorsThroughProduct T A (fun _ : Fin m => D) := by
  obtain ⟨d, m, hm, h⟩ := h
  exact ⟨m, hm, d, h⟩

/-- Wkładamy wszystkie czynniki izometrycznie w jedną przestrzeń, czyli ich iloczyn. -/
theorem FactorsThroughProduct.common (h : FactorsThroughProduct T A B) :
    FactorsThroughProduct T A
      (fun j => ContinuousLinearMap.single ℝ Y j '' B j : κ → Set (∀ j, Y j)) := by
  obtain ⟨d, W, L, hW, hmap, hL, haf, he⟩ := h
  let G (z : κ → ∀ j, Y j) : ∀ j, Y j := fun j => z j j
  have hG : MapsTo G (univ.pi fun j => ContinuousLinearMap.single ℝ Y j '' B j) (univ.pi B) := by
    intro z hz j _
    obtain ⟨b, hb, hbz⟩ := hz j (mem_univ j)
    change z j j ∈ B j
    rw [← hbz]
    simpa using hb
  refine ⟨d, fun x j => ContinuousLinearMap.single ℝ Y j (W x j), L ∘ G, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lipschitzOnWith_iff_dist_le_mul] at hW ⊢
    intro x hx y hy
    refine le_trans ?_ (hW x hx y hy)
    refine (dist_pi_le_iff dist_nonneg).mpr fun j => ?_
    rw [dist_eq_norm, ← map_sub]
    change ‖Pi.single j (W x j - W y j)‖ ≤ _
    rw [Pi.norm_single, ← dist_eq_norm]
    exact dist_le_pi_dist (W x) (W y) j
  · exact fun x hx j _ => mem_image_of_mem _ (hmap hx j (mem_univ j))
  · rw [lipschitzOnWith_iff_dist_le_mul] at hL ⊢
    intro x hx y hy
    refine (hL _ (hG hx) _ (hG hy)).trans (mul_le_mul_of_nonneg_left ?_ (by simp))
    exact (dist_pi_le_iff dist_nonneg).mpr fun j =>
      (dist_le_pi_dist (x j) (y j) j).trans (dist_le_pi_dist x y j)
  · exact fun x hx y hy a b ha hb hab => haf _ (hG hx) _ (hG hy) a b ha hb hab
  · intro x hx
    rw [he hx]
    change L (W x) = L (G _)
    congr 1
    funext j
    simp [G]

/-- Wersja twierdzenia 4.3 dla jednej części, przy wspólnej przestrzeni czynników. -/
theorem subsingleton_of_common_factor [Nonempty κ] {Z : Type} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] {D : κ → Set Z}
    (h : FactorsThroughProduct T A D) (hC : IsClosed C) (ha : A ⊆ C)
    (hLR : LeftReversible S) (hb : ∀ j, WeaklyCompact (D j)) (hcv : ∀ j, Convex ℝ (D j))
    (hs : ∀ j, HasNormalStructureStar (D j))
    (he : E ⊆ C) (hn : E.Nonempty) (hw : WeaklyCompact E) (hc : Convex ℝ E)
    (hi : Invariant T E) (hmin : MinimalInvariant (T.restrict E he hi))
    (c : E) {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1)
    (hh : MapsTo (AffineMap.homothety (c : X) k) E (closure A)) : E.Subsingleton := by
  obtain ⟨d, W, L, hW, hmap, hL, haf, heq⟩ := h
  obtain ⟨hd, hd'⟩ := weaklyCompact_convex_pi hb hcv
  obtain ⟨F, _, hf, hfD, hEq⟩ := action_factor_closure T d hC ha hW hmap hd.isClosed hL heq
  let T₀ := adjoinIdentity (T.restrict E he hi)
  have h₀ : MinimalInvariant T₀ := minimal_adjoinIdentity hmin
  have h₁ : ∀ x ∈ E, T₀.map 1 x = x := fun _ _ => rfl
  have hr := withOne_leftReversible hLR
  obtain ⟨M, hM⟩ := exists_minimal_convex_family T₀ hn hw hc
  have hp := minimalProfileUnion_profiles hr hn hw hc h₀ h₁ hM.1
  have heq' : EqOn (T₀.map (d : WithOne S)) (L ∘ F) (closure A) := hEq
  obtain ⟨U, _, hu, hU⟩ := factor_homothety_profile hp hw hc hd hd' hf hfD haf hL heq'
    c hk hk1 hh
  exact subsingleton_of_product_profile hr hn hw hc h₀ h₁ hM hU hb hs hu

variable [∀ j, CompleteSpace (Y j)]

theorem FactorsThroughProduct.subsingleton [Nonempty κ]
    (h : FactorsThroughProduct T A B) (hC : IsClosed C) (ha : A ⊆ C)
    (hLR : LeftReversible S) (hb : ∀ j, WeaklyCompact (B j)) (hcv : ∀ j, Convex ℝ (B j))
    (hs : ∀ j, HasNormalStructureStar (B j))
    (he : E ⊆ C) (hn : E.Nonempty) (hw : WeaklyCompact E) (hc : Convex ℝ E)
    (hi : Invariant T E) (hmin : MinimalInvariant (T.restrict E he hi))
    (c : E) {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1)
    (hh : MapsTo (AffineMap.homothety (c : X) k) E (closure A)) : E.Subsingleton := by
  refine subsingleton_of_common_factor h.common hC ha hLR
    (fun j => weaklyCompact_linear_image (hb j) _)
    (fun j => (hcv j).linear_image (ContinuousLinearMap.single ℝ Y j).toLinearMap)
    (fun j => (hs j).image _ (ContinuousLinearMap.proj j) (fun y => ?_) (fun y => ?_))
    he hn hw hc hi hmin c hk hk1 hh
  · exact Pi.norm_single y
  · simp

/-- Wiersze 530–534: w twierdzeniu 4.3 każda część pokrycia może mieć własny
skończony iloczyn słabo zwartych zbiorów wypukłych z NS_*. -/
theorem product_factor_retraction [CompleteSpace X] {ι : Type} [Countable ι]
    {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    {Y : ∀ i, κ i → Type} [∀ i j, NormedAddCommGroup (Y i j)] [∀ i j, NormedSpace ℝ (Y i j)]
    [∀ i j, CompleteSpace (Y i j)] {B : ∀ i j, Set (Y i j)}
    (T : NonexpansiveAction S C) (hLR : LeftReversible S)
    (hn : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hb : ∀ i j, WeaklyCompact (B i j)) (hcv : ∀ i j, Convex ℝ (B i j))
    (hs : ∀ i j, HasNormalStructureStar (B i j))
    (A : ι → Set X) (hcov : C = ⋃ i, A i) (ha : ∀ i, FactorsThroughProduct T (A i) (B i)) :
    (CommonFixed T).Nonempty ∧ ∃ R : X → X, IsRetraction C (CommonFixed T) R ∧
      ∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant T V → MapsTo R V V := by
  apply BruckIdeal.retraction_of_minimal_subsingleton T hn hw hc
  intro E he hnE hwE hcE hi hmin
  obtain ⟨i, c, k, hk, hk1, hh⟩ := baire_homothety hnE hwE hcE A (he.trans hcov.subset)
  exact (ha i).subsingleton hw.isClosed ((subset_iUnion A i).trans hcov.symm.subset) hLR
    (hb i) (hcv i) (hs i) he hnE hwE hcE hi hmin c hk hk1 (fun _ hx => (hh hx).2)

/-- Propozycja 4.9, ostatnie zdanie: skończona suma z normą maksimum. -/
theorem rf0InvLR_pi {K : Set (∀ j, Y j)} (hn : K.Nonempty) (hw : WeaklyCompact K)
    (hc : Convex ℝ K) (hs : ∀ j, HasNormalStructureStar ((fun y : ∀ j, Y j => y j) '' K)) :
    HasRF0InvLR K := by
  rcases isEmpty_or_nonempty κ with _ | _
  · exact rf0InvLR_of_hasStar hn hw hc hasStar_subsingleton
  intro S _ hne hLR T
  obtain ⟨d⟩ := hne
  let P (j : κ) : (∀ j, Y j) →L[ℝ] Y j := ContinuousLinearMap.proj j
  refine (product_factor_retraction (ι := Unit) (κ := fun _ => κ) (Y := fun _ => Y)
    (B := fun _ j => P j '' K) T hLR hn hw hc
    (fun _ j => weaklyCompact_linear_image hw (P j))
    (fun _ j => hc.linear_image (P j).toLinearMap) (fun _ => hs) (fun _ => K)
    (iUnion_const K).symm fun _ => ?_).2
  refine ⟨d, T.map d, id, ?_, ?_, LipschitzWith.id.lipschitzOnWith,
    fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simpa [dist_eq_norm] using T.nonexpansive d _ hx _ hy
  · exact fun x hx j _ => mem_image_of_mem (P j) (T.mapsTo d hx)

/-- Warunki wystarczające dla czynników, oddzielnie dla każdego z nich. -/
theorem rf0InvLR_pi_of_factors {K : Set (∀ j, Y j)} (hn : K.Nonempty) (hw : WeaklyCompact K)
    (hc : Convex ℝ K) (hs : ∀ j, HasStar (Y j) ∨ HasWeakNormalStructure (Y j)) :
    HasRF0InvLR K := by
  refine rf0InvLR_pi hn hw hc fun j => ?_
  let P : (∀ j, Y j) →L[ℝ] Y j := ContinuousLinearMap.proj j
  exact normalStructureStar_of_star_or_weakNormal (weaklyCompact_linear_image hw P)
    (hc.linear_image P.toLinearMap) (hs j)

end Publication9.Revision20261222
