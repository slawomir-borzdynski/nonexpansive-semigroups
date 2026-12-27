module

public import Publication9.Revision20261222.ExampleNoFiniteCover
public import Publication9.Revision20261222.ProductFactors
public import Publication9.Revision20261222.LpSums

/-! Brak skończonego pokrycia w przykładzie 4.11 dla iloczynów różnych zbiorów B₁, …, Bₘ,
czyli dla twierdzenia 4.3 w redakcji Main.tex z 25 XII 2026.
Iloczyn zastępujemy potęgą zbioru w sumie ℓ₂ czynników. -/

@[expose] public section
noncomputable section
open Set
open scoped Classical ENNReal
namespace Publication9.Revision20261222

variable {κ : Type} [Fintype κ] {Y : κ → Type} [∀ j, NormedAddCommGroup (Y j)]
    [∀ j, NormedSpace ℝ (Y j)] {B : ∀ j, Set (Y j)}

/-- Iloczyn zbiorów B_j jako podzbiór sumy ℓ₂. -/
def ltwoBox (B : ∀ j, Set (Y j)) : Set (lp Y 2) := {x | ∀ j, x j ∈ B j}

omit [Fintype κ] in
theorem convex_ltwoBox (h : ∀ j, Convex ℝ (B j)) : Convex ℝ (ltwoBox B) :=
  fun _ hx _ hy _ _ hs ht hst j => h j (hx j) (hy j) hs ht hst

theorem weaklyCompact_ltwoBox (h : ∀ j, WeaklyCompact (B j)) : WeaklyCompact (ltwoBox B) := by
  let p := lpCoordinates 2 Y (by simp)
  let F : (κ → lp Y 2) →L[ℝ] lp Y 2 := ∑ j, ContinuousLinearMap.proj j
  have hF (z : κ → lp Y 2) : F z = ∑ j, z j := by simp [F]
  have him : ltwoBox B = F '' univ.pi fun j => p.put j '' B j := by
    ext x
    constructor
    · intro hx
      refine ⟨fun j => p.put j (p.coord j x), fun j _ => mem_image_of_mem _ (hx j), ?_⟩
      rw [hF]
      exact (hasSum_fintype _).unique (p.expansion x)
    · rintro ⟨z, hz, rfl⟩ j
      change p.coord j (F z) ∈ B j
      rw [hF, map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · obtain ⟨y, hy, he⟩ := hz j (mem_univ j)
        rw [← he, p.same]
        exact hy
      · intro i _ hi
        obtain ⟨y, _, he⟩ := hz i (mem_univ i)
        rw [← he]
        exact p.other j i hi.symm y
  rw [him]
  exact weaklyCompact_linear_image
    (weaklyCompact_pi fun j => weaklyCompact_linear_image (h j) _) F

theorem hasNormalStructureStar_ltwoBox [∀ j, CompleteSpace (Y j)]
    (hw : ∀ j, WeaklyCompact (B j)) (hc : ∀ j, Convex ℝ (B j))
    (hs : ∀ j, HasNormalStructureStar (B j)) : HasNormalStructureStar (ltwoBox B) := by
  refine normalStructureStar_ltwo (weaklyCompact_ltwoBox hw) (convex_ltwoBox hc) fun j K hK => ?_
  exact hs j K (hK.trans (by rintro _ ⟨x, hx, rfl⟩; exact hx j))

/-- Rozkład przez iloczyn różnych zbiorów daje rozkład przez potęgę jednego zbioru. -/
theorem FactorsThroughProduct.power {S X : Type} [Semigroup S] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nonempty κ] {C A : Set X} {T : NonexpansiveAction S C}
    (h : FactorsThroughProduct T A B) : FactorsThroughPower T A (ltwoBox B) := by
  obtain ⟨d, W, L, hW, hmap, hL, haf, he⟩ := h
  let p := lpCoordinates 2 Y (by simp)
  let e := Fintype.equivFin κ
  let b : ∀ j, Y j := if h : A.Nonempty then W h.some else 0
  have hb {x : X} (hx : x ∈ A) (j : κ) : b j ∈ B j := by
    have h : A.Nonempty := ⟨x, hx⟩
    simp only [b, dite_eq_left h]
    exact hmap h.some_mem j (mem_univ j)
  let b' : lp Y 2 := ∑ j, p.put j (b j)
  have hb' (j : κ) : p.coord j b' = b j := by
    change p.coord j (∑ i, p.put i (b i)) = b j
    rw [map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j), p.same]
    exact fun i _ hi => p.other j i hi.symm _
  let P (x : X) (j : κ) : lp Y 2 := b' + p.put j (W x j - b j)
  have hP (x : X) (j : κ) : p.coord j (P x j) = W x j := by
    change p.coord j (b' + _) = _
    rw [map_add, hb', p.same, add_sub_cancel]
  let G (z : Fin (Fintype.card κ) → lp Y 2) (j : κ) : Y j := p.coord j (z (e j))
  have hG : MapsTo G (univ.pi fun _ => ltwoBox B) (univ.pi B) :=
    fun z hz j _ => hz (e j) (mem_univ _) j
  refine ⟨d, _, Fintype.card_pos, fun x k => P x (e.symm k), L ∘ G, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lipschitzOnWith_iff_dist_le_mul] at hW ⊢
    intro x hx y hy
    refine le_trans ((dist_pi_le_iff dist_nonneg).mpr fun k => ?_) (hW x hx y hy)
    change dist (b' + _) (b' + _) ≤ _
    rw [dist_add_left, dist_eq_norm, ← map_sub, p.norm_put, sub_sub_sub_cancel_right,
      ← dist_eq_norm]
    exact dist_le_pi_dist (W x) (W y) _
  · intro x hx k _ j
    change p.coord j (b' + _) ∈ B j
    rw [map_add, hb']
    by_cases hj : j = e.symm k
    · subst hj
      rw [p.same, add_sub_cancel]
      exact hmap hx _ (mem_univ _)
    · rw [p.other _ _ hj, add_zero]
      exact hb hx j
  · rw [lipschitzOnWith_iff_dist_le_mul] at hL ⊢
    intro x hx y hy
    refine (hL _ (hG hx) _ (hG hy)).trans (mul_le_mul_of_nonneg_left ?_ (by simp))
    refine (dist_pi_le_iff dist_nonneg).mpr fun j => ?_
    refine le_trans ?_ (dist_le_pi_dist x y (e j))
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact lp.norm_apply_le_norm (by simp) (x (e j) - y (e j)) j
  · intro x hx y hy a c ha hc hac
    have h : G (a • x + c • y) = a • G x + c • G y := by
      funext j
      change p.coord j (a • x (e j) + c • y (e j)) = a • p.coord j _ + c • p.coord j _
      rw [map_add, map_smul, map_smul]
    change L (G _) = _
    rw [h]
    exact haf _ (hG hx) _ (hG hy) a c ha hc hac
  · intro x hx
    have h : G (fun k => P x (e.symm k)) = W x := by
      funext j
      change p.coord j (P x (e.symm (e j))) = _
      rw [e.symm_apply_apply, hP]
    rw [he hx]
    change L (W x) = L (G fun k => P x (e.symm k))
    rw [h]

/-- Zbiór C z przykładu 4.11 nie ma skończonego pokrycia jak w twierdzeniu 4.3,
także gdy każda część ma własne czynniki B₁, …, Bₘ. -/
theorem not_exists_finite_product_cover {ι : Type} [Finite ι] {κ : ι → Type}
    [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)] {Y : ∀ i, κ i → Type}
    [∀ i j, NormedAddCommGroup (Y i j)] [∀ i j, NormedSpace ℝ (Y i j)]
    [∀ i j, CompleteSpace (Y i j)] {B : ∀ i j, Set (Y i j)}
    (hw : ∀ i j, WeaklyCompact (B i j)) (hc : ∀ i j, Convex ℝ (B i j))
    (hs : ∀ i j, HasNormalStructureStar (B i j)) :
    ¬ ∃ A : ι → Set CoverSpace, coverSet = ⋃ i, A i ∧
      ∀ i, FactorsThroughProduct coverAction (A i) (B i) := by
  rintro ⟨A, hA, hf⟩
  exact not_exists_finite_cover (fun i => weaklyCompact_ltwoBox (hw i))
    (fun i => convex_ltwoBox (hc i))
    (fun i => hasNormalStructureStar_ltwoBox (hw i) (hc i) (hs i))
    ⟨A, hA, fun i => (hf i).power⟩

end Publication9.Revision20261222
