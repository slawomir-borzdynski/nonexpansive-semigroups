module

public import Publication9.Revision20261222.StarHalfSpaces
public import Publication9.Revision20261222.StarEmbeddings

/-! Produkty skończone w lemacie 2.3 z Main-2026-12-22.tex, wiersze 140–144. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Wybór jednego koloru liści zachowuje korzeń, wysokość i ograniczenie kroku.
Zbiory kolorów mogą się przecinać. -/
theorem HasTree.leaf_dichotomy {D A B : Set X} {δ : ℝ} {n : ℕ} {x : X}
    (ht : HasTree D (A ∪ B) δ n x) : HasTree D A δ n x ∨ HasTree D B δ n x := by
  induction ht with
  | leaf hd hl =>
    exact hl.elim (fun ha => Or.inl (.leaf hd ha)) (fun hb => Or.inr (.leaf hd hb))
  | @node m z hd u hw hs _ ih =>
    have select (L : Set X) (h : ∃ᶠ k in atTop, HasTree D L δ m (u k)) :
        HasTree D L δ (m + 1) z := by
      obtain ⟨φ, hφ, hsub⟩ := extraction_of_frequently_atTop h
      exact .node hd (u ∘ φ) (hw.comp hφ.tendsto_atTop) (fun k => hs (φ k)) hsub
    have h : ∃ᶠ k in atTop, HasTree D A δ m (u k) ∨ HasTree D B δ m (u k) :=
      (Eventually.of_forall ih).frequently
    exact (frequently_or_distrib.mp h).imp (select A) (select B)

/-- Dla operatora liniowego J o normie ≤ 1 przekrój wybrany w obrazie wyklucza
wysokie drzewa, w których obrazy wszystkich liści są odległe od obrazu korzenia. -/
theorem HasStar.exists_slice_on_image (hY : HasStar Y) (J : X →L[ℝ] Y) (hJ : ‖J‖ ≤ 1)
    {D : Set X} (hn : D.Nonempty) (hb : Bornology.IsBounded D) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : StrongDual ℝ X) (a : ℝ), (D ∩ {y | a < f y}).Nonempty ∧
      ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ x : X,
        ¬ HasTree (D ∩ {y | a < f y}) {y | ε ≤ ‖J y - J x‖} (1 / (n : ℝ)) n x := by
  obtain ⟨A, hs, N, hN, havoid⟩ := hasStarOn_iff_no_far_tree.mp
    (hY (J '' D) (hn.image J) (J.lipschitzWith.isBounded_image hb) ε hε)
  obtain ⟨hne, f, a, he⟩ := hs.pullback
  rw [he] at hne
  refine ⟨f, a, hne, N, hN, ?_⟩
  intro n hn' x ht
  have ht' : HasTree (D ∩ J ⁻¹' A) {y | ε ≤ ‖J y - J x‖} (1 / (n : ℝ)) n x := by
    rw [he]
    exact ht
  apply havoid n hn' (J x)
  refine (ht'.map J).mono ?_ ?_ (mul_le_of_le_one_left (by positivity) hJ)
  · rintro _ ⟨y, hy, rfl⟩
    exact hy.2
  · rintro _ ⟨y, hy, rfl⟩
    exact hy

/-- W normie maksimum każdy daleki liść ma co najmniej jedną daleką współrzędną. -/
theorem HasStar.prod (hX : HasStar X) (hY : HasStar Y) : HasStar (X × Y) := by
  apply hasStar_of_closed_convex_test
  intro D hn hb hd hc ε hε
  by_contra hf
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨f, a, hn₁, N, hN, avoid₁⟩ := hX.exists_slice_on_image
    (ContinuousLinearMap.fst ℝ X Y) (ContinuousLinearMap.norm_fst_le ..) hn hb hε'
  obtain ⟨g, b, hn₂, M, _, avoid₂⟩ := hY.exists_slice_on_image
    (ContinuousLinearMap.snd ℝ X Y) (ContinuousLinearMap.norm_snd_le ..)
    hn₁ (hb.subset inter_subset_left) hε'
  obtain ⟨z, ⟨hz, hfz⟩, hgz⟩ := hn₂
  obtain ⟨n, hn', x, ht⟩ := exists_farTree_two_halfSpaces hd hc hε hf f g a b
    ⟨z, hz, hfz, hgz⟩ (N := max N M) (le_max_of_le_left hN)
  let A := {y : X × Y | ε / 3 ≤ ‖y.1 - x.1‖}
  let B := {y : X × Y | ε / 3 ≤ ‖y.2 - x.2‖}
  have colors : {y | ε / 3 ≤ ‖y - x‖} ⊆ A ∪ B := by
    intro y hy
    exact le_max_iff.mp (show ε / 3 ≤ max ‖y.1 - x.1‖ ‖y.2 - x.2‖ from hy)
  rcases (ht.mono Subset.rfl colors le_rfl).leaf_dichotomy with h₁ | h₂
  · exact avoid₁ n ((le_max_left N M).trans hn') x
      (h₁.mono (fun _ hy => ⟨hy.1, hy.2.1⟩) Subset.rfl le_rfl)
  · exact avoid₂ n ((le_max_right N M).trans hn') x
      (h₂.mono (fun _ hy => ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩) Subset.rfl le_rfl)

/-- W szczególności obejmuje produkt pusty. -/
theorem hasStar_subsingleton [Subsingleton X] : HasStar X := by
  intro D hn _ ε hε
  refine ⟨D, ⟨hn, 0, -1, ?_⟩, 1, le_rfl, ?_⟩
  · ext x
    simp
  · intro n _ v _
    refine ⟨List.replicate n 0, List.length_replicate, ?_⟩
    rw [Subsingleton.elim (v (List.replicate n 0)) (v []), sub_self, norm_zero]
    exact hε

/-- Wyodrębnienie jednej współrzędnej w produkcie zależnym. -/
theorem hasStar_pi_option {ι : Type} [Fintype ι] (E : Option ι → Type)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (h₀ : HasStar (E none)) (hs : HasStar (∀ i : ι, E (some i))) :
    HasStar (∀ i, E i) := by
  let head : (∀ i, E i) →L[ℝ] E none := ContinuousLinearMap.proj none
  let tail : (∀ i, E i) →L[ℝ] (∀ j : ι, E (some j)) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (some j)
  apply hasStar_of_bounded_below (h₀.prod hs) (head.prod tail) (c := 1) zero_lt_one
  intro u
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  rintro (_ | j)
  · exact norm_fst_le (head u, tail u)
  · exact (norm_le_pi_norm (tail u) j).trans (norm_snd_le (head u, tail u))

/-- Stabilność względem dowolnej skończonej rodziny przestrzeni. -/
theorem hasStar_pi {ι : Type} [Fintype ι] (E : ι → Type)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (h : ∀ i, HasStar (E i)) : HasStar (∀ i, E i) := by
  revert E
  refine Fintype.induction_empty_option (P := fun α =>
    ∀ (F : α → Type) [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)],
      (∀ i, HasStar (F i)) → HasStar (∀ i, F i)) ?_ ?_ ?_ ι
  · intro α β hβ e ih F _ _ hf
    let _ := Fintype.ofEquiv β e.symm
    have hp := ih (fun i => F (e i)) (fun i => hf (e i))
    exact hp.of_equiv (ContinuousLinearEquiv.piCongrLeft ℝ F e).symm
  · intro F _ _ _
    exact hasStar_subsingleton
  · intro α _ ih F _ _ hf
    exact hasStar_pi_option F (hf none) (ih (fun i => F (some i)) (fun i => hf (some i)))

end Publication9.Revision20261222
