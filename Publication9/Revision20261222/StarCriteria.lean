module

public import Publication9.Revision20261222.Trees

/-! Dwa kryteria po definicji 2.2 z Main-2026-12-22.tex.
W części o Slice PCP przesłanką jest dokładnie warunek lokalny użyty w artykule. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {D A : Set X} {ε : ℝ}

/-- Przecięcie z D zachowuje funkcjonał i próg przekroju jego domkniętej otoczki wypukłej. -/
theorem IsSlice.inter_of_closure_convexHull (hs : IsSlice (closure (convexHull ℝ D)) A) :
    IsSlice D (D ∩ A) := by
  obtain ⟨hne, f, a, rfl⟩ := hs
  have hd : D ⊆ closure (convexHull ℝ D) := (subset_convexHull ℝ D).trans subset_closure
  refine ⟨?_, f, a, ?_⟩
  · obtain ⟨z, hz, hgt⟩ := hne
    by_contra hempty
    have hsub : D ⊆ {y | f y ≤ a} := fun y hy =>
      le_of_not_gt fun h => hempty ⟨y, hy, hd hy, h⟩
    have hcv : Convex ℝ {y | f y ≤ a} := convex_halfSpace_le f.toLinearMap.isLinear a
    have hcl : IsClosed {y | f y ≤ a} := isClosed_le f.continuous continuous_const
    exact hgt.not_ge (closure_minimal (convexHull_min hsub hcv) hcl hz)
  · ext y
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hd h.1, h.2⟩⟩

theorem HasStarOn.of_closure_convexHull (h : HasStarOn (closure (convexHull ℝ D)) ε) :
    HasStarOn D ε := by
  obtain ⟨B, hs, N, hN, hfar⟩ := hasStarOn_iff_no_far_tree.mp h
  refine hasStarOn_iff_no_far_tree.mpr
    ⟨D ∩ B, hs.inter_of_closure_convexHull, N, hN, ?_⟩
  intro n hn x ht
  exact hfar n hn x (ht.mono inter_subset_right Subset.rfl le_rfl)

/-- W definicji 2.2 wystarczy testować zbiory domknięte wypukłe. -/
theorem hasStar_of_closed_convex_test
    (test : ∀ D : Set X, D.Nonempty → Bornology.IsBounded D → IsClosed D → Convex ℝ D →
      ∀ ε : ℝ, 0 < ε → HasStarOn D ε) : HasStar X := by
  intro B hn hb η hη
  have hsub : B ⊆ closure (convexHull ℝ B) := (subset_convexHull ℝ B).trans subset_closure
  exact (test _ (hn.mono hsub) (isBounded_convexHull.mpr hb).closure isClosed_closure
    (convex_convexHull ℝ B).closure η hη).of_closure_convexHull

theorem hasStar_iff_closed_convex_test :
    HasStar X ↔ ∀ D : Set X, D.Nonempty → Bornology.IsBounded D → IsClosed D → Convex ℝ D →
      ∀ ε : ℝ, 0 < ε → HasStarOn D ε := by
  exact ⟨fun h B hn hb _ _ => h B hn hb, hasStar_of_closed_convex_test⟩

/-- Otoczenie korzenia może zależeć od drzewa. Przycinanie wskazuje liść
pierwotnego drzewa bez żadnego dodatkowego ograniczenia na wysokość lub krok. -/
theorem IsTree.exists_leaf_of_small_weak_nhd {δ : ℝ} {n : ℕ} {v : List ℕ → X}
    (ht : IsTree A δ n v) (hAD : A ⊆ D)
    {V : Set (WeakSpace ℝ X)} (hV : V ∈ 𝓝 (toWeakSpace ℝ X (v [])))
    (hsmall : Metric.diam (D ∩ (toWeakSpace ℝ X) ⁻¹' V) < ε)
    (hb : Bornology.IsBounded D) :
    ∃ τ : List ℕ, τ.length = n ∧ ‖v τ - v []‖ < ε := by
  obtain ⟨U, hUV, ho, hx⟩ := mem_nhds_iff.mp hV
  have hopen : IsOpen (toWeakSpace ℝ X '' ((toWeakSpace ℝ X) ⁻¹' U)) := by
    rw [image_preimage_eq _ (toWeakSpace ℝ X).surjective]
    exact ho
  obtain ⟨φ, _, hp⟩ := ht.prune hopen hx
  let σ := List.replicate n (0 : ℕ)
  have hσ : σ.length = n := List.length_replicate
  have hleaf := hp.mem σ hσ.le
  let B := D ∩ (toWeakSpace ℝ X) ⁻¹' V
  have h₁ : v (selectPath φ σ) ∈ B := ⟨hAD hleaf.1, hUV hleaf.2⟩
  have h₂ : v [] ∈ B := ⟨hAD (ht.mem [] (Nat.zero_le _)), hUV hx⟩
  refine ⟨selectPath φ σ, (length_selectPath φ σ).trans hσ, ?_⟩
  rw [← dist_eq_norm]
  exact lt_of_le_of_lt (Metric.dist_le_diam_of_mem (hb.subset inter_subset_left) h₁ h₂) hsmall

/-- Warunek małych słabych otoczeń w jednym przekroju dla danej tolerancji. -/
theorem hasStarOn_of_small_weak_neighborhoods (hb : Bornology.IsBounded D)
    (hs : IsSlice D A)
    (hlocal : ∀ x ∈ A, ∃ V ∈ 𝓝 (toWeakSpace ℝ X x),
      Metric.diam (D ∩ (toWeakSpace ℝ X) ⁻¹' V) < ε) : HasStarOn D ε := by
  have hAD : A ⊆ D := by
    obtain ⟨_, f, a, rfl⟩ := hs
    exact fun _ hx => hx.1
  refine ⟨A, hs, 1, le_rfl, ?_⟩
  intro n _ v ht
  obtain ⟨V, hV, hsmall⟩ := hlocal _ (ht.mem [] (Nat.zero_le _))
  exact ht.exists_leaf_of_small_weak_nhd hAD hV hsmall hb

/-- Implikacja z warunku podanego przy Slice PCP.
Wystarczy uzyskać takie przekroje dla zbiorów domkniętych wypukłych. -/
theorem hasStar_of_small_weak_neighborhoods
    (h : ∀ D : Set X, D.Nonempty → Bornology.IsBounded D → IsClosed D → Convex ℝ D →
      ∀ ε : ℝ, 0 < ε → ∃ A, IsSlice D A ∧ ∀ x ∈ A, ∃ V ∈ 𝓝 (toWeakSpace ℝ X x),
        Metric.diam (D ∩ (toWeakSpace ℝ X) ⁻¹' V) < ε) :
    HasStar X := by
  apply hasStar_of_closed_convex_test
  intro B hn hb hcl hcv η hη
  obtain ⟨A, hs, hlocal⟩ := h B hn hb hcl hcv η hη
  exact hasStarOn_of_small_weak_neighborhoods hb hs hlocal

end Publication9.Revision20261222
