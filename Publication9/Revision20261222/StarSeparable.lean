module

public import Publication9.Revision20261222.StarRoots
public import Publication9.Revision20261222.StarEmbeddings

/-! Redukcja (*) do domkniętych podprzestrzeni ośrodkowych w lemacie 2.3. -/

@[expose] public section
noncomputable section
open Set Filter Topology TopologicalSpace
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Submodule ℝ X} {D L : Set X} {ε δ : ℝ} {n : ℕ} {x : X}

/-- Przejście do podprzestrzeni zawierającej drzewo zachowuje jego krok
i warunek na liście. Słabą zbieżność sprawdzamy przez przedłużanie funkcjonałów. -/
theorem HasTree.toSubmodule (ht : HasTree D L δ n x) (hD : D ⊆ (E : Set X)) (hx : x ∈ E) :
    HasTree (E.subtype ⁻¹' D) (E.subtype ⁻¹' L) δ n (⟨x, hx⟩ : E) := by
  induction ht with
  | leaf hd hl => exact .leaf hd hl
  | @node m z hd u hw hs child ih =>
    let v : ℕ → E := fun k => ⟨u k, hD (child k).root_mem⟩
    refine .node hd v ?_ hs (fun k => ih k (v k).property)
    have hi : Function.Injective (topDualPairing ℝ E).flip := by
      intro a b hab
      apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
      exact fun f => DFunLike.congr_fun hab f
    apply (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ E).flip hi).mpr
    intro f
    obtain ⟨g, hext, _⟩ := exists_extension_norm_eq E f
    change Tendsto (fun k => f (v k)) atTop (𝓝 (f ⟨z, hx⟩))
    simp only [← hext]
    exact (WeakBilin.eval_continuous (topDualPairing ℝ X).flip g).continuousAt.tendsto.comp hw

theorem hasStarOn_of_submodule (hD : D ⊆ (E : Set X))
    (h : HasStarOn (E.subtype ⁻¹' D) ε) : HasStarOn D ε := by
  obtain ⟨_, ⟨hne, f, a, rfl⟩, N, hN, havoid⟩ := hasStarOn_iff_no_far_tree.mp h
  obtain ⟨g, hext, _⟩ := exists_extension_norm_eq E f
  obtain ⟨z, hz, hfz⟩ := hne
  have hgz : a < g z := (hext z).symm ▸ hfz
  refine hasStarOn_iff_no_far_tree.mpr
    ⟨{y ∈ D | a < g y}, ⟨⟨z, hz, hgz⟩, g, a, rfl⟩, N, hN, ?_⟩
  intro m hm y ht
  have hy := hD ht.root_mem.1
  have ht' := ht.toSubmodule (E := E) (fun _ hu => hD hu.1) hy
  refine havoid m hm ⟨y, hy⟩ (ht'.mono ?_ (fun _ hu => hu) le_rfl)
  intro w hw
  refine ⟨hw.1, ?_⟩
  rw [← hext w]
  exact hw.2

/-- Świadectwo w domkniętej podprzestrzeni ośrodkowej z tą samą tolerancją. -/
theorem exists_separable_not_hasStarOn (hne : D.Nonempty) (hb : Bornology.IsBounded D)
    (hd : IsClosed D) (hc : Convex ℝ D) (h : ¬ HasStarOn D ε) :
    ∃ E : Submodule ℝ X, IsClosed (E : Set X) ∧ SeparableSpace E ∧
      ∃ B : Set E, B.Nonempty ∧ Bornology.IsBounded B ∧ E.subtype '' B ⊆ D ∧
        ¬ HasStarOn B ε := by
  obtain ⟨S, hSD, ⟨z, hz⟩, hs, hf, _⟩ := exists_countable_not_hasStarOn hne hd hc h
  let F := (Submodule.span ℝ S).topologicalClosure
  have hsep : IsSeparable (F : Set X) := hs.isSeparable.span.closure
  have hSF : S ⊆ (F : Set X) := fun _ hy => subset_closure (Submodule.subset_span hy)
  refine ⟨F, Submodule.isClosed_topologicalClosure _, hsep.separableSpace, F.subtype ⁻¹' S,
    ⟨⟨z, hSF hz⟩, hz⟩, ?_, (image_preimage_subset _ _).trans hSD,
    fun hstar => hf (hasStarOn_of_submodule hSF hstar)⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
  exact isBounded_iff_forall_norm_le.mpr ⟨R, fun y hy => hR y (hSD hy)⟩

theorem hasStar_iff_separable :
    HasStar X ↔ ∀ E : Submodule ℝ X, IsClosed (E : Set X) → SeparableSpace E → HasStar E := by
  refine ⟨fun h F _ _ => h.submodule F, fun test => hasStar_of_closed_convex_test ?_⟩
  intro C hne hb hd hc η hη
  by_contra hf
  obtain ⟨F, hF, hs, B, hn, hb', _, hfail⟩ := exists_separable_not_hasStarOn hne hb hd hc hf
  exact hfail (test F hF hs B hn hb' η hη)

end Publication9.Revision20261222
