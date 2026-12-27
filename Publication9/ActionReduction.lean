module

public import Publication9.GoebelKarlovitz

/-! Minimal invariant sets and diameter normalization for the first part of
Main-2026-12-11.tex `thm:main`. These reductions do not use RNP. -/
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Pointwise
namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Restrict an ambient action to an invariant subset. -/
def NonexpansiveAction.restrict [Semigroup S] {C : Set X}
    (T : NonexpansiveAction S C) (V : Set X) (hVC : V ⊆ C) (hi : Invariant T V) :
    NonexpansiveAction S V where
  map := T.map
  mapsTo := hi
  mul_apply := fun s t x hx => T.mul_apply s t x (hVC hx)
  nonexpansive := fun s x hx y hy => T.nonexpansive s x (hVC hx) y (hVC hy)

/-- A norm-closed convex subset of a weakly compact set is weakly compact. -/
theorem WeaklyCompact.of_closed_convex_subset {C V : Set X} (hw : WeaklyCompact C)
    (hv : IsClosed V) (hc : Convex ℝ V) (hVC : V ⊆ C) : WeaklyCompact V := by
  exact hw.of_isClosed_subset
    (OAI.ReflexiveFixedPoints.isClosed_toWeakSpace_image_of_closed_convex hv hc)
    (image_mono hVC)

/-- Zorn reduction on closed convex invariant subsets. -/
theorem exists_minimalInvariant [Semigroup S] {C : Set X}
    (T : NonexpansiveAction S C) (hne : C.Nonempty) (hw : WeaklyCompact C)
    (hc : Convex ℝ C) :
    ∃ (K : Set X) (hKC : K ⊆ C) (hi : Invariant T K),
      K.Nonempty ∧ WeaklyCompact K ∧ Convex ℝ K ∧
        MinimalInvariant (T.restrict K hKC hi) := by
  classical
  let F : Set (Set X) := {K | K ⊆ C ∧ K.Nonempty ∧ IsClosed K ∧
    Convex ℝ K ∧ Invariant T K}
  have hminimal : ∃ K, Minimal (· ∈ F) K := by
    refine zorn_superset F (fun A hAF hchain => ?_)
    obtain rfl | hAn := A.eq_empty_or_nonempty
    · exact ⟨C, ⟨Subset.rfl, hne, hw.isClosed, hc, T.mapsTo⟩, fun _ => False.elim⟩
    have hsub : ⋂₀ A ⊆ C := by
      obtain ⟨K, hKA⟩ := hAn
      exact (sInter_subset_of_mem hKA).trans (hAF hKA).1
    have hn : (⋂₀ A).Nonempty := by
      let : Nonempty A := hAn.to_subtype
      have hwK (K : A) : WeaklyCompact (K : Set X) :=
        hw.of_closed_convex_subset (hAF K.property).2.2.1
          (hAF K.property).2.2.2.1 (hAF K.property).1
      obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (t := fun K : A => toWeakSpace ℝ X '' (K : Set X)) (by
          intro K N
          obtain hKN | hNK := hchain.total K.property N.property
          · exact ⟨K, Subset.rfl, image_mono hKN⟩
          · exact ⟨N, image_mono hNK, Subset.rfl⟩)
        (fun K => ((hAF K.property).2.1).image _)
        (fun K => hwK K)
        (fun K => OAI.ReflexiveFixedPoints.isClosed_toWeakSpace_image_of_closed_convex
          (hAF K.property).2.2.1 (hAF K.property).2.2.2.1)
      refine ⟨(toWeakSpace ℝ X).symm z, mem_sInter.mpr ?_⟩
      intro K hKA
      obtain ⟨x, hx, hxz⟩ := mem_iInter.mp hz ⟨K, hKA⟩
      simpa [← hxz] using hx
    have hclosed : IsClosed (⋂₀ A) := isClosed_sInter (fun K hK => (hAF hK).2.2.1)
    have hconv : Convex ℝ (⋂₀ A) := convex_sInter (fun K hK => (hAF hK).2.2.2.1)
    have hi : Invariant T (⋂₀ A) := by
      intro s x hx
      exact mem_sInter.mpr (fun K hK => (hAF hK).2.2.2.2 s (mem_sInter.mp hx K hK))
    exact ⟨⋂₀ A, ⟨hsub, hn, hclosed, hconv, hi⟩, fun K hK => sInter_subset_of_mem hK⟩
  obtain ⟨K, hK⟩ := hminimal
  refine ⟨K, hK.prop.1, hK.prop.2.2.2.2, hK.prop.2.1,
    hw.of_closed_convex_subset hK.prop.2.2.1 hK.prop.2.2.2.1 hK.prop.1,
    hK.prop.2.2.2.1, ?_⟩
  intro V hVK hVn hVclosed hVc hVi
  exact (hK.eq_of_ge ⟨hVK.trans hK.prop.1, hVn, hVclosed, hVc, hVi⟩ hVK).symm

/-- A nonsingleton minimal action admits a scalar conjugate of diameter one. -/
theorem exists_normalizedMinimalInvariant [Semigroup S] {C : Set X}
    (T : NonexpansiveAction S C) (hne : C.Nonempty) (hw : WeaklyCompact C)
    (hc : Convex ℝ C) (hmin : MinimalInvariant T) (hns : ¬ C.Subsingleton) :
    ∃ K : Set X, K.Nonempty ∧ WeaklyCompact K ∧ Convex ℝ K ∧
      Metric.diam K = 1 ∧ ∃ U : NonexpansiveAction S K, MinimalInvariant U := by
  classical
  let d := Metric.diam C
  have hd : 0 < d := Metric.diam_pos (Set.not_subsingleton_iff.mp hns) hw.isBounded
  have hd0 : d ≠ 0 := ne_of_gt hd
  let K : Set X := d⁻¹ • C
  have hback (x : X) : d • (d⁻¹ • x) = x := by simp [smul_smul, hd0]
  have hforth (x : X) : d⁻¹ • (d • x) = x := by simp [smul_smul, hd0]
  have hKmem (z : X) : z ∈ K ↔ d • z ∈ C := by
    simpa only [K, inv_inv] using
      mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hd0) C z
  have hinto (x : X) (hx : x ∈ C) : d⁻¹ • x ∈ K :=
    (hKmem _).mpr (by simpa only [hback] using hx)
  let U : NonexpansiveAction S K := {
    map := fun s z => d⁻¹ • T.map s (d • z)
    mapsTo := fun s z hz => hinto _ (T.mapsTo s ((hKmem z).mp hz))
    mul_apply := by
      intro s t z hz
      simp only [hback, T.mul_apply s t (d • z) ((hKmem z).mp hz)]
    nonexpansive := by
      intro s x hx y hy
      calc
        _ = ‖d⁻¹‖ * ‖T.map s (d • x) - T.map s (d • y)‖ := by rw [← smul_sub, norm_smul]
        _ ≤ ‖d⁻¹‖ * ‖d • x - d • y‖ :=
          mul_le_mul_of_nonneg_left
            (T.nonexpansive s _ ((hKmem x).mp hx) _ ((hKmem y).mp hy)) (norm_nonneg _)
        _ = ‖x - y‖ := by
          rw [← smul_sub, norm_smul, ← mul_assoc, ← norm_mul, inv_mul_cancel₀ hd0,
            norm_one, one_mul] }
  have hKw : WeaklyCompact K := by
    have heq : toWeakSpace ℝ X '' K =
        (fun z : WeakSpace ℝ X => d⁻¹ • z) '' (toWeakSpace ℝ X '' C) := by
      simp only [K, ← Set.image_smul, image_image]
      congr 1
    rw [WeaklyCompact, heq]
    exact hw.image (continuous_const.smul continuous_id)
  have hKm : MinimalInvariant U := by
    intro V hVK hVn hVclosed hVc hVi
    let W : Set X := (fun x => d⁻¹ • x) ⁻¹' V
    have hWC : W ⊆ C := by
      intro x hx
      have := (hKmem _).mp (hVK hx)
      simpa only [hback] using this
    have hWn : W.Nonempty := by
      obtain ⟨z, hz⟩ := hVn
      exact ⟨d • z, by simpa only [W, mem_preimage, hforth] using hz⟩
    have hWi : Invariant T W := by
      intro s x hx
      have h := hVi s hx
      simpa only [W, mem_preimage, U, hback] using h
    have hW : W = C := hmin W hWC hWn
      (hVclosed.preimage (continuous_const.smul continuous_id)) (hVc.smul_preimage _) hWi
    apply Subset.antisymm hVK
    intro z hz
    have hzW : d • z ∈ W := hW.symm ▸ (hKmem z).mp hz
    simpa only [W, mem_preimage, hforth] using hzW
  refine ⟨K, ?_, hKw, hc.smul _, ?_, U, hKm⟩
  · obtain ⟨x, hx⟩ := hne
    exact ⟨d⁻¹ • x, hinto x hx⟩
  · change Metric.diam (d⁻¹ • C) = 1
    rw [diam_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
    exact inv_mul_cancel₀ hd0

/-- Architecture check with the normalized obstruction supplied as a hypothesis.
It has no dependence on the still open profile and switching lemmas. -/
theorem hereditary_fixed_points_of_normalized_obstruction [Semigroup S]
    {C : Set X} (T : NonexpansiveAction S C) (hw : WeaklyCompact C)
    (hobstruction : ∀ (K : Set X), K.Nonempty → WeaklyCompact K → Convex ℝ K →
      Metric.diam K = 1 → ∀ U : NonexpansiveAction S K, MinimalInvariant U → False) :
    ∀ V ⊆ C, V.Nonempty → IsClosed V → Convex ℝ V → Invariant T V →
      ∃ x ∈ V, ∀ s, T.map s x = x := by
  intro V hVC hVn hVclosed hVconv hVi
  obtain ⟨K, hKV, hKi, hKn, hKw, hKc, hKm⟩ :=
    exists_minimalInvariant (T.restrict V hVC hVi) hVn
      (hw.of_closed_convex_subset hVclosed hVconv hVC) hVconv
  have hsingle : K.Subsingleton := by
    by_contra hns
    obtain ⟨N, hNn, hNw, hNc, hNd, U, hUm⟩ :=
      exists_normalizedMinimalInvariant _ hKn hKw hKc hKm hns
    exact hobstruction N hNn hNw hNc hNd U hUm
  obtain ⟨x, hx⟩ := hKn
  refine ⟨x, hKV hx, fun s => ?_⟩
  exact hsingle (hKi s hx) hx

end Publication9
