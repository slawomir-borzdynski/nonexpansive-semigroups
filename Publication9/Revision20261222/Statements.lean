module

public import Publication9.Revision20261222.FactorRetraction
public import Publication9.Revision20261222.CZeroStar
public import Publication9.Revision20261222.RNPStar
public import Publication9.RNPFromDentability
public import Publication9.Revision20261222.SzlenkTrees
public import Publication9.Revision20261222.NormalStructureEquivalences

/-! Consequences for the abstract and other unnumbered statements in the paper,
including the fixed point results and the slice criterion for the RNP. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped NNReal ZeroAtInfty
namespace Publication9.Revision20261222

variable {X Y S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The closed span of each weakly convergent diametral sequence has the RNP
or Szlenk index at most ω. The alternative may depend on the sequence. -/
theorem normalStructureStar_of_rnp_or_szlenk [CompleteSpace Y] {B : Set Y} (hw : WeaklyCompact B)
    (hc : Convex ℝ B)
    (h : ∀ x : ℕ → Y, range x ⊆ B → DiametralSequence x → ∀ u, WeakTendsto x atTop u →
      HasRNP (Submodule.span ℝ (range x)).topologicalClosure ∨
      SzlenkLEOmega (Submodule.span ℝ (range x)).topologicalClosure) :
    HasNormalStructureStar B := by
  refine (normalStructureStar_iff_weakDiametralSequence hw hc).mpr ?_
  intro x hx hd u hu
  have : CompleteSpace (Submodule.span ℝ (range x)).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact (h x hx hd u hu).elim hasStar_of_rnp SzlenkLEOmega.hasStar

/-- The factorization result in the abstract. -/
theorem factor_retraction_of_rnp_or_szlenk [Semigroup S] [CompleteSpace X] [CompleteSpace Y] {ι : Type} [Countable ι]
    {C : Set X} {B : Set Y} (T : NonexpansiveAction S C) (hLR : LeftReversible S)
    (hn : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hb : WeaklyCompact B) (hcv : Convex ℝ B)
    (h : ∀ x : ℕ → Y, range x ⊆ B → DiametralSequence x → ∀ u, WeakTendsto x atTop u →
      HasRNP (Submodule.span ℝ (range x)).topologicalClosure ∨
      SzlenkLEOmega (Submodule.span ℝ (range x)).topologicalClosure)
    (A : ι → Set X) (hcov : C = ⋃ i, A i) (ha : ∀ i, FactorsThroughPower T (A i) B) :
    (CommonFixed T).Nonempty ∧ ∃ R : X → X, IsRetraction C (CommonFixed T) R ∧
      ∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant T V → MapsTo R V V :=
  factor_retraction T hLR hn hw hc hb hcv (normalStructureStar_of_rnp_or_szlenk hb hcv h) A hcov ha

/-- Corollary 4.4 for spaces with the RNP. -/
theorem rf0InvLR_of_rnp [CompleteSpace X] (h : HasRNP X) {C : Set X} (hn : C.Nonempty)
    (hw : WeaklyCompact C) (hc : Convex ℝ C) : HasRF0InvLR C :=
  rf0InvLR_of_hasStar hn hw hc (hasStar_of_rnp h)

/-- Every group is left reversible. -/
theorem group_leftReversible (G : Type) [Group G] : LeftReversible G :=
  fun a b => ⟨a⁻¹, b⁻¹, by simp⟩

/-- Spaces isomorphic to a subspace of c₀. -/
theorem rf0InvLR_of_bounded_below_cZero [CompleteSpace X] (J : X →L[ℝ] C₀(ℕ, ℝ)) {c : ℝ} (hc0 : 0 < c)
    (hJ : ∀ x, ‖x‖ ≤ c * ‖J x‖) {C : Set X} (hn : C.Nonempty)
    (hw : WeaklyCompact C) (hc : Convex ℝ C) : HasRF0InvLR C :=
  rf0InvLR_of_hasStar hn hw hc (hasStar_of_bounded_below hasStar_cZero J hc0 hJ)

/-- Constancy on a minimal set. -/
theorem constant_of_continuous_convex [Semigroup S] {C : Set X} {T : NonexpansiveAction S C}
    (hcl : IsClosed C) (hmin : MinimalInvariant T) {f : X → ℝ}
    (hf : ContinuousOn f C) (hv : ConvexOn ℝ C f)
    (hs : ∀ s, ∀ x ∈ C, f (T.map s x) ≤ f x) : ∀ x ∈ C, ∀ y ∈ C, f x = f y := by
  have key : ∀ x ∈ C, ∀ y ∈ C, f y ≤ f x := by
    intro x hx y hy
    have h := hmin {z ∈ C | f z ≤ f x} (sep_subset _ _) ⟨x, hx, le_rfl⟩
      (hf.preimage_isClosed_of_isClosed hcl isClosed_Iic) (hv.convex_le _)
      (fun s z hz => ⟨T.mapsTo s hz.1, (hs s z hz.1).trans hz.2⟩)
    exact (h.symm ▸ hy : y ∈ {z ∈ C | f z ≤ f x}).2
  exact fun x hx y hy => le_antisymm (key y hy x hx) (key x hx y hy)

/-- The RNP and slices of arbitrarily small diameter. -/
theorem rnp_iff_small_slices [CompleteSpace X] : HasRNP X ↔ ∀ D : Set X, D.Nonempty →
    Bornology.IsBounded D → ∀ ε : ℝ, 0 < ε → ∃ A, IsSlice D A ∧ Metric.diam A < ε := by
  rw [rnp_iff_boundedSetDentability]
  constructor
  · intro h D hD hb ε hε
    obtain ⟨M, hM⟩ := hb.exists_norm_le
    obtain ⟨f, a, x, hx, hfx, hs⟩ := exists_small_slice_of_boundedSetDentability h hD
      M.toNNReal (fun y hy => (hM y hy).trans (Real.le_coe_toNNReal M)) (ε := ε / 3) (by linarith)
    refine ⟨{y ∈ D | a < f y}, ⟨⟨x, hx, hfx⟩, f, a, rfl⟩, ?_⟩
    refine (Metric.diam_le_of_forall_dist_le (C := 2 * (ε / 3)) (by linarith) ?_).trans_lt (by linarith)
    intro y hy z hz
    have h1 := hs y hy.1 hy.2
    have h2 := hs z hz.1 hz.2
    rw [← dist_eq_norm] at h1 h2
    linarith [dist_triangle_right y z x]
  · intro h C hC M hM ε hε
    have hb : Bornology.IsBounded C := isBounded_iff_forall_norm_le.mpr ⟨M, hM⟩
    obtain ⟨A, ⟨⟨x, hx⟩, f, a, rfl⟩, hd⟩ := h C hC hb ε hε
    refine ⟨x, hx.1, fun hmem => ?_⟩
    have hle : closure (convexHull ℝ {y ∈ C | ε ≤ ‖y - x‖}) ⊆ {y | f y ≤ a} := by
      refine closure_minimal (convexHull_min ?_ (convex_halfSpace_le f.isLinear a))
        (isClosed_le f.continuous continuous_const)
      intro y hy
      by_contra hlt
      have hyA : y ∈ {x ∈ C | a < f x} := And.intro hy.1 (not_le.mp hlt)
      have := Metric.dist_le_diam_of_mem (hb.subset (sep_subset _ _)) hyA hx
      rw [dist_eq_norm] at this
      linarith [hy.2]
    exact (hle hmem).not_gt hx.2

end Publication9.Revision20261222
