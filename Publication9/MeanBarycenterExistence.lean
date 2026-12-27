module

public import Publication9.MinimalActionMean

/-! Weak compactness realizes a positive normalized mean as a barycenter.
Only bounded scalar evaluations are used; invariance of the mean is unnecessary.
-/
@[expose] public section
noncomputable section
open Set
open scoped BigOperators
namespace Publication9
variable {S : Type} [Semigroup S]

theorem LeftInvariantMean.eval_finite_linear (m : LeftInvariantMean S)
    {ι : Type} [Fintype ι] (f : S → ι → ℝ)
    (hb : ∀ i, BoundedFunction (fun s => f s i)) (l : (ι → ℝ) →ₗ[ℝ] ℝ) :
    m.eval (fun s => l (f s)) = l (fun i => m.eval (fun s => f s i)) := by
  classical
  have hl (v : ι → ℝ) : l v = ∑ i, l (Pi.single i 1) * v i := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  calc
    m.eval (fun s => l (f s)) = m.eval (fun s => ∑ i, l (Pi.single i 1) * f s i) :=
      congrArg m.eval (funext fun s => hl (f s))
    _ = ∑ i, m.eval (fun s => l (Pi.single i 1) * f s i) :=
      m.eval_sum Finset.univ _ (fun i _ => (hb i).smul _)
    _ = ∑ i, l (Pi.single i 1) * m.eval (fun s => f s i) :=
      Finset.sum_congr rfl fun i _ => m.smul _ _ (hb i)
    _ = l (fun i => m.eval (fun s => f s i)) := (hl _).symm

theorem LeftInvariantMean.finite_barycenter_mem (m : LeftInvariantMean S)
    {ι : Type} [Fintype ι] {D : Set (ι → ℝ)} (hk : IsCompact D) (hc : Convex ℝ D)
    (f : S → ι → ℝ) (hf : ∀ s, f s ∈ D)
    (hb : ∀ i, BoundedFunction (fun s => f s i)) :
    (fun i => m.eval (fun s => f s i)) ∈ D := by
  by_contra hn
  obtain ⟨l, u, hu, hl⟩ := geometric_hahn_banach_closed_point hc hk.isClosed hn
  obtain ⟨B, hB⟩ := hk.bddAbove_image l.continuous.norm.continuousOn
  have hbounded : BoundedFunction (fun s => l (f s)) :=
    ⟨B, fun s => hB ⟨f s, hf s, rfl⟩⟩
  have hm := m.eval_mono hbounded (BoundedFunction.const u) (fun s => (hu _ (hf s)).le)
  rw [m.eval_const] at hm
  change m.eval (fun s => l.toLinearMap (f s)) ≤ u at hm
  rw [m.eval_finite_linear f hb l.toLinearMap] at hm
  exact (not_le_of_gt hl) hm

theorem exists_mean_barycenter {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : LeftInvariantMean S) {C : Set X} (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (f : S → X) (hf : ∀ s, f s ∈ C)
    (hb : ∀ φ : StrongDual ℝ X, BoundedFunction (fun s => φ (f s))) :
    ∃ z ∈ C, ∀ φ : StrongDual ℝ X, φ z = m.eval (fun s => φ (f s)) := by
  classical
  let E (φ : StrongDual ℝ X) : Set (WeakSpace ℝ X) :=
    {w | φ ((toWeakSpace ℝ X).symm w) = m.eval (fun s => φ (f s))}
  have hclosed (φ : StrongDual ℝ X) : IsClosed (E φ) :=
    isClosed_eq (WeakBilin.eval_continuous (topDualPairing ℝ X).flip φ) continuous_const
  have hfinite (F : Finset (StrongDual ℝ X)) :
      (toWeakSpace ℝ X '' C ∩ ⋂ φ ∈ F, E φ).Nonempty := by
    let L : X →L[ℝ] (F → ℝ) := ContinuousLinearMap.pi fun φ => φ.val
    have hcont : Continuous (fun w : WeakSpace ℝ X =>
        fun φ : F => φ.val ((toWeakSpace ℝ X).symm w)) :=
      continuous_pi fun φ => WeakBilin.eval_continuous (topDualPairing ℝ X).flip φ.val
    have hk : IsCompact (L '' C) := by
      change IsCompact ((fun x : X => fun φ : F => φ.val x) '' C)
      simpa only [Set.image_image, LinearEquiv.symm_apply_apply] using hw.image hcont
    have hcL : Convex ℝ (L '' C) := hc.linear_image L.toLinearMap
    obtain ⟨z, hz, heq⟩ := m.finite_barycenter_mem hk hcL (fun s => L (f s))
      (fun s => ⟨f s, hf s, rfl⟩) (fun φ => hb φ.val)
    refine ⟨toWeakSpace ℝ X z, ⟨z, hz, rfl⟩, ?_⟩
    simp only [mem_iInter]
    intro φ hφ
    exact congrFun heq ⟨φ, hφ⟩
  obtain ⟨w, ⟨z, hz, rfl⟩, heq⟩ := hw.inter_iInter_nonempty E hclosed hfinite
  refine ⟨z, hz, ?_⟩
  intro φ
  exact Set.mem_iInter.mp heq φ

end Publication9
