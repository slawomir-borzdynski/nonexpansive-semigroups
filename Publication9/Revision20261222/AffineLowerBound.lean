module

public import Publication9.Basic

/-! Dolne oszacowanie z lematu 2.1(b) w Main-2026-12-22.tex. -/

@[expose] public section
noncomputable section
open Set
namespace Publication9.Revision20261222

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {K : Set V}

/-- Każdy punkt otoczki afinicznej zbioru wypukłego leży na przedłużeniu
odcinka o końcach w tym zbiorze. -/
theorem exists_affine_extrapolation (hK : Convex ℝ K) {y : V} (hy : y ∈ affineSpan ℝ K) :
    ∃ y₁ ∈ K, ∃ y₂ ∈ K, ∃ t : ℝ, 0 ≤ t ∧ y = (1 + t) • y₁ - t • y₂ := by
  have hy' : y ∈ affineSpan ℝ (range (Subtype.val : K → V)) := by
    rwa [Subtype.range_coe]
  obtain ⟨s, w, hw, he⟩ := (mem_affineSpan_iff_eq_affineCombination ℝ V).mp hy'
  have hs : s.Nonempty := by
    by_contra! h
    simp [h] at hw
  -- Zapis w = p - n z obiema sumami dodatnimi, także dla w ≥ 0.
  let n (i : K) := |w i| + 1
  let p (i : K) := w i + n i
  have hn (i : K) : 0 < n i := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  have hp (i : K) : 0 ≤ p i := by
    dsimp [p, n]
    linarith [neg_le_abs (w i)]
  have ht := Finset.sum_pos (fun i (_ : i ∈ s) => hn i) hs
  have hsum : ∑ i ∈ s, p i = 1 + ∑ i ∈ s, n i := by
    simp only [p, Finset.sum_add_distrib, hw]
  have hu : 0 < ∑ i ∈ s, p i := hsum.symm ▸ add_pos one_pos ht
  refine ⟨s.centerMass p Subtype.val, hK.centerMass_mem (fun i _ => hp i) hu (fun i _ => i.2),
    s.centerMass n Subtype.val, hK.centerMass_mem (fun i _ => (hn i).le) ht (fun i _ => i.2),
    _, ht.le, ?_⟩
  rw [he, s.affineCombination_eq_linear_combination _ _ hw, ← hsum,
    Finset.centerMass, Finset.centerMass, smul_inv_smul₀ hu.ne', smul_inv_smul₀ ht.ne',
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← sub_smul, show p i - n i = w i from add_sub_cancel_right ..]

/-- Lemat 2.1(b). Do oszacowania na otoczce afinicznej wystarcza wypukłość. -/
theorem le_on_affineSpan_of_constant (hK : Convex ℝ K) {φ : V → ℝ} {c : ℝ}
    (hφ : ConvexOn ℝ (affineSpan ℝ K : Set V) φ) (hc : ∀ x ∈ K, φ x = c)
    {y : V} (hy : y ∈ affineSpan ℝ K) : c ≤ φ y := by
  obtain ⟨x, hx, z, hz, t, ht, he⟩ := exists_affine_extrapolation hK hy
  have hd : 0 < 1 + t := add_pos_of_pos_of_nonneg one_pos ht
  have hw : 1 / (1 + t) + t / (1 + t) = 1 := by rw [← add_div, div_self hd.ne']
  have hx' : (1 / (1 + t)) • y + (t / (1 + t)) • z = x := by
    rw [one_div, div_eq_inv_mul, ← smul_smul, ← smul_add, he, sub_add_cancel,
      inv_smul_smul₀ hd.ne']
  have h := hφ.2 hy (subset_affineSpan ℝ K hz) (div_nonneg zero_le_one hd.le)
    (div_nonneg ht hd.le) hw
  rw [hx', hc x hx, hc z hz, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div,
    div_mul_eq_mul_div, one_mul, ← add_div, le_div_iff₀ hd] at h
  linarith

/-- Przejście do domknięcia w zastosowaniu do profilu odległości w §3. -/
theorem le_on_closure_affineSpan_of_constant [TopologicalSpace V] (hK : Convex ℝ K)
    {φ : V → ℝ} {c : ℝ} (hφ : ConvexOn ℝ (affineSpan ℝ K : Set V) φ)
    (hc : ∀ x ∈ K, φ x = c) (hcont : ContinuousOn φ (closure (affineSpan ℝ K : Set V)))
    {y : V} (hy : y ∈ closure (affineSpan ℝ K : Set V)) : c ≤ φ y := by
  exact ContinuousWithinAt.closure_le (f := fun _ => c) hy continuousWithinAt_const
    ((hcont y hy).mono subset_closure) (fun _ hx => le_on_affineSpan_of_constant hK hφ hc hx)

end Publication9.Revision20261222
