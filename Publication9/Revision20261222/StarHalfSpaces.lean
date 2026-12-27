module

public import Publication9.Revision20261222.StarRoots

/-! Dwie otwarte półprzestrzenie w lemacie 2.3 z Main-2026-12-22.tex, wiersze 136–138. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D S : Set X} {ε δ : ℝ} {n : ℕ} {x : X}

/-- W kombinacji wypukłej co najwyżej trzech punktów jedna waga wynosi co najmniej 1/3. -/
theorem exists_weight_ge_third {ι : Type} [Fintype ι] {w : ι → ℝ}
    (hc : Fintype.card ι ≤ 3) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) :
    ∃ i, 1 / 3 ≤ w i ∧ w i ≤ 1 := by
  have hne : (Finset.univ : Finset ι).Nonempty :=
    Finset.nonempty_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ w hne
  refine ⟨i, ?_, (Finset.single_le_sum (fun j _ => (hw j).le) hi).trans_eq hs⟩
  have h : (1 : ℝ) ≤ 3 * w i := calc
    1 = ∑ j, w j := hs.symm
    _ ≤ ∑ _j : ι, w i := Finset.sum_le_sum hmax
    _ = (Fintype.card ι : ℝ) * w i := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 3 * w i := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hw i).le
  linarith only [h]

/-- Po zastosowaniu twierdzenia Carathéodory’ego w płaszczyźnie wyróżniamy
jeden składnik. Wstawienie w jego miejsce dowolnego punktu D daje punkt D. -/
theorem exists_affine_of_plane_convexHull (hc : Convex ℝ D) (hS : S ⊆ D)
    (p : X →ₗ[ℝ] ℝ × ℝ) {y : ℝ × ℝ} (hy : y ∈ convexHull ℝ (p '' S)) :
    ∃ r ∈ S, ∃ t : ℝ, 1 / 3 ≤ t ∧ t ≤ 1 ∧ ∃ c : X,
      MapsTo (fun u => t • u + c) D D ∧ p (t • r + c) = y := by
  classical
  obtain ⟨ι, _, z, w, hz, ha, hw, hs, hmean⟩ := eq_pos_convex_span_of_mem_convexHull hy
  have hcard : Fintype.card ι ≤ 3 := calc
    _ ≤ Module.finrank ℝ (vectorSpan ℝ (range z)) + 1 := ha.card_le_finrank_succ
    _ ≤ Module.finrank ℝ (ℝ × ℝ) + 1 := Nat.add_le_add_right (Submodule.finrank_le _) _
    _ = 3 := by rw [Module.finrank_prod, Module.finrank_self]
  obtain ⟨i, hi, hi'⟩ := exists_weight_ge_third hcard hw hs
  choose r hr hp using fun j => hz (mem_range_self j)
  let c := ∑ j ∈ Finset.univ.erase i, w j • r j
  refine ⟨r i, hr i, w i, hi, hi', c, ?_, ?_⟩
  · intro u hu
    let v : ι → X := fun j => if j = i then u else r j
    have hv (j : ι) (_ : j ∈ Finset.univ) : v j ∈ D := by
      unfold v
      split
      · exact hu
      · exact hS (hr j)
    have hsum := hc.sum_mem (fun j _ => (hw j).le) hs hv
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
    have he : ∑ j ∈ Finset.univ.erase i, w j • v j = c := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [show v j = r j from ite_eq_right (Finset.ne_of_mem_erase hj)]
    rw [he, show v i = u from ite_eq_left rfl] at hsum
    exact hsum
  · have he : w i • r i + c = ∑ j, w j • r j :=
      Finset.add_sum_erase Finset.univ (fun j => w j • r j) (Finset.mem_univ i)
    rw [he, map_sum]
    simp only [map_smul, hp, hmean]

/-- Przekształcenie afiniczne mnoży przez t zarówno ograniczenie kroku,
jak i dolne oszacowanie odległości liści od korzenia. -/
theorem HasTree.affine_far (ht : HasTree D {y | ε ≤ ‖y - x‖} δ n x)
    {t : ℝ} (ht₀ : 0 ≤ t) {c : X} (hm : MapsTo (fun u => t • u + c) D D) :
    HasTree D {y | t * ε ≤ ‖y - (t • x + c)‖} (t * δ) n (t • x + c) := by
  obtain ⟨v, rfl, hv, hl⟩ := hasTree_iff.mp ht
  have dist (u z : X) : ‖(t • u + c) - (t • z + c)‖ = t * ‖u - z‖ := by
    rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg ht₀]
  refine hasTree_iff.mpr ⟨fun τ => t • v τ + c, rfl,
    ⟨fun τ hτ => hm (hv.mem τ hτ), ?_, ?_⟩, ?_⟩
  · intro τ hτ
    unfold WeakTendsto
    simp only [map_add, map_smul]
    exact ((hv.weak τ hτ).const_smul t).add_const (toWeakSpace ℝ X c)
  · intro τ hτ k
    rw [dist]
    exact mul_le_mul_of_nonneg_left (hv.step τ hτ k) ht₀
  · intro τ hτ
    change t * ε ≤ ‖(t • v τ + c) - (t • v [] + c)‖
    rw [dist]
    exact mul_le_mul_of_nonneg_left (hl τ hτ) ht₀

/-- Druga teza lematu 2.3. Próg N wybieramy przed wyborem wysokości drzewa. -/
theorem exists_farTree_two_halfSpaces (hd : IsClosed D) (hc : Convex ℝ D)
    (hε : 0 < ε) (hf : ¬ HasStarOn D ε) (f g : StrongDual ℝ X) (a b : ℝ)
    (hne : (D ∩ {y | a < f y ∧ b < g y}).Nonempty) {N : ℕ} (hN : 1 ≤ N) :
    ∃ n : ℕ, N ≤ n ∧ ∃ x : X,
      HasTree (D ∩ {y | a < f y ∧ b < g y}) {y | ε / 3 ≤ ‖y - x‖} (1 / (n : ℝ)) n x := by
  let V := {y | a < f y ∧ b < g y}
  have ho : IsOpen V :=
    (isOpen_lt continuous_const f.continuous).inter (isOpen_lt continuous_const g.continuous)
  obtain ⟨z, hz, hzV⟩ := hne
  rw [← closure_convexHull_farRoots hd hc hf hN] at hz
  obtain ⟨u, huV, hu⟩ := mem_closure_iff.mp hz V ho hzV
  let p := f.toLinearMap.prod g.toLinearMap
  have hp : p u ∈ convexHull ℝ (p '' farRoots D ε N) := by
    rw [← p.image_convexHull]
    exact mem_image_of_mem p hu
  obtain ⟨r, ⟨m, hm, ht⟩, t, ht₁, ht₂, c, hmap, he⟩ :=
    exists_affine_of_plane_convexHull hc farRoots_subset p hp
  have hroot : t • r + c ∈ V := by
    change a < (p (t • r + c)).1 ∧ b < (p (t • r + c)).2
    rw [he]
    exact huV
  have hw : IsOpen (toWeakSpace ℝ X '' V) := by
    let U := {w : WeakSpace ℝ X |
      a < f ((toWeakSpace ℝ X).symm w) ∧ b < g ((toWeakSpace ℝ X).symm w)}
    change IsOpen (toWeakSpace ℝ X '' ((toWeakSpace ℝ X) ⁻¹' U))
    rw [image_preimage_eq _ (toWeakSpace ℝ X).surjective]
    exact (isOpen_lt continuous_const
      (WeakBilin.eval_continuous (topDualPairing ℝ X).flip f)).inter
        (isOpen_lt continuous_const (WeakBilin.eval_continuous (topDualPairing ℝ X).flip g))
  have ht₀ : 0 ≤ t := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 3) ht₁
  have tree := (ht.affine_far ht₀ hmap).prune hw hroot
  refine ⟨m, hm, t • r + c, tree.mono Subset.rfl ?_ ?_⟩
  · intro y hy
    have hle : ε / 3 ≤ t * ε := by
      linarith only [mul_le_mul_of_nonneg_right ht₁ hε.le]
    exact hle.trans hy
  · exact mul_le_of_le_one_left (by positivity) ht₂

end Publication9.Revision20261222
