module

public import Publication9.Revision20261222.Trees
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Analysis.Normed.Lp.PiLp

/-! A tree of height n built from vectors eₖ/n
in successive copies of c₀ in ℓ₁ⁿ(c₀). -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty
namespace Publication9.Revision20261222

theorem weakTendsto_of_dual {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type}
    {l : Filter ι} {u : ι → X} {x : X}
    (h : ∀ f : StrongDual ℝ X, Tendsto (fun i => f (u i)) l (𝓝 (f x))) : WeakTendsto u l x := by
  have hi : Function.Injective (topDualPairing ℝ X).flip := by
    intro a b hab
    exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun f => DFunLike.congr_fun hab f
  exact (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ X).flip hi).mpr h

/-- The unit vector eₖ in c₀. -/
def cZeroUnit (k : ℕ) : C₀(ℕ, ℝ) where
  toFun := Pi.single k (1 : ℝ)
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite]
    apply tendsto_const_nhds.congr'
    filter_upwards [(finite_singleton k).compl_mem_cofinite] with i hi
    exact (Pi.single_eq_of_ne (M := fun _ : ℕ => ℝ) hi 1).symm

theorem cZeroUnit_apply (k i : ℕ) : cZeroUnit k i = if i = k then 1 else 0 :=
  Pi.single_apply k (1 : ℝ) i

theorem cZero_norm_le {x : C₀(ℕ, ℝ)} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, ‖x i‖ ≤ r) : ‖x‖ ≤ r :=
  (BoundedContinuousFunction.norm_le (f := x.toBCF) hr).mpr h

theorem norm_cZeroUnit (k : ℕ) : ‖cZeroUnit k‖ = 1 := by
  apply le_antisymm
  · apply cZero_norm_le zero_le_one
    intro i
    rw [cZeroUnit_apply]
    split_ifs <;> simp
  · have h : ‖cZeroUnit k k‖ ≤ ‖cZeroUnit k‖ := (cZeroUnit k).toBCF.norm_coe_le_norm k
    rwa [cZeroUnit_apply, ite_eq_left rfl, norm_one] at h

theorem norm_sum_cZeroUnit_le (s : Finset ℕ) {c : ℕ → ℝ} (hc : ∀ k, ‖c k‖ ≤ 1) :
    ‖∑ k ∈ s, c k • cZeroUnit k‖ ≤ 1 := by
  apply cZero_norm_le zero_le_one
  intro i
  let e : C₀(ℕ, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => x i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have he : (∑ k ∈ s, c k • cZeroUnit k) i = if i ∈ s then c i else 0 := by
    change e (∑ k ∈ s, c k • cZeroUnit k) = _
    rw [map_sum]
    change ∑ k ∈ s, c k * cZeroUnit k i = _
    simp only [cZeroUnit_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  rw [he]
  split_ifs
  · exact hc i
  · simp

/-- The values of a continuous linear functional on the unit vectors are absolutely summable. -/
theorem tendsto_dual_cZeroUnit (f : StrongDual ℝ C₀(ℕ, ℝ)) :
    Tendsto (fun k => f (cZeroUnit k)) atTop (𝓝 0) := by
  have hs : Summable fun k => ‖f (cZeroUnit k)‖ := by
    apply summable_of_sum_le (c := ‖f‖) (fun _ => norm_nonneg _)
    intro s
    let c k := (SignType.sign (f (cZeroUnit k)) : ℝ)
    have hc k : ‖c k‖ ≤ 1 := by
      change ‖(SignType.sign (f (cZeroUnit k)) : ℝ)‖ ≤ 1
      cases SignType.sign (f (cZeroUnit k)) <;> simp
    have he : ∑ k ∈ s, ‖f (cZeroUnit k)‖ = f (∑ k ∈ s, c k • cZeroUnit k) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul, smul_eq_mul, Real.norm_eq_abs]
      exact (sign_mul_self _).symm
    rw [he]
    exact (le_abs_self _).trans
      ((f.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg f) (norm_sum_cZeroUnit_le s hc)))
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hs.tendsto_atTop_zero

theorem weakTendsto_cZeroUnit : WeakTendsto cZeroUnit atTop 0 :=
  weakTendsto_of_dual fun f => by
    rw [map_zero]
    exact tendsto_dual_cZeroUnit f

section Row

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The injection into the i-th copy of E in ℓ₁ⁿ(E). -/
def rowPut (i : Fin n) : E →L[ℝ] PiLp 1 fun _ : Fin n => E :=
  LinearMap.mkContinuous
    { toFun := fun a => PiLp.single 1 i a
      map_add' := fun _ _ => PiLp.single_add 1 i
      map_smul' := fun r a => by
        ext j
        by_cases hj : j = i
        · subst j
          simp
        · simp [hj] }
    1 fun a => by
      rw [one_mul]
      exact (PiLp.norm_single 1 (fun _ : Fin n => E) i a).le

theorem rowPut_same (i : Fin n) (a : E) : rowPut i a i = a :=
  PiLp.single_eq_same (β := fun _ : Fin n => E) 1 i a

theorem rowPut_other {i j : Fin n} (h : j ≠ i) (a : E) : rowPut i a j = 0 :=
  PiLp.single_eq_of_ne (β := fun _ : Fin n => E) 1 h a

theorem norm_rowPut (i : Fin n) (a : E) : ‖rowPut i a‖ = ‖a‖ :=
  PiLp.norm_single 1 (fun _ : Fin n => E) i a

theorem norm_add_rowPut {i : Fin n} {w : PiLp 1 fun _ : Fin n => E} (hw : w i = 0) (a : E) :
    ‖w + rowPut i a‖ = ‖w‖ + ‖a‖ := by
  rw [← norm_rowPut i a, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [PiLp.add_apply]
  by_cases hj : j = i
  · subst j
    rw [hw, zero_add, norm_zero, zero_add]
  · rw [rowPut_other hj, add_zero, norm_zero, add_zero]

end Row

/-- The ℓ₁-sum of finitely many copies of c₀. -/
abbrev LoneRow (n : ℕ) := PiLp 1 fun _ : Fin n => C₀(ℕ, ℝ)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem weakTendsto_add_cZeroUnit (J : C₀(ℕ, ℝ) →L[ℝ] X) (x : X) (δ : ℝ) :
    WeakTendsto (fun k => x + J (δ • cZeroUnit k)) atTop x := by
  apply weakTendsto_of_dual
  intro f
  have h := ((tendsto_dual_cZeroUnit (f.comp J)).const_mul δ).const_add (f x)
  rw [mul_zero, add_zero] at h
  apply h.congr
  intro k
  rw [map_add, map_smul, map_smul, smul_eq_mul]
  rfl

/-- If D contains the translate by x of the unit ball of an isometric copy of ℓ₁ⁿ(c₀),
it contains a tree of height n rooted at x with every leaf at distance one from x. -/
theorem hasTree_of_row {n : ℕ} (hn : 0 < n) (R : LoneRow n →L[ℝ] X)
    (hR : ∀ w, ‖R w‖ = ‖w‖) {D : Set X} {x : X} (hD : ∀ w, ‖w‖ ≤ 1 → x + R w ∈ D) :
    HasTree D {y | ‖y - x‖ = 1} (1 / (n : ℝ)) n x := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs k : ‖(1 / (n : ℝ)) • cZeroUnit k‖ = 1 / n := by
    rw [norm_smul, norm_cZeroUnit, mul_one, Real.norm_of_nonneg (one_div_pos.mpr hn').le]
  have main (r : ℕ) : ∀ i, i + r = n → ∀ w : LoneRow n, ‖w‖ = i / n →
      (∀ j : Fin n, i ≤ j → w j = 0) →
      HasTree D {y | ‖y - x‖ = 1} (1 / (n : ℝ)) r (x + R w) := by
    induction r with
    | zero =>
      intro i hi w hw _
      have h1 : ‖w‖ = 1 := by
        rw [hw, show i = n by omega, div_self hn'.ne']
      refine .leaf (hD w h1.le) ?_
      change ‖x + R w - x‖ = 1
      rw [add_sub_cancel_left, hR, h1]
    | succ r ih =>
      intro i hi w hw hz
      have hin : i < n := by omega
      let a : Fin n := ⟨i, hin⟩
      have he k : x + R w + (R.comp (rowPut a)) ((1 / (n : ℝ)) • cZeroUnit k) =
          x + R (w + rowPut a ((1 / (n : ℝ)) • cZeroUnit k)) := by
        rw [map_add R, ← add_assoc]
        rfl
      refine .node (hD w ?_)
        (fun k => x + R w + (R.comp (rowPut a)) ((1 / (n : ℝ)) • cZeroUnit k))
        (weakTendsto_add_cZeroUnit _ _ _) ?_ ?_
      · rw [hw, div_le_one hn']
        exact_mod_cast hin.le
      · intro k
        rw [add_sub_cancel_left]
        change ‖R (rowPut a _)‖ ≤ _
        rw [hR, norm_rowPut, hs]
      · intro k
        rw [he]
        refine ih (i + 1) (by omega) _ ?_ ?_
        · rw [norm_add_rowPut (hz a le_rfl), hs, hw, Nat.cast_add, Nat.cast_one, add_div]
        · intro j hj
          have hja : j ≠ a := by
            rintro rfl
            exact Nat.not_succ_le_self i hj
          rw [PiLp.add_apply, hz j (by omega), rowPut_other hja, add_zero]
  have h := main n 0 (Nat.zero_add n) 0 (by simp) (fun _ _ => rfl)
  rwa [map_zero, add_zero] at h

end Publication9.Revision20261222
