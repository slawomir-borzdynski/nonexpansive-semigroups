module

public import Publication9.Revision20261222.ExampleRows
public import Publication9.Revision20261222.NullSimplex

/-! Współrzędne i wektory jednostkowe w przestrzeni X z przykładu 4.10
(Main-2026-12-22.tex, wiersze 552 i 558–559, część dla X). Wektory jednostkowe
są słabo zerowe w X, więc zbiór H jest w X słabo zwarty. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical ZeroAtInfty
namespace Publication9.Revision20261222

/-- Zbiór H opisany przez współrzędne względem ciągu słabo zerowego (wiersz 558). -/
theorem mem_nullSimplex_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : ℕ → E} (hu : WeakTendsto u atTop 0) (c : ℕ → E →L[ℝ] ℝ)
    (hc : ∀ n k, c k (u n) = if k = n then 1 else 0)
    (hi : ∀ x y, (∀ k, c k x = c k y) → x = y) {x : E} :
    x ∈ nullSimplex u ↔ (fun k => c k x) ∈ subWeights := by
  have ht {a : ℕ → ℝ} (ha : a ∈ subWeights) (k : ℕ) : c k (∑' n, a n • u n) = a k := by
    refine ((c k).map_tsum (summable_subWeights_smul hu ha)).trans
      ((tsum_eq_single k fun n hn => ?_).trans ?_)
    · rw [map_smul, hc, ite_eq_right (Ne.symm hn), smul_zero]
    · rw [map_smul, hc, ite_eq_left rfl, smul_eq_mul, mul_one]
  rw [nullSimplex_eq_image hu]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have h : (fun k => c k (∑' n, a n • u n)) = a := funext (ht ha)
    change (fun k => c k (∑' n, a n • u n)) ∈ subWeights
    rwa [h]
  · intro h
    exact ⟨_, h, hi _ _ (ht h)⟩

/-- Numery współrzędnych w X: wiersz, kopia c₀ w wierszu i miejsce w tej kopii. -/
abbrev ExampleIndex := (m : ℕ) × (Fin (m + 1) × ℕ)

/-- Ustalone ponumerowanie współrzędnych X liczbami naturalnymi (wiersz 552). -/
def exampleEnum : ℕ ≃ ExampleIndex :=
  have : Infinite ExampleIndex := Infinite.of_injective (fun n : ℕ => ⟨0, 0, n⟩) fun a b h => by
    simpa using h
  (nonempty_equiv_of_countable (α := ℕ) (β := ExampleIndex)).some

theorem cZero_norm_apply_le (x : C₀(ℕ, ℝ)) (i : ℕ) : ‖x i‖ ≤ ‖x‖ := x.toBCF.norm_coe_le_norm i

theorem exampleX_index_le (x : ExampleX) (p : ExampleIndex) : ‖x.1 p.1 p.2.1 p.2.2‖ ≤ ‖x‖ :=
  (cZero_norm_apply_le _ _).trans ((PiLp.norm_apply_le _ _).trans (cZeroSum_norm_coord_le x p.1))

/-- Współrzędna o numerze k jako ciągły funkcjonał na X. -/
def exampleXCoord (k : ℕ) : ExampleX →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => x.1 (exampleEnum k).1 (exampleEnum k).2.1 (exampleEnum k).2.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    fun x => (exampleX_index_le x _).trans_eq (one_mul _).symm

theorem exampleXCoord_le (x : ExampleX) (k : ℕ) : |exampleXCoord k x| ≤ ‖x‖ :=
  exampleX_index_le x _

theorem exampleX_ext {x y : ExampleX} (h : ∀ k, exampleXCoord k x = exampleXCoord k y) :
    x = y := by
  refine Subtype.ext (lp.ext (funext fun m => PiLp.ext fun i => DFunLike.ext _ _ fun j => ?_))
  have hk := h (exampleEnum.symm ⟨m, i, j⟩)
  change x.1 (exampleEnum _).1 (exampleEnum _).2.1 (exampleEnum _).2.2 =
    y.1 (exampleEnum _).1 (exampleEnum _).2.1 (exampleEnum _).2.2 at hk
  rwa [Equiv.apply_symm_apply] at hk

/-- Wektor jednostkowy w X o podanym położeniu. -/
def exampleXPlace (p : ExampleIndex) : ExampleX :=
  cZeroPut (E := fun m => LoneRow (m + 1)) p.1 (rowPut p.2.1 (cZeroUnit p.2.2))

theorem exampleXPlace_apply (p q : ExampleIndex) :
    (exampleXPlace p).1 q.1 q.2.1 q.2.2 = if q = p then 1 else 0 := by
  obtain ⟨m, i, j⟩ := p
  obtain ⟨m', i', j'⟩ := q
  change (cZeroPut (E := fun m => LoneRow (m + 1)) m (rowPut i (cZeroUnit j))).1 m' i' j' = _
  by_cases hm : m' = m
  · subst hm
    rw [cZeroPut_same]
    by_cases hi : i' = i
    · subst hi
      rw [rowPut_same, cZeroUnit_apply]
      simp
    · rw [rowPut_other hi, ite_eq_right (by simp [hi])]
      rfl
  · rw [cZeroPut_other hm, ite_eq_right (by simp [hm])]
    rfl

/-- Suma wektorów o normie co najwyżej jeden z różnych wierszy ma normę co najwyżej jeden. -/
theorem norm_sum_cZeroPut_le {ι : Type} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] (s : Finset ι) {w : ∀ i, E i} (hw : ∀ i, ‖w i‖ ≤ 1) :
    ‖∑ i ∈ s, cZeroPut i (w i)‖ ≤ 1 := by
  refine (cZeroSum_norm_le_iff zero_le_one).mpr fun j => ?_
  rw [← cZeroCoordinates_coord, map_sum]
  by_cases hj : j ∈ s
  · have h := Finset.sum_eq_single_of_mem (f := fun i =>
      (cZeroCoordinates E).coord j (cZeroPut i (w i))) j hj
      fun i _ hi => (cZeroCoordinates E).other j i hi.symm _
    rw [h, cZeroCoordinates_coord, cZeroPut_same]
    exact hw j
  · have h := Finset.sum_eq_zero (f := fun i =>
      (cZeroCoordinates E).coord j (cZeroPut i (w i))) (s := s)
      fun i hi => (cZeroCoordinates E).other j i (fun h => hj (h ▸ hi)) _
    rw [h, norm_zero]
    exact zero_le_one

/-- Funkcjonał na X ma tylko skończenie wiele dużych wartości na wektorach jednostkowych. -/
theorem finite_exampleXPlace_large (f : StrongDual ℝ ExampleX) {ε : ℝ} (hε : 0 < ε) :
    {p : ExampleIndex | ε ≤ ‖f (exampleXPlace p)‖}.Finite := by
  let S := {p : ExampleIndex | ε ≤ ‖f (exampleXPlace p)‖}
  have hrow : (Sigma.fst '' S).Finite := by
    by_contra hinf
    obtain ⟨N, hN⟩ := exists_nat_gt (‖f‖ / ε)
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have hp (m : ℕ) : ∃ w : LoneRow (m + 1), ‖w‖ ≤ 1 ∧
        (m ∈ t → ε ≤ f (cZeroPut (E := fun m => LoneRow (m + 1)) m w)) := by
      by_cases hm : m ∈ t
      · obtain ⟨⟨m', i, j⟩, hS, rfl⟩ := ht hm
        have hS' : ε ≤ ‖f (cZeroPut (E := fun m => LoneRow (m + 1)) m'
          (rowPut i (cZeroUnit j)))‖ := hS
        have hu : ‖rowPut i (cZeroUnit j)‖ = 1 := by rw [norm_rowPut, norm_cZeroUnit]
        rcases le_total 0 (f (cZeroPut (E := fun m => LoneRow (m + 1)) m'
          (rowPut i (cZeroUnit j)))) with h | h
        · exact ⟨_, hu.le, fun _ => by rwa [Real.norm_of_nonneg h] at hS'⟩
        · refine ⟨-rowPut i (cZeroUnit j), by rw [norm_neg, hu], fun _ => ?_⟩
          rwa [map_neg, map_neg, ← Real.norm_of_nonpos h]
      · exact ⟨0, by simp, fun h => absurd h hm⟩
    choose w hw hfw using hp
    have h1 : (N : ℝ) * ε ≤ f (∑ m ∈ t, cZeroPut (E := fun m => LoneRow (m + 1)) m (w m)) := by
      rw [map_sum, ← hcard, ← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun m hm => hfw m hm
    have h2 := (le_abs_self _).trans (f.le_opNorm
      (∑ m ∈ t, cZeroPut (E := fun m => LoneRow (m + 1)) m (w m)))
    have h3 := mul_le_mul_of_nonneg_left
      (norm_sum_cZeroPut_le (E := fun m => LoneRow (m + 1)) t hw) (norm_nonneg f)
    rw [div_lt_iff₀ hε] at hN
    linarith
  have hfib (m : ℕ) : {q : Fin (m + 1) × ℕ | ε ≤ ‖f (exampleXPlace ⟨m, q⟩)‖}.Finite := by
    have hi (i : Fin (m + 1)) : {j : ℕ | ε ≤ ‖f (exampleXPlace ⟨m, i, j⟩)‖}.Finite := by
      have h := tendsto_dual_cZeroUnit
        (f.comp ((cZeroPut (E := fun m => LoneRow (m + 1)) m).comp (rowPut i)))
      have h' := h.norm.eventually (gt_mem_nhds (by rwa [norm_zero]))
      rw [← Nat.cofinite_eq_atTop] at h'
      exact h'.subset fun j hj => not_lt.mpr hj
    refine (Set.finite_iUnion fun i => (hi i).image (Prod.mk i)).subset ?_
    rintro ⟨i, j⟩ h
    exact mem_iUnion.mpr ⟨i, j, h, rfl⟩
  refine (hrow.biUnion fun m _ => (hfib m).image (Sigma.mk m)).subset ?_
  rintro ⟨m, q⟩ h
  exact mem_biUnion (mem_image_of_mem Sigma.fst h) ⟨q, h, rfl⟩

/-- Wektory jednostkowe w X w ustalonej kolejności. -/
def exampleXUnit (n : ℕ) : ExampleX := exampleXPlace (exampleEnum n)

theorem exampleXCoord_unit (n k : ℕ) :
    exampleXCoord k (exampleXUnit n) = if k = n then 1 else 0 := by
  refine (exampleXPlace_apply (exampleEnum n) (exampleEnum k)).trans ?_
  simp only [exampleEnum.apply_eq_iff_eq]

theorem norm_exampleXUnit (n : ℕ) : ‖exampleXUnit n‖ = 1 := by
  rw [exampleXUnit, exampleXPlace, norm_cZeroPut, norm_rowPut, norm_cZeroUnit]

/-- Wektory jednostkowe są słabo zerowe w X (wiersze 558–559). -/
theorem weakTendsto_exampleXUnit : WeakTendsto exampleXUnit atTop 0 := by
  refine weakTendsto_of_dual fun f => ?_
  rw [map_zero, ← Nat.cofinite_eq_atTop, Metric.tendsto_nhds]
  intro ε hε
  refine ((finite_exampleXPlace_large f hε).preimage exampleEnum.injective.injOn).subset
    fun n hn => ?_
  simpa [exampleXUnit] using hn

/-- Zbiór H z wiersza 558 jako podzbiór X. -/
def exampleHX : Set ExampleX := nullSimplex exampleXUnit

/-- H jest słabo zwarty w X. -/
theorem weaklyCompact_exampleHX : WeaklyCompact exampleHX :=
  weaklyCompact_nullSimplex weakTendsto_exampleXUnit

/-- H w X składa się z nieujemnych ciągów o sumie co najwyżej jeden (wiersz 558). -/
theorem mem_exampleHX_iff {x : ExampleX} :
    x ∈ exampleHX ↔ (fun k => exampleXCoord k x) ∈ subWeights :=
  mem_nullSimplex_iff weakTendsto_exampleXUnit exampleXCoord exampleXCoord_unit
    fun _ _ => exampleX_ext

end Publication9.Revision20261222
