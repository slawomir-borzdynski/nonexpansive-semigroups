module

public import Publication9.Revision20261222.ExampleXUnits
public import Publication9.Revision20261222.FactorCoordinates

/-! Przykład 4.11 w Main-2026-12-22.tex, wiersze 572–586: z rozkładu włączenia
H ⊆ X przez Bᵐ wynika (*) dla V(Kᵢ), i ∈ I. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace Publication9.Revision20261222

/-- Numer wiersza, w którym leży współrzędna k. -/
def exampleRow (k : ℕ) : ℕ := (exampleEnum k).1

theorem norm_exampleXCoord_le (k : ℕ) : ‖exampleXCoord k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem exampleHX_norm_le {x : ExampleX} (hx : x ∈ exampleHX) : ‖x‖ ≤ 1 := by
  have h : exampleHX ⊆ Metric.closedBall 0 1 := by
    refine closedConvexHull_min ?_ (convex_closedBall _ _) Metric.isClosed_closedBall
    rintro _ (rfl | ⟨n, rfl⟩)
    · exact Metric.mem_closedBall_self zero_le_one
    · exact mem_closedBall_zero_iff.mpr (norm_exampleXUnit n).le
  exact mem_closedBall_zero_iff.mp (h hx)

/-- Wiersz 579: ‖e_k − x‖ ≤ 1, gdy x znika na wierszu współrzędnej k. -/
theorem norm_exampleXUnit_sub_le {x : ExampleX} (hx : ‖x‖ ≤ 1) {k : ℕ}
    (h0 : x.1 (exampleRow k) = 0) : ‖exampleXUnit k - x‖ ≤ 1 := by
  rw [sub_eq_neg_add]
  refine cZeroSum_norm_add_put_le ?_ _ ((norm_neg x).trans_le hx) ?_
  · change -x.1 (exampleRow k) = 0
    rw [h0, neg_zero]
  · rw [norm_rowPut, norm_cZeroUnit]

/-- Wiersz 581: e_k^*(e_k − x) = 1. -/
theorem exampleXCoord_unit_sub {x : ExampleX} {k : ℕ} (h0 : x.1 (exampleRow k) = 0) :
    exampleXCoord k (exampleXUnit k - x) = 1 := by
  have h : exampleXCoord k x = 0 := by
    change x.1 (exampleRow k) (exampleEnum k).2.1 (exampleEnum k).2.2 = 0
    rw [h0]
    rfl
  rw [map_sub, exampleXCoord_unit, ite_eq_left rfl, h, sub_zero]

/-- Wiersz 579 w postaci równości. -/
theorem norm_exampleXUnit_sub {x : ExampleX} (hx : x ∈ exampleHX) {k : ℕ}
    (h0 : x.1 (exampleRow k) = 0) : ‖exampleXUnit k - x‖ = 1 := by
  refine le_antisymm (norm_exampleXUnit_sub_le (exampleHX_norm_le hx) h0) ?_
  rw [← exampleXCoord_unit_sub h0]
  exact (le_abs_self _).trans (exampleXCoord_le _ k)

/-- Punkty H, które mają tylko skończenie wiele niezerowych wierszy, tworzą zbiór gęsty. -/
theorem dense_exampleHX_finite :
    Dense {x : exampleHX | {m | (x : ExampleX).1 m ≠ 0}.Finite} := by
  have hc : convexHull ℝ (insert 0 (range exampleXUnit)) ⊆
      {x : ExampleX | {m | x.1 m ≠ 0}.Finite} := by
    refine convexHull_min ?_ ?_
    · rintro _ (rfl | ⟨n, rfl⟩)
      · simp
      · refine (finite_singleton (exampleRow n)).subset fun m hm => ?_
        by_contra hne
        exact hm (cZeroPut_other (E := fun m => LoneRow (m + 1)) hne _)
    · intro x hx y hy s t _ _ _
      refine (hx.union hy).subset fun m hm => ?_
      by_contra h
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
      refine hm ?_
      let p := LinearMap.ker ((cZeroCoordinates fun m => LoneRow (m + 1)).coord m).toLinearMap
      have h1 : x ∈ p := h.1
      have h2 : y ∈ p := h.2
      exact p.add_mem (p.smul_mem s h1) (p.smul_mem t h2)
  intro x
  rw [closure_subtype]
  have hx : (x : ExampleX) ∈ closure (convexHull ℝ (insert 0 (range exampleXUnit))) := by
    rw [← closedConvexHull_eq_closure_convexHull]
    exact x.2
  refine closure_mono (fun y hy => ?_) hx
  exact ⟨⟨y, convexHull_subset_closedConvexHull hy⟩, hc hy, rfl⟩

variable {Y ι : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι] {B : Set Y}

/-- Zbiór I z wiersza 578: takie i, że e_k^*Lᵢ ≠ 0 dla współrzędnych k
z nieskończenie wielu wierszy. -/
def activeCoordinates (A : (ι → differenceSpan B) →L[ℝ] ExampleX) : Set ι :=
  {i | (exampleRow '' {k | (exampleXCoord k).comp (powerComponent A i) ≠ 0}).Infinite}

/-- Wiersze 578–586: V(Kᵢ) spełnia (*) dla każdego i ∈ I. -/
theorem InclusionFactorization.hasStar_of_active [CompleteSpace Y] {W : exampleHX → ι → B}
    {A : (ι → differenceSpan B) →L[ℝ] ExampleX} (h : InclusionFactorization exampleHX B W A)
    (hw : WeaklyCompact B) (hc : Convex ℝ B) (hs : HasNormalStructureStar B)
    {i : ι} (hi : i ∈ activeCoordinates A) : HasStar (differenceSpan (factorHull W i)) := by
  let r := Set.Infinite.natEmbedding _ hi
  choose k hk hkr using fun n => (r n).2
  have hinj : Function.Injective fun n => exampleRow (k n) := fun a b hab =>
    r.injective (Subtype.ext ((hkr a).symm.trans (hab.trans (hkr b))))
  refine h.hasStar_factorHull hw hc hs (fun n => exampleXCoord (k n))
    (fun n => norm_exampleXCoord_le _) hk
    (fun n => ⟨exampleXUnit (k n), mem_nullSimplex_self _ _⟩) dense_exampleHX_finite ?_
  intro x hx
  have ht := hinj.tendsto_cofinite.eventually hx.compl_mem_cofinite
  rw [Nat.cofinite_eq_atTop] at ht
  filter_upwards [ht] with n hn
  have h0 : (x : ExampleX).1 (exampleRow (k n)) = 0 := not_not.mp hn
  exact ⟨norm_exampleXUnit_sub_le (exampleHX_norm_le x.2) h0, exampleXCoord_unit_sub h0⟩

/-- Wiersze 572–586 w całości: z rozkładu LW = id na H przez Bᵐ jak w twierdzeniu 4.3
wynika (*) dla V(Kᵢ), i ∈ I. -/
theorem exampleHX_factorization [CompleteSpace Y] {W : ExampleX → ι → Y}
    {L : (ι → Y) → ExampleX} (hw : WeaklyCompact B) (hc : Convex ℝ B)
    (hs : HasNormalStructureStar B) (hW : LipschitzOnWith 1 W exampleHX)
    (hm : MapsTo W exampleHX (univ.pi fun _ => B))
    (hL : LipschitzOnWith 1 L (univ.pi fun _ => B)) (ha : IsAffineOn (univ.pi fun _ => B) L)
    (he : ∀ x ∈ exampleHX, L (W x) = x) :
    ∃ A : (ι → differenceSpan B) →L[ℝ] ExampleX,
      InclusionFactorization exampleHX B (fun x i => ⟨W x i, hm x.2 i (mem_univ i)⟩) A ∧
      ∀ i ∈ activeCoordinates A,
        HasStar (differenceSpan (closedConvexHull ℝ ((fun x => W x i) '' exampleHX))) := by
  have hn : Nonempty ι := by
    by_contra h
    have := not_nonempty_iff.mp h
    have h1 := he _ (mem_nullSimplex_self exampleXUnit 0)
    have h2 := he _ (zero_mem_nullSimplex exampleXUnit)
    have h3 := norm_exampleXUnit 0
    rw [← h1, Subsingleton.elim (W (exampleXUnit 0)) (W 0), h2, norm_zero] at h3
    exact zero_ne_one h3
  obtain ⟨j⟩ := hn
  obtain ⟨A, hA⟩ := exists_inclusionFactorization hc
    ⟨_, hm (zero_mem_nullSimplex exampleXUnit) j (mem_univ j)⟩ hW hm hL ha he
  refine ⟨A, hA, fun i hi => ?_⟩
  rw [image_eq_range]
  exact hA.hasStar_of_active hw hc hs hi

end Publication9.Revision20261222
