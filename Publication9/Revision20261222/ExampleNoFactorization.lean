module

public import Publication9.Revision20261222.ExampleCover
public import Publication9.Revision20261222.ExampleSpans
public import Publication9.Revision20261222.BoxLinearization
public import Publication9.Revision20261222.WeakProducts
public import Publication9.Revision20261222.StarProducts
public import Publication9.ActionReduction

/-! Przykład 4.11 w Main-2026-12-22.tex, wiersze 588–594: włączenie H ⊆ X
nie ma rozkładu LW przez Bᵐ jak w twierdzeniu 4.3. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace Publication9.Revision20261222

/-- Rzut P na wiersze o numerach co najmniej j (wiersz 588). -/
def exampleTailMap (j : ℕ) : ExampleX →L[ℝ] ExampleX :=
  ContinuousLinearMap.id ℝ _ - (cZeroCoordinates fun m => LoneRow (m + 1)).cut (Finset.range j)

theorem exampleTailMap_row (j : ℕ) (x : ExampleX) (m : ℕ) :
    (exampleTailMap j x).1 m = if m < j then 0 else x.1 m := by
  let p := cZeroCoordinates fun m => LoneRow (m + 1)
  change x.1 m - p.coord m (p.cut (Finset.range j) x) = _
  split_ifs with h
  · rw [p.coord_cut_mem (Finset.mem_range.mpr h)]
    exact sub_self _
  · rw [p.coord_cut_notMem (fun h' => h (Finset.mem_range.mp h')), sub_zero]

theorem exampleTailMap_eq_self {j : ℕ} {x : ExampleX} (hx : x ∈ exampleTail j) :
    exampleTailMap j x = x := by
  refine Subtype.ext (lp.ext (funext fun m => ?_))
  rw [exampleTailMap_row]
  split_ifs with h
  · exact (hx m h).symm
  · rfl

theorem exampleXUnit_mem_tail {j k : ℕ} (h : j ≤ exampleRow k) :
    exampleXUnit k ∈ exampleTail j :=
  cZeroPut_mem_cZeroVanish (E := fun m => LoneRow (m + 1)) (i := exampleRow k)
    (fun h' => absurd h' (not_lt.mpr h)) _

/-- Wektory jednostkowe z wierszy o numerach co najmniej j rozpinają gęstą część PX. -/
theorem exampleTail_le_span (j : ℕ) : exampleTail j ≤ (Submodule.span ℝ
    (range fun k : {k // j ≤ exampleRow k} => exampleXUnit k)).topologicalClosure := by
  set V := (Submodule.span ℝ
    (range fun k : {k // j ≤ exampleRow k} => exampleXUnit k)).topologicalClosure with hV
  have hc : IsClosed (V : Set ExampleX) := Submodule.isClosed_topologicalClosure _
  have ht : V.comap (exampleTailMap j).toLinearMap = ⊤ := by
    refine eq_top_of_exampleXUnit_mem (hc.preimage (exampleTailMap j).continuous) fun k => ?_
    change exampleTailMap j (exampleXUnit k) ∈ V
    by_cases h : j ≤ exampleRow k
    · rw [exampleTailMap_eq_self (exampleXUnit_mem_tail h)]
      exact subset_closure (Submodule.subset_span ⟨⟨k, h⟩, rfl⟩)
    · have h0 : exampleTailMap j (exampleXUnit k) = 0 := by
        refine Subtype.ext (lp.ext (funext fun m => ?_))
        rw [exampleTailMap_row]
        split_ifs with hm
        · rfl
        · exact cZeroPut_other (E := fun m => LoneRow (m + 1)) (i := exampleRow k)
            (fun hk => hm (hk.trans_lt (not_le.mp h))) _
      rw [h0]
      exact V.zero_mem
  intro x hx
  have h := (Submodule.eq_top_iff'.mp ht) x
  change exampleTailMap j x ∈ V at h
  rwa [exampleTailMap_eq_self hx] at h

/-- Kombinacje e_k o nieujemnych współczynnikach z sumą co najwyżej jeden leżą w H. -/
theorem sum_smul_mem_exampleHX {ι : Type} (s : Finset ι) (n : ι → ℕ) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i ≤ 1) :
    ∑ i ∈ s, w i • exampleXUnit (n i) ∈ exampleHX := by
  have h := (convex_nullSimplex exampleXUnit).sum_mem (t := Finset.insertNone s)
    (w := fun o => o.elim (1 - ∑ i ∈ s, w i) w)
    (z := fun o => o.elim 0 fun i => exampleXUnit (n i)) ?_ ?_ ?_
  · rw [Finset.sum_insertNone] at h
    change (1 - ∑ i ∈ s, w i) • (0 : ExampleX) + ∑ i ∈ s, w i • exampleXUnit (n i) ∈ _ at h
    rwa [smul_zero, zero_add] at h
  · rintro (_ | i) hi
    · exact sub_nonneg.mpr h1
    · exact hw i (Finset.some_mem_insertNone.mp hi)
  · rw [Finset.sum_insertNone]
    exact sub_add_cancel _ _
  · rintro (_ | i) _
    · exact zero_mem_nullSimplex _
    · exact mem_nullSimplex_self _ _

variable {Y ι : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι] {B : Set Y}

/-- Wiersz 588: PLᵢ = 0 dla i ∉ I przy pewnym rzucie P na końcowe wiersze. -/
theorem exists_tail_inactive (A : (ι → differenceSpan B) →L[ℝ] ExampleX) :
    ∃ j, ∀ i ∉ activeCoordinates A, ∀ z, exampleTailMap j (powerComponent A i z) = 0 := by
  have h (i : ι) : ∃ j, i ∉ activeCoordinates A →
      ∀ k, j ≤ exampleRow k → (exampleXCoord k).comp (powerComponent A i) = 0 := by
    by_cases hi : i ∈ activeCoordinates A
    · exact ⟨0, fun h => absurd hi h⟩
    · obtain ⟨N, hN⟩ := (not_infinite.mp hi).bddAbove
      refine ⟨N + 1, fun _ k hk => ?_⟩
      by_contra hne
      have := hN (mem_image_of_mem _ hne)
      omega
  choose j hj using h
  refine ⟨Finset.univ.sup j, fun i hi z => exampleX_ext fun k => ?_⟩
  rw [map_zero]
  change (exampleTailMap _ (powerComponent A i z)).1 (exampleRow k) _ _ = 0
  rw [exampleTailMap_row]
  split_ifs with h
  · rfl
  · exact congrArg (fun f : differenceSpan B →L[ℝ] ℝ => f z)
      (hj i hi k ((Finset.le_sup (Finset.mem_univ i)).trans (not_lt.mp h)))

theorem hasStar_pi_submodule {E : ι → Submodule ℝ Y} (h : ∀ i, HasStar (E i)) :
    HasStar (Submodule.pi univ E) := by
  let J : Submodule.pi univ E →L[ℝ] ∀ i, E i := ContinuousLinearMap.pi fun i =>
    ((ContinuousLinearMap.proj i).comp (Submodule.pi univ E).subtypeL).codRestrict (E i)
      fun v => v.2 i (mem_univ i)
  have hJ (v) : ‖J v‖ = ‖v‖ := rfl
  exact hasStar_of_embedding (hasStar_pi _ h) J
    (J.opNorm_le_bound zero_le_one fun v => by rw [hJ, one_mul]) zero_lt_one
    fun v => by rw [hJ, one_mul]

theorem box_weights_sum_le {j : ℕ} (F : Finset {k // j ≤ exampleRow k}) (t : F → ℝ)
    (ht : ∀ k, 0 ≤ t k ∧ t k ≤ 2) :
    ∑ k : F, t k * ((1 / 2 : ℝ) ^ (k : ℕ) * (1 / 8)) ≤ 1 := by
  have h1 : ∑ k : F, (1 / 2 : ℝ) ^ (k : ℕ) ≤ 2 := by
    rw [Finset.sum_coe_sort F fun k => (1 / 2 : ℝ) ^ (k : ℕ)]
    have h := (summable_geometric_two).sum_le_tsum (F.map (Function.Embedding.subtype _))
      fun _ _ => by positivity
    rw [Finset.sum_map, tsum_geometric_two] at h
    exact h
  have h2 : ∑ k : F, t k * ((1 / 2 : ℝ) ^ (k : ℕ) * (1 / 8)) ≤
      ∑ k : F, (1 / 2 : ℝ) ^ (k : ℕ) * (1 / 4) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have : 0 < (1 / 2 : ℝ) ^ (k : ℕ) := by positivity
    nlinarith [ht k]
  rw [← Finset.sum_mul] at h2
  linarith

/-- Wiersze 588–594: rozkład włączenia H ⊆ X po przejściu do części liniowej nie istnieje. -/
theorem InclusionFactorization.false_of_exampleHX [CompleteSpace Y] {W : exampleHX → ι → B}
    {A : (ι → differenceSpan B) →L[ℝ] ExampleX} (h : InclusionFactorization exampleHX B W A)
    (hw : WeaklyCompact B) (hc : Convex ℝ B) (hs : HasNormalStructureStar B) : False := by
  obtain ⟨j, hj⟩ := exists_tail_inactive A
  let I := activeCoordinates A
  let V (i : ι) : Submodule ℝ Y := differenceSpan (factorHull W i)
  have hVB (i : ι) : V i ≤ differenceSpan B := Submodule.topologicalClosure_mono
    (Submodule.span_mono (sub_subset_sub (factorHull_subset W i hc hw.isClosed)
      (factorHull_subset W i hc hw.isClosed)))
  let G : Submodule ℝ (I → Y) := Submodule.pi univ fun i : I => V i
  have hG : HasStar G := hasStar_pi_submodule fun i => h.hasStar_of_active hw hc hs i.2
  have hGc : IsClosed (G : Set (I → Y)) := by
    rw [Submodule.coe_pi]
    exact isClosed_set_pi fun i _ => Submodule.isClosed_topologicalClosure _
  let Q : Set (I → Y) := univ.pi fun i : I => factorHull W i
  have hQ : WeaklyCompact Q := weaklyCompact_pi fun i => hw.of_closed_convex_subset
    isClosed_closedConvexHull convex_closedConvexHull (factorHull_subset W i hc hw.isClosed)
  let e (k : {k // j ≤ exampleRow k}) : ExampleX := exampleXUnit k
  let a (k : {k // j ≤ exampleRow k}) : ℝ := (1 / 2) ^ (k : ℕ) * (1 / 8)
  have ha (k) : 0 < a k := by simp only [a]; positivity
  let S : Set ExampleX := {x | x ∈ exampleHX ∧ x ∈ exampleTail j}
  let U (x : ExampleX) (i : I) : Y := if hx : x ∈ exampleHX then W ⟨x, hx⟩ i else 0
  have hUe (x) (hx : x ∈ S) (i : I) : U x i = W ⟨x, hx.1⟩ i := dite_eq_left hx.1
  have hS (F : Finset {k // j ≤ exampleRow k}) (t : F → ℝ) (ht : ∀ k, 0 ≤ t k ∧ t k ≤ 2) :
      boxPoint e a F t ∈ S :=
    ⟨sum_smul_mem_exampleHX Finset.univ (fun k : F => (k : ℕ))
      (fun k _ => mul_nonneg (ht k).1 (ha k).le) (box_weights_sum_le F t ht),
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (exampleXUnit_mem_tail k.1.2)⟩
  have hU (x) (hx : x ∈ S) (y) (hy : y ∈ S) : ‖U x - U y‖ ≤ ‖x - y‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    rw [Pi.sub_apply, hUe x hx, hUe y hy]
    exact h.lipschitz _ _ i
  have hm : MapsTo U S Q := fun x hx i _ => by
    rw [hUe x hx]
    exact mem_factorHull W i _
  have hQG (x) (hx : x ∈ Q) (y) (hy : y ∈ Q) : x - y ∈ G := fun i _ =>
    sub_mem_differenceSpan (hx i (mem_univ i)) (hy i (mem_univ i))
  let R : G →L[ℝ] (ι → differenceSpan B) := ContinuousLinearMap.pi fun i =>
    if hi : i ∈ I then ((ContinuousLinearMap.proj (⟨i, hi⟩ : I)).comp G.subtypeL).codRestrict
      (differenceSpan B) fun v => hVB i (v.2 ⟨i, hi⟩ (mem_univ _)) else 0
  let L : G →L[ℝ] ExampleX := (exampleTailMap j).comp (A.comp R)
  have hL (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      L ⟨U x - U y, hQG _ (hm hx) _ (hm hy)⟩ = x - y := by
    set v : G := ⟨U x - U y, hQG _ (hm hx) _ (hm hy)⟩ with hv
    let d := powerSub (W ⟨x, hx.1⟩) (W ⟨y, hy.1⟩)
    have h1 : exampleTailMap j (A (R v)) = exampleTailMap j (A d) := by
      rw [← sum_powerComponent A, ← sum_powerComponent A, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ I
      · congr 2
        refine Subtype.ext ?_
        have h2 : R v i = ((ContinuousLinearMap.proj (⟨i, hi⟩ : I)).comp G.subtypeL).codRestrict
            (differenceSpan B) (fun v => hVB i (v.2 ⟨i, hi⟩ (mem_univ _))) v := by
          simp only [R, ContinuousLinearMap.coe_pi', dite_eq_left hi]
        rw [h2]
        change U x ⟨i, hi⟩ - U y ⟨i, hi⟩ = _
        rw [hUe x hx, hUe y hy]
        rfl
      · rw [hj i hi, hj i hi]
    change exampleTailMap j (A (R v)) = _
    rw [h1, h.map_sub]
    exact exampleTailMap_eq_self (Submodule.sub_mem _ hx.2 hy.2)
  exact not_hasStar_exampleTail j ((hasStar_of_box_lift ha hS hU
    (convex_pi fun i _ => convex_closedConvexHull) hQ hm hGc hG hQG L hL).of_le
      (exampleTail_le_span j))

/-- Wiersze 573–594: nie istnieje rozkład LW = id na H przez skończoną potęgę zbioru B
jak w twierdzeniu 4.3. -/
theorem not_exists_exampleHX_factorization [CompleteSpace Y]
    (hw : WeaklyCompact B) (hc : Convex ℝ B) (hs : HasNormalStructureStar B) :
    ¬ ∃ (W : ExampleX → ι → Y) (L : (ι → Y) → ExampleX), LipschitzOnWith 1 W exampleHX ∧
      MapsTo W exampleHX (univ.pi fun _ => B) ∧ LipschitzOnWith 1 L (univ.pi fun _ => B) ∧
      IsAffineOn (univ.pi fun _ => B) L ∧ ∀ x ∈ exampleHX, L (W x) = x := by
  rintro ⟨W, L, hW, hm, hL, ha, he⟩
  obtain ⟨A, hA, -⟩ := exampleHX_factorization hw hc hs hW hm hL ha he
  exact hA.false_of_exampleHX hw hc hs

end Publication9.Revision20261222
