module

public import Publication9.Revision20261222.StarLocalization
public import Publication9.RNPFromDentability
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-! Trwałość RNP potrzebna w wersji lematu 4.2 z RNP w miejsce (*),
Main-2026-12-22.tex, wiersze 147–151 i 537. -/

@[expose] public section
noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped Pointwise NNReal ENNReal RealInnerProductSpace
namespace Publication9.Revision20261222

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {B C : Set X} {ε : ℝ}

/-- Punkty C odległe od x co najmniej o ε. -/
def farPoints (C : Set X) (ε : ℝ) (x : X) : Set X := {y ∈ C | ε ≤ ‖y - x‖}

omit [NormedSpace ℝ X] in
theorem farPoints_mono (h : B ⊆ C) (x : X) : farPoints B ε x ⊆ farPoints C ε x :=
  fun _ hy => ⟨h hy.1, hy.2⟩

/-- Dentowalność przechodzi przez operator ograniczony z dołu. -/
theorem dentability_of_bounded_below (h : HasBoundedSetDentability X) (J : Y →L[ℝ] X)
    {c : ℝ} (hc : 0 < c) (hlower : ∀ y, ‖y‖ ≤ c * ‖J y‖) : HasBoundedSetDentability Y := by
  intro C hn M hM ε hε
  obtain ⟨_, ⟨y, hy, rfl⟩, hout⟩ := h (J '' C) (hn.image J) (‖J‖₊ * M) (by
    rintro _ ⟨y, hy, rfl⟩
    exact (J.le_opNorm y).trans (mul_le_mul_of_nonneg_left (hM y hy) (norm_nonneg _)))
    (ε / c) (div_pos hε hc)
  refine ⟨y, hy, fun hin => hout ?_⟩
  have hi := image_closure_subset_closure_image J.continuous (mem_image_of_mem J hin)
  rw [← ContinuousLinearMap.coe_coe, LinearMap.image_convexHull] at hi
  refine closure_mono (convexHull_mono ?_) hi
  rintro _ ⟨z, ⟨hz, hd⟩, rfl⟩
  refine ⟨mem_image_of_mem J hz, (div_le_iff₀' hc).mpr ?_⟩
  exact hd.trans ((hlower _).trans_eq (by rw [map_sub]; rfl))

/-- W przestrzeni z iloczynem skalarnym wystarcza punkt o prawie największej normie. -/
theorem dentability_innerProductSpace {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : HasBoundedSetDentability H := by
  intro C hn M hM ε hε
  have hb : BddAbove ((fun y : H => ‖y‖ ^ 2) '' C) := by
    refine ⟨(M : ℝ) ^ 2, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (hM y hy) 2
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hn.image _)
    (sub_lt_self (sSup ((fun y : H => ‖y‖ ^ 2) '' C)) (by positivity : 0 < ε ^ 2))
  set R := sSup ((fun y : H => ‖y‖ ^ 2) '' C)
  refine ⟨x, hx, fun hin => ?_⟩
  let S : Set H := {y | ⟪x, y⟫ ≤ (R + ‖x‖ ^ 2 - ε ^ 2) / 2}
  have hS : closure (convexHull ℝ {y ∈ C | ε ≤ ‖y - x‖}) ⊆ S := by
    apply closure_minimal (convexHull_min _ _)
      (isClosed_le (continuous_const.inner continuous_id) continuous_const)
    · rintro y ⟨hy, hd⟩
      have h1 : ‖y‖ ^ 2 ≤ R := le_csSup hb (mem_image_of_mem _ hy)
      have h2 := norm_sub_sq_real y x
      have h3 := pow_le_pow_left₀ hε.le hd 2
      rw [real_inner_comm] at h2
      change ⟪x, y⟫ ≤ _
      linarith
    · exact convex_halfSpace_le (innerSL ℝ x).toLinearMap.isLinear _
  have hself : ⟪x, x⟫ ≤ (R + ‖x‖ ^ 2 - ε ^ 2) / 2 := hS hin
  rw [real_inner_self_eq_norm_sq] at hself
  linarith

theorem dentability_finiteDimensional (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : HasBoundedSetDentability E := by
  let P := (toEuclidean (E := E)).symm.toContinuousLinearMap
  apply dentability_of_bounded_below dentability_innerProductSpace
    (toEuclidean (E := E)).toContinuousLinearMap (show 0 < 1 + ‖P‖ by positivity)
  intro y
  have h := P.le_opNorm (toEuclidean y)
  have he : P (toEuclidean y) = y := toEuclidean.symm_apply_apply y
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))

/-! ### Podprzestrzenie i izomorfizmy -/

/-- Podprzestrzeń zupełna przestrzeni Banacha z RNP ma RNP, także po izomorfizmie. -/
theorem hasRNP_of_bounded_below [CompleteSpace X] [CompleteSpace Y] (h : HasRNP X)
    (J : Y →L[ℝ] X) {c : ℝ} (hc : 0 < c) (hlower : ∀ y, ‖y‖ ≤ c * ‖J y‖) : HasRNP Y :=
  rnp_iff_boundedSetDentability.mpr
    (dentability_of_bounded_below (rnp_iff_boundedSetDentability.mp h) J hc hlower)

theorem hasRNP_submodule [CompleteSpace X] (h : HasRNP X) (E : Submodule ℝ X)
    [CompleteSpace E] : HasRNP E := by
  apply hasRNP_of_bounded_below h E.subtypeL (c := 1) zero_lt_one
  intro y
  rw [one_mul]
  exact le_rfl

theorem hasRNP_of_submodule_le {E F : Submodule ℝ X} [CompleteSpace E] [CompleteSpace F]
    (h : HasRNP F) (hle : E ≤ F) : HasRNP E := by
  let J := E.subtypeL.codRestrict F (fun y => hle y.property)
  apply hasRNP_of_bounded_below h J (c := 1) zero_lt_one
  intro y
  rw [one_mul]
  exact le_rfl

theorem hasRNP_of_equiv [CompleteSpace X] [CompleteSpace Y] (h : HasRNP X) (e : Y ≃L[ℝ] X) :
    HasRNP Y := by
  let P := e.symm.toContinuousLinearMap
  apply hasRNP_of_bounded_below h e.toContinuousLinearMap (show 0 < 1 + ‖P‖ by positivity)
  intro y
  have h := P.le_opNorm (e y)
  have he : P (e y) = y := e.symm_apply_apply y
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))

theorem hasRNP_iff_of_equiv [CompleteSpace X] [CompleteSpace Y] (e : X ≃L[ℝ] Y) :
    HasRNP X ↔ HasRNP Y :=
  ⟨fun h => hasRNP_of_equiv h e.symm, fun h => hasRNP_of_equiv h e⟩

theorem hasRNP_finiteDimensional (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : HasRNP E := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact rnp_iff_boundedSetDentability.mpr (dentability_finiteDimensional E)

/-! ### Dołączenie jednego wektora -/

theorem variation_mapRangeL_lt_top {Ω : Type} [MeasurableSpace Ω] {ν : VectorMeasure Ω X}
    (h : ν.variation univ < ∞) (L : X →L[ℝ] Y) :
    (ν.mapRange (L : X →+ Y) L.continuous).variation univ < ∞ := by
  have hle : (ν.mapRange (L : X →+ Y) L.continuous).variation ≤ ‖L‖₊ • ν.variation := by
    apply VectorMeasure.variation_le_of_forall_eNorm_le
    intro A _
    rw [VectorMeasure.mapRange_apply, _root_.smul_apply]
    exact (L.le_opENorm (ν A)).trans
      (mul_le_mul_right (VectorMeasure.eNorm_measure_le_variation ν A) _)
  refine (hle univ).trans_lt ?_
  rw [_root_.smul_apply]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top h

/-- Gęstość miary o wartościach w iloczynie składamy z gęstości obu współrzędnych. -/
theorem hasRNP_prod [CompleteSpace X] [CompleteSpace Y] (hX : HasRNP X) (hY : HasRNP Y) :
    HasRNP (X × Y) := by
  intro Ω m μ hμ ν hvar hnull
  let P := ContinuousLinearMap.fst ℝ X Y
  let Q := ContinuousLinearMap.snd ℝ X Y
  obtain ⟨f, hf, hfv⟩ := hX Ω m μ hμ (ν.mapRange (P : X × Y →+ X) P.continuous)
    (variation_mapRangeL_lt_top hvar P) (fun A hA hz => by
      rw [VectorMeasure.mapRange_apply, hnull A hA hz, map_zero])
  obtain ⟨g, hg, hgv⟩ := hY Ω m μ hμ (ν.mapRange (Q : X × Y →+ Y) Q.continuous)
    (variation_mapRangeL_lt_top hvar Q) (fun A hA hz => by
      rw [VectorMeasure.mapRange_apply, hnull A hA hz, map_zero])
  refine ⟨fun ω => (f ω, g ω), hf.prodMk hg, fun A hA => ?_⟩
  rw [integral_pair hf.integrableOn hg.integrableOn, ← hfv A hA, ← hgv A hA]
  rfl

theorem hasRNP_sup_singleton [CompleteSpace X] {E : Submodule ℝ X} [CompleteSpace E]
    (h : HasRNP E) (b : X) : HasRNP (E ⊔ Submodule.span ℝ {b} : Submodule ℝ X) := by
  have hc : IsClosed (E : Set X) := (completeSpace_coe_iff_isComplete.mp ‹_›).isClosed
  by_cases hb : b ∈ E
  · have hs : Submodule.span ℝ {b} ≤ E :=
      Submodule.span_le.mpr (singleton_subset_iff.mpr hb)
    rwa [sup_eq_left.mpr hs]
  let W := E ⊔ Submodule.span ℝ {b}
  have : CompleteSpace W :=
    (Submodule.isClosed_sup_finiteDimensional E (Submodule.span ℝ {b}) hc).completeSpace_coe
  have hq : E.mkQL b ≠ 0 := mt (Submodule.Quotient.mk_eq_zero E).mp hb
  obtain ⟨g, hg⟩ := SeparatingDual.exists_eq_one (R := ℝ) hq
  let f := g.comp E.mkQL
  have hf : f b = 1 := hg
  have hzero (y : X) (hy : y ∈ E) : f y = 0 := by
    have he : E.mkQL y = 0 := (Submodule.Quotient.mk_eq_zero E).mpr hy
    exact (congrArg g he).trans (map_zero g)
  let a := f.comp W.subtypeL
  let p := W.subtypeL - a.smulRight b
  have hp (x : W) : p x ∈ E := by
    change (x : X) - f x • b ∈ E
    obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp x.property
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [← he, map_add, hzero y hy, zero_add, map_smul, hf, smul_eq_mul, mul_one,
      add_sub_cancel_right]
    exact hy
  let J := (p.codRestrict E hp).prod a
  let P : (E × ℝ) →L[ℝ] X := E.subtypeL.comp (ContinuousLinearMap.fst ℝ E ℝ) +
    (ContinuousLinearMap.snd ℝ E ℝ).smulRight b
  apply hasRNP_of_bounded_below (hasRNP_prod h (hasRNP_finiteDimensional ℝ)) J
    (show 0 < 1 + ‖P‖ by positivity)
  intro x
  have he : P (J x) = (x : X) := sub_add_cancel (x : X) (a x • b)
  have hle := P.le_opNorm (J x)
  rw [he] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))

theorem hasRNP_closedSpan_iff_differenceSpan [CompleteSpace X] (hn : B.Nonempty) :
    HasRNP (Submodule.span ℝ B).topologicalClosure ↔ HasRNP (differenceSpan B) := by
  obtain ⟨x, hx⟩ := hn
  have : CompleteSpace (differenceSpan B) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : CompleteSpace (differenceSpan B ⊔ Submodule.span ℝ {x} : Submodule ℝ X) :=
    (Submodule.isClosed_sup_finiteDimensional _ _
      (Submodule.isClosed_topologicalClosure _)).completeSpace_coe
  rw [closedSpan_eq_differenceSpan_sup hx]
  exact ⟨fun h => hasRNP_of_submodule_le h le_sup_left, fun h => hasRNP_sup_singleton h x⟩

/-! ### Wyznaczanie przez zbiory przeliczalne i lokalizacja -/

/-- Zbiór niedentowalny zawiera przeliczalny podzbiór niedentowalny z tym samym ε. -/
theorem exists_countable_farPoints (hn : C.Nonempty)
    (h : ∀ x ∈ C, x ∈ closure (convexHull ℝ (farPoints C ε x))) :
    ∃ S ⊆ C, S.Nonempty ∧ S.Countable ∧
      ∀ x ∈ S, x ∈ closure (convexHull ℝ (farPoints S ε x)) := by
  classical
  obtain ⟨z, hz⟩ := hn
  have step (x : X) (hx : x ∈ C) : ∃ A ⊆ farPoints C ε x, A.Countable ∧
      x ∈ closure (convexHull ℝ A) := by
    apply exists_countable_convex_witness
    change toWeakSpace ℝ X x ∈ closure (toWeakSpace ℝ X '' convexHull ℝ (farPoints C ε x))
    rw [← (convex_convexHull ℝ _).toWeakSpace_closure ℝ]
    exact ⟨x, h x hx, rfl⟩
  choose! A hA hc hx using step
  let level : ℕ → Set X := Nat.rec {z} fun _ T => ⋃ y ∈ T, A y
  have hl (n : ℕ) : level n ⊆ C ∧ (level n).Countable := by
    induction n with
    | zero => exact ⟨singleton_subset_iff.mpr hz, countable_singleton z⟩
    | succ n ih =>
      exact ⟨iUnion₂_subset fun y hy => (hA y (ih.1 hy)).trans fun _ hw => hw.1,
        ih.2.biUnion fun y hy => hc y (ih.1 hy)⟩
  refine ⟨⋃ n, level n, iUnion_subset fun n => (hl n).1,
    ⟨z, mem_iUnion.mpr ⟨0, rfl⟩⟩, countable_iUnion fun n => (hl n).2, ?_⟩
  intro y hy
  obtain ⟨n, hn⟩ := mem_iUnion.mp hy
  have hyC := (hl n).1 hn
  have hsub : A y ⊆ farPoints (⋃ n, level n) ε y := fun w hw =>
    ⟨mem_iUnion.mpr ⟨n + 1, mem_iUnion₂.mpr ⟨y, hn, hw⟩⟩, (hA y hyC hw).2⟩
  exact closure_mono (convexHull_mono hsub) (hx y hyC)

/-- Porażka na zbiorze C przechodzi do każdej podprzestrzeni zawierającej C. -/
theorem not_dentability_of_farPoints {E : Submodule ℝ X} (hn : C.Nonempty) {M : ℝ≥0}
    (hM : ∀ x ∈ C, ‖x‖ ≤ M) (hε : 0 < ε) (hE : C ⊆ (E : Set X))
    (h : ∀ x ∈ C, x ∈ closure (convexHull ℝ (farPoints C ε x))) :
    ¬ HasBoundedSetDentability E := by
  intro hd
  obtain ⟨z, hz⟩ := hn
  obtain ⟨x, hx, hout⟩ := hd (E.subtype ⁻¹' C) ⟨⟨z, hE hz⟩, hz⟩ M (fun y hy => hM y hy) ε hε
  apply hout
  rw [closure_subtype, ← Submodule.coe_subtype, LinearMap.image_convexHull]
  refine closure_mono (convexHull_mono ?_) (h x hx)
  exact fun y hy => ⟨⟨y, hE hy.1⟩, hy, rfl⟩

/-- Brak RNP daje przeliczalny ograniczony zbiór, który wyklucza RNP
w każdej zawierającej go podprzestrzeni zupełnej. -/
theorem exists_countable_not_hasRNP [CompleteSpace X] (h : ¬ HasRNP X) :
    ∃ S : Set X, S.Countable ∧ ∀ E : Submodule ℝ X, IsClosed (E : Set X) →
      S ⊆ (E : Set X) → ¬ HasRNP E := by
  rw [rnp_iff_boundedSetDentability] at h
  unfold HasBoundedSetDentability at h
  push Not at h
  obtain ⟨C, hn, M, hM, ε, hε, hfar⟩ := h
  obtain ⟨S, hSC, hS, hc, hs⟩ := exists_countable_farPoints hn hfar
  refine ⟨S, hc, fun E hE hSE hr => ?_⟩
  have : CompleteSpace E := hE.completeSpace_coe
  exact not_dentability_of_farPoints hS (fun x hx => hM x (hSC hx)) hε hSE hs
    (rnp_iff_boundedSetDentability.mp hr)

/-- RNP jest wyznaczona przez domknięte podprzestrzenie ośrodkowe. -/
theorem hasRNP_iff_separable [CompleteSpace X] :
    HasRNP X ↔ ∀ E : Submodule ℝ X, IsClosed (E : Set X) → SeparableSpace E → HasRNP E := by
  refine ⟨fun h E hE _ => ?_, fun test => ?_⟩
  · have : CompleteSpace E := hE.completeSpace_coe
    exact hasRNP_submodule h E
  by_contra h
  obtain ⟨S, hc, hS⟩ := exists_countable_not_hasRNP h
  have hF := Submodule.isClosed_topologicalClosure (Submodule.span ℝ S)
  have hsep : IsSeparable ((Submodule.span ℝ S).topologicalClosure : Set X) :=
    hc.isSeparable.span.closure
  exact hS _ hF (fun _ hy => subset_closure (Submodule.subset_span hy))
    (test _ hF hsep.separableSpace)

theorem exists_sequence_not_hasRNP [CompleteSpace X] (hn : B.Nonempty)
    (h : ¬ HasRNP (differenceSpan B)) :
    ∃ x : ℕ → X, range x ⊆ B ∧ ¬ HasRNP (differenceSpan (range x)) := by
  have : CompleteSpace (differenceSpan B) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨S, hc, hS⟩ := exists_countable_not_hasRNP h
  let J := (differenceSpan B).subtypeL
  obtain ⟨x, hx, hsub⟩ := exists_sequence_differenceSpan hn
    (hc.image J).isSeparable (image_subset_iff.mpr fun y _ => y.property)
  refine ⟨x, hx, fun hr => ?_⟩
  have hcl : IsClosed (differenceSpan (range x) : Set X) :=
    Submodule.isClosed_topologicalClosure _
  -- Zbiór S leży w przeciwobrazie V(x) w V(B), a ten przeciwobraz zanurza się w V(x).
  let F := (differenceSpan (range x)).comap (differenceSpan B).subtype
  have hF : IsClosed (F : Set (differenceSpan B)) := hcl.preimage continuous_subtype_val
  have : CompleteSpace F := hF.completeSpace_coe
  have : CompleteSpace (differenceSpan (range x)) := hcl.completeSpace_coe
  let K := (J.comp F.subtypeL).codRestrict (differenceSpan (range x)) (fun y => y.property)
  refine hS F hF (fun y hy => hsub (mem_image_of_mem J hy)) ?_
  apply hasRNP_of_bounded_below hr K (c := 1) zero_lt_one
  intro y
  rw [one_mul]
  exact le_rfl

/-- Odpowiednik lokalizacji porażki (*) z wierszy 149–151 dla RNP. -/
theorem exists_small_sequence_not_hasRNP [CompleteSpace X] (hn : B.Nonempty) (hc : Convex ℝ B)
    (h : ¬ HasRNP (differenceSpan B)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : ℕ → X, range y ⊆ B ∧ Tendsto y atTop (𝓝 (y 0)) ∧
      Metric.diam (range y) < δ ∧ ¬ HasRNP (differenceSpan (range y)) := by
  obtain ⟨x, hx, hf⟩ := exists_sequence_not_hasRNP hn h
  obtain ⟨y, hy, _, ht, hd, he⟩ := exists_small_sequence_same_differenceSpan hc hx hδ
  exact ⟨y, hy, ht, hd, by rw [he]; exact hf⟩

end Publication9.Revision20261222
