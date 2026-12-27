module

public import Publication9.Revision20261222.StarProducts
public import Publication9.Vendor.OpenAI.Basic

/-! Przestrzeń różnic i domknięta otoczka liniowa, Main-2026-12-22.tex, wiersze 147–148. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Pointwise
namespace Publication9.Revision20261222

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {B C : Set X} {b : X}

/-- V(B) z artykułu. Używamy istniejącej definicji domkniętej otoczki liniowej różnic. -/
abbrev differenceSpan (B : Set X) : Submodule ℝ X :=
  OAI.ReflexiveFixedPoints.differenceSpan B

theorem sub_mem_differenceSpan {x y : X} (hx : x ∈ B) (hy : y ∈ B) :
    x - y ∈ differenceSpan B := by
  exact subset_closure (Submodule.subset_span (Set.sub_mem_sub hx hy))

theorem differenceSpan_mono (h : B ⊆ C) : differenceSpan B ≤ differenceSpan C := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact Set.sub_mem_sub (h hx) (h hy)

theorem closedSpan_eq_differenceSpan_sup (hb : b ∈ B) :
    (Submodule.span ℝ B).topologicalClosure = differenceSpan B ⊔ Submodule.span ℝ {b} := by
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      intro x hx
      exact Submodule.mem_sup.mpr ⟨x - b, sub_mem_differenceSpan hx hb, b,
        Submodule.subset_span (mem_singleton b), sub_add_cancel x b⟩
    · exact Submodule.isClosed_sup_finiteDimensional _ _ (Submodule.isClosed_topologicalClosure _)
  · apply sup_le
    · apply Submodule.topologicalClosure_mono
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact (Submodule.span ℝ B).sub_mem (Submodule.subset_span hx) (Submodule.subset_span hy)
    · exact (Submodule.span_mono (singleton_subset_iff.mpr hb)).trans
        (Submodule.le_topologicalClosure _)

/-- Włączenie podprzestrzeni w dowolną większą przestrzeń z (*). -/
theorem HasStar.of_submodule_le {E F : Submodule ℝ X} (h : HasStar F) (hle : E ≤ F) :
    HasStar E := by
  let J := E.subtypeL.codRestrict F (fun y => hle y.property)
  apply hasStar_of_bounded_below h J (c := 1) zero_lt_one
  intro y
  rw [one_mul]
  exact le_rfl

theorem hasStar_real : HasStar ℝ := by
  apply hasStar_of_small_weak_neighborhoods
  intro D hn _ _ _ ε hε
  refine ⟨D, ⟨hn, 0, -1, by ext; simp⟩, ?_⟩
  intro x _
  let f : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  have hc := WeakBilin.eval_continuous (topDualPairing ℝ ℝ).flip f
  let V := (toWeakSpace ℝ ℝ).symm ⁻¹' Metric.ball x (ε / 3)
  have hv : V ∈ 𝓝 (toWeakSpace ℝ ℝ x) :=
    hc.continuousAt (Metric.ball_mem_nhds x (by positivity : 0 < ε / 3))
  refine ⟨V, hv, lt_of_le_of_lt (Metric.diam_le_of_subset_closedBall
    (x := x) (by positivity : 0 ≤ ε / 3) ?_) (by linarith)⟩
  exact fun _ hy => Metric.ball_subset_closedBall hy.2

/-- Dodanie jednego kierunku do domkniętej podprzestrzeni zachowuje (*). -/
theorem HasStar.sup_singleton {E : Submodule ℝ X} (h : HasStar E)
    (hc : IsClosed (E : Set X)) (b : X) : HasStar (E ⊔ Submodule.span ℝ {b} : Submodule ℝ X) := by
  by_cases hb : b ∈ E
  · have hs : Submodule.span ℝ {b} ≤ E :=
      Submodule.span_le.mpr (singleton_subset_iff.mpr hb)
    rwa [sup_eq_left.mpr hs]
  let W := E ⊔ Submodule.span ℝ {b}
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
  apply hasStar_of_bounded_below (h.prod hasStar_real) J (show 0 < 1 + ‖P‖ by positivity)
  intro x
  have he : P (J x) = (x : X) := sub_add_cancel (x : X) (a x • b)
  have hle := P.le_opNorm (J x)
  rw [he] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))

theorem hasStar_closedSpan_iff_differenceSpan (hn : B.Nonempty) :
    HasStar (Submodule.span ℝ B).topologicalClosure ↔ HasStar (differenceSpan B) := by
  obtain ⟨x, hx⟩ := hn
  rw [closedSpan_eq_differenceSpan_sup hx]
  exact ⟨fun h => h.of_submodule_le le_sup_left,
    fun h => h.sup_singleton (Submodule.isClosed_topologicalClosure _) x⟩

end Publication9.Revision20261222
