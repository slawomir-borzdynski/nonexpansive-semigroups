module

public import Publication9.Revision20261222.PiecewiseCurves
public import Publication9.Revision20261222.Statements

/-! Lemat 5.1 (Main-2026-12-27.tex, wiersze 679–707): ograniczony zbiór D jest dentowalny
wtedy i tylko wtedy, gdy rodzina R(D) jest stabilna w wahaniu. Dotyczy pojedynczego zbioru. -/

@[expose] public section
noncomputable section
open Set Metric
open scoped ENNReal NNReal unitInterval
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Wahanie krzywej na [0,1]. -/
def curveVariation (γ : C(I, X)) : ℝ≥0∞ := eVariationOn γ univ

/-- Rodzina krzywych jest stabilna w wahaniu (wiersze 680–681): dla każdego ε > 0 ma niepusty
względnie otwarty podzbiór, w którym każde dwie krzywe spełniają Var(η − γ) < ε.
Topologia pochodzi z metryki jednostajnej na C([0,1], X). -/
def StableInVariation (R : Set C(I, X)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U : Set C(I, X), IsOpen U ∧ (R ∩ U).Nonempty ∧
    ∀ γ ∈ R ∩ U, ∀ η ∈ R ∩ U, curveVariation (η - γ) < ENNReal.ofReal ε

/-- Zbiór dentowalny: ma przekroje o dowolnie małej średnicy (wiersz 121). -/
def Dentable (D : Set X) : Prop := ∀ ε : ℝ, 0 < ε → ∃ A, IsSlice D A ∧ Metric.diam A < ε

/-- Rodzina R(D): krzywe kawałkami afiniczne z początkiem w zerze i nachyleniami w D. -/
def slopeFamily (D : Set X) : Set C(I, X) :=
  {γ | γ 0 = 0 ∧ AffinePieces D 0 1 (extendUnitCurve γ)}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem extendUnitCurve_apply (γ : I → X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    extendUnitCurve γ t = γ ⟨t, ht⟩ := by
  rw [extendUnitCurve, projIcc_of_mem zero_le_one ht]

omit [NormedSpace ℝ X] in
theorem curveVariation_eq (γ : C(I, X)) :
    curveVariation γ = eVariationOn (extendUnitCurve γ) (Icc 0 1) :=
  (eVariationOn_extend_unit γ).symm

/-- Krzywa na [0,1] jako element C([0,1], X). -/
def unitCurve (η : ℝ → X) (h : ContinuousOn η (Icc 0 1)) : C(I, X) :=
  ⟨fun t => η t, continuousOn_iff_continuous_domRestrict.mp h⟩

omit [NormedSpace ℝ X] in
theorem extendUnitCurve_unitCurve {η : ℝ → X} (h : ContinuousOn η (Icc 0 1)) :
    EqOn (extendUnitCurve (unitCurve η h)) η (Icc 0 1) :=
  fun _ ht => extendUnitCurve_apply _ ht

omit [NormedSpace ℝ X] in
theorem curveVariation_unitCurve_sub {η : ℝ → X} (h : ContinuousOn η (Icc 0 1)) (γ : C(I, X)) :
    curveVariation (unitCurve η h - γ) =
      eVariationOn (fun t => η t - extendUnitCurve γ t) (Icc 0 1) := by
  rw [curveVariation_eq]
  refine eVariationOn.congr fun t ht => ?_
  rw [extendUnitCurve_apply _ ht, extendUnitCurve_apply _ ht]
  rfl

/-- Oddzielanie z wiersza 682: brak dentowalności daje warunek (5.1). -/
theorem exists_nondentable {D : Set X} (h : ¬ Dentable D) : ∃ ε : ℝ, 0 < ε ∧
    ∀ v ∈ D, v ∈ closure (convexHull ℝ {u ∈ D | ε ≤ ‖u - v‖}) := by
  by_contra! hc
  refine h fun ε hε => ?_
  obtain ⟨v, hv, hout⟩ := hc (ε / 3) (by linarith)
  obtain ⟨f, a, hfar, hfv⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ {u ∈ D | ε / 3 ≤ ‖u - v‖}).closure isClosed_closure hout
  refine ⟨{y ∈ D | a < f y}, ⟨⟨v, hv, hfv⟩, f, a, rfl⟩, ?_⟩
  have hs (y : X) (hy : y ∈ {y ∈ D | a < f y}) : ‖y - v‖ < ε / 3 := by
    by_contra! hd
    exact (hfar y (subset_closure (subset_convexHull ℝ _ ⟨hy.1, hd⟩))).not_gt hy.2
  refine (Metric.diam_le_of_forall_dist_le (C := 2 * (ε / 3)) (by positivity)
    fun y hy z hz => ?_).trans_lt (by linarith)
  rw [dist_eq_norm, ← sub_sub_sub_cancel_right y z v]
  linarith [norm_sub_le (y - v) (z - v), hs y hy, hs z hz]

/-- Krzywa z R(D) bliska γ, która różni się od γ wahaniem co najmniej ε (wiersze 698–704). -/
theorem exists_oscillating_refinement {D : Set X} {M ε δ : ℝ} (hM : ∀ v ∈ D, ‖v‖ ≤ M)
    (hε : 0 < ε) (hnd : ∀ v ∈ D, v ∈ closure (convexHull ℝ {u ∈ D | ε ≤ ‖u - v‖}))
    {γ : ℝ → X} (hγ : AffinePieces D 0 1 γ) (hδ : 0 < δ) :
    ∃ η : ℝ → X, AffinePieces D 0 1 η ∧ η 0 = γ 0 ∧ (∀ t ∈ Icc (0 : ℝ) 1, ‖η t - γ t‖ ≤ δ) ∧
      ENNReal.ofReal ε ≤ eVariationOn (fun t => η t - γ t) (Icc 0 1) := by
  have hM0 : 0 ≤ M := by
    obtain ⟨S, hS⟩ := hγ
    obtain ⟨v, hv, -⟩ : ∃ v ∈ D, True := by
      by_contra! hc
      have hr := chain_finset (r := fun _ _ => False) (a := 0) (b := 1) S
        (fun _ _ _ _ _ _ _ h _ => h) (fun s t hs hst ht hu => by
          obtain ⟨v, hv, -⟩ := hS s t hs hst ht hu
          exact hc v hv) 0 1 le_rfl one_pos le_rfl
      exact hr
    exact (norm_nonneg v).trans (hM v hv)
  let r : ℝ → ℝ → Prop := fun s t => ∀ x : X, ‖x - γ s‖ ≤ δ / 2 * s → ∃ η : ℝ → X,
    AffinePieces D s t η ∧ η s = x ∧ (∀ u ∈ Icc s t, ‖η u - γ u‖ ≤ δ) ∧
    ‖η t - γ t‖ ≤ δ / 2 * t ∧
    ENNReal.ofReal (ε * (t - s)) ≤ eVariationOn (fun t => η t - γ t) (Icc s t)
  have htrans : ∀ s t u : ℝ, 0 ≤ s → s < t → t < u → u ≤ 1 → r s t → r t u → r s u := by
    intro s t u _ hst htu _ h1 h2 x hx
    obtain ⟨η₁, hp1, hs1, hc1, he1, hv1⟩ := h1 x hx
    obtain ⟨η₂, hp2, hs2, hc2, he2, hv2⟩ := h2 (η₁ t) he1
    obtain ⟨η, hη1, hη2⟩ := exists_glue (b := t) hs2.symm s u
    refine ⟨η, (hp1.congr hη1).append (hp2.congr hη2), ?_, ?_, ?_, ?_⟩
    · rw [hη1 ⟨le_rfl, hst.le⟩, hs1]
    · intro w hw
      rcases le_total w t with h | h
      · rw [hη1 ⟨hw.1, h⟩]
        exact hc1 w ⟨hw.1, h⟩
      · rw [hη2 ⟨h, hw.2⟩]
        exact hc2 w ⟨h, hw.2⟩
    · rw [hη2 ⟨htu.le, le_rfl⟩]
      exact he2
    · have h3 := eVariationOn.Icc_add_Icc (fun t => η t - γ t) (s := univ) hst.le htu.le
        (mem_univ t)
      rw [univ_inter, univ_inter, univ_inter] at h3
      rw [← h3]
      calc _ = ENNReal.ofReal (ε * (t - s)) + ENNReal.ofReal (ε * (u - t)) := by
            rw [← ENNReal.ofReal_add (mul_nonneg hε.le (by linarith))
              (mul_nonneg hε.le (by linarith))]
            congr 1
            ring
        _ ≤ _ := by
          refine add_le_add ?_ ?_
          · rw [eVariationOn.congr (f := fun t => η t - γ t) (g := fun t => η₁ t - γ t)
              fun w hw => by simp only [hη1 hw]]
            exact hv1
          · rw [eVariationOn.congr (f := fun t => η t - γ t) (g := fun t => η₂ t - γ t)
              fun w hw => by simp only [hη2 hw]]
            exact hv2
  obtain ⟨S, hS⟩ := hγ
  have hmain : r 0 1 := by
    refine chain_finset S htrans (fun s t hs hst ht hu => ?_) 0 1 le_rfl one_pos le_rfl
    refine chain_small (θ := δ / (4 * M + 1)) (by positivity)
      (fun s' t' u' h1 h2 h3 h4 => htrans s' t' u' (hs.trans h1) h2 h3 (h4.trans ht))
      (fun a b ha hab hb hsmall => ?_) s t le_rfl hst le_rfl
    intro x hx
    obtain ⟨v, hv, hline⟩ := hS a b (hs.trans ha) hab (hb.trans ht)
      fun u huS hm => hu u huS ⟨ha.trans_lt hm.1, hm.2.trans_le hb⟩
    obtain ⟨q, hq, hvq⟩ := Metric.mem_closure_iff.mp (hnd v hv) (δ / 2) (half_pos hδ)
    obtain ⟨η, hp, hηa, hηb⟩ := exists_affinePieces_of_mem_convexHull hq a b hab x
    have hba : 0 < b - a := sub_pos.mpr hab
    have hpD : AffinePieces D a b η := hp.mono fun u hu => hu.1
    have hlen : 2 * M * (b - a) ≤ δ / 2 := by
      have h1 : (b - a) * (4 * M + 1) ≤ δ := (le_div_iff₀ (by positivity)).mp hsmall
      nlinarith
    refine ⟨η, hpD, hηa, fun u hu => ?_, ?_, ?_⟩
    · have h1 := hpD.norm_sub_le hM le_rfl hu.1 hu.2
      have h2 : ‖γ u - γ a‖ ≤ M * (u - a) := by
        rw [hline u hu, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr hu.1), mul_comm]
        exact mul_le_mul_of_nonneg_right (hM v hv) (sub_nonneg.mpr hu.1)
      have h3 : M * (u - a) ≤ M * (b - a) :=
        mul_le_mul_of_nonneg_left (by linarith [hu.2]) hM0
      have h4 : δ / 2 * a ≤ δ / 2 := mul_le_of_le_one_right (by positivity) (by linarith)
      calc ‖η u - γ u‖ = ‖(η u - η a) - (γ u - γ a) + (x - γ a)‖ := by
            rw [hηa]
            congr 1
            abel
        _ ≤ ‖η u - η a‖ + ‖γ u - γ a‖ + ‖x - γ a‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ δ := by linarith
    · rw [hηb, hline b ⟨hab.le, le_rfl⟩]
      have h1 : x + (b - a) • q - (γ a + (b - a) • v) = (x - γ a) + (b - a) • (q - v) := by
        module
      rw [h1]
      have h2 : ‖(b - a) • (q - v)‖ ≤ (b - a) * (δ / 2) := by
        rw [norm_smul, Real.norm_of_nonneg hba.le]
        refine mul_le_mul_of_nonneg_left ?_ hba.le
        rw [← dist_eq_norm, dist_comm]
        exact hvq.le
      calc _ ≤ δ / 2 * a + (b - a) * (δ / 2) := norm_add_le_of_le hx h2
        _ = _ := by ring
    · obtain ⟨S', hS'⟩ := hp
      refine le_eVariationOn_of_pieces hε.le S' (fun c d hc hcd hd hu' => ?_) hab
      obtain ⟨w, ⟨-, hw⟩, hl⟩ := hS' c d hc hcd hd hu'
      have h1 : γ d - γ c = (d - c) • v := by
        rw [hline d ⟨hc.trans hcd.le, hd⟩, hline c ⟨hc, hcd.le.trans hd⟩]
        module
      have h2 : η d - γ d - (η c - γ c) = (d - c) • (w - v) := by
        rw [sub_sub_sub_comm, h1, hl d ⟨hcd.le, le_rfl⟩, add_sub_cancel_left, smul_sub]
      rw [h2, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hcd.le), mul_comm]
      exact mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hcd.le)
  obtain ⟨η, h1, h2, h3, -, h4⟩ := hmain (γ 0) (by simp)
  rw [sub_zero, mul_one] at h4
  exact ⟨η, h1, h2, h3, h4⟩

/-- Lemat 5.1, kierunek ze stabilności do dentowalności (wiersze 698–705). -/
theorem not_stable_slopeFamily {D : Set X} (hb : Bornology.IsBounded D) (h : ¬ Dentable D) :
    ¬ StableInVariation (slopeFamily D) := by
  intro hst
  obtain ⟨ε, hε, hnd⟩ := exists_nondentable h
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  obtain ⟨U, hU, ⟨γ, hγ, hγU⟩, hsmall⟩ := hst ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU γ hγU
  obtain ⟨η, hp, h0, hc, hv⟩ := exists_oscillating_refinement hM hε hnd hγ.2 (half_pos hδ)
  have hcont : ContinuousOn η (Icc 0 1) :=
    (hp.lipschitzOnWith (M := M.toNNReal)
      fun v hv => (hM v hv).trans (Real.le_coe_toNNReal M)).continuousOn
  have hmem : unitCurve η hcont ∈ slopeFamily D := by
    refine ⟨?_, hp.congr (extendUnitCurve_unitCurve hcont)⟩
    change η 0 = 0
    rw [h0, extendUnitCurve_apply _ ⟨le_rfl, zero_le_one⟩]
    exact hγ.1
  have hnear : unitCurve η hcont ∈ U := by
    refine hball (((ContinuousMap.dist_le (half_pos hδ).le).mpr fun t => ?_).trans_lt
      (half_lt_self hδ))
    have h1 := hc t t.2
    rw [extendUnitCurve_apply _ t.2] at h1
    rw [dist_eq_norm]
    exact h1
  have h1 := hsmall γ ⟨hγ, hγU⟩ _ ⟨hmem, hnear⟩
  rw [curveVariation_unitCurve_sub] at h1
  exact h1.not_ge hv

/-- Lemat 5.1, kierunek z dentowalności do stabilności (wiersze 687–696). -/
theorem stable_slopeFamily {D : Set X} (hne : D.Nonempty) (hb : Bornology.IsBounded D)
    (h : Dentable D) : StableInVariation (slopeFamily D) := by
  intro ε hε
  obtain ⟨_, ⟨⟨p, hp⟩, f, α, rfl⟩, hdiam⟩ := h (ε / 8) (by positivity)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ v ∈ D, ∀ w ∈ D, ‖v - w‖ ≤ M := by
    refine ⟨Metric.diam D, fun v hv w hw => ?_⟩
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hb hv hw
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM p hp.1 p hp.1)
  have hfb : BddAbove (f '' D) := (f.lipschitzWith.isBounded_image hb).bddAbove
  let β := sSup (f '' D)
  have hβ (v : X) (hv : v ∈ D) : f v ≤ β := le_csSup hfb (mem_image_of_mem f hv)
  have hρ : 0 < β - α := by linarith [hβ p hp.1, hp.2]
  have hb' : Bornology.IsBounded {x ∈ D | α < f x} := hb.subset fun _ hx => hx.1
  -- oszacowanie ‖v − p‖ ≤ ε/8 + (1 − h(v))M
  have hest (v : X) (hv : v ∈ D) :
      ‖v - p‖ ≤ ε / 8 + M / (β - α) * (β - f v) := by
    have hk : 0 ≤ M / (β - α) := div_nonneg hM0 hρ.le
    by_cases hva : α < f v
    · have h1 : ‖v - p‖ ≤ ε / 8 := by
        rw [← dist_eq_norm]
        exact (Metric.dist_le_diam_of_mem hb' ⟨hv, hva⟩ hp).trans hdiam.le
      nlinarith [mul_nonneg hk (sub_nonneg.mpr (hβ v hv))]
    · have h1 : M ≤ M / (β - α) * (β - f v) := by
        calc M = M / (β - α) * (β - α) := (div_mul_cancel₀ M hρ.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hk
      linarith [hM v hv p hp.1]
  let k := M / (β - α)
  have hk : 0 ≤ k := div_nonneg hM0 hρ.le
  let Φ : C(I, X) → ℝ → ℝ := fun γ t => (ε / 8 + k * β) * t - k * f (extendUnitCurve γ t)
  have hΦ (γ : C(I, X)) (hγ : γ ∈ slopeFamily D) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
      (ht : t ≤ 1) : ‖(extendUnitCurve γ t - extendUnitCurve γ s) - (t - s) • p‖ ≤
        Φ γ t - Φ γ s := by
    rcases hst.eq_or_lt with rfl | hst
    · simp
    obtain ⟨S, hS⟩ := hγ.2
    refine chain_finset (r := fun s t =>
      ‖(extendUnitCurve γ t - extendUnitCurve γ s) - (t - s) • p‖ ≤ Φ γ t - Φ γ s) S ?_ ?_
      s t hs hst ht
    · intro s t u _ _ _ _ h1 h2
      calc _ = ‖((extendUnitCurve γ u - extendUnitCurve γ t) - (u - t) • p) +
            ((extendUnitCurve γ t - extendUnitCurve γ s) - (t - s) • p)‖ := by
            congr 1
            module
        _ ≤ (Φ γ u - Φ γ t) + (Φ γ t - Φ γ s) := norm_add_le_of_le h2 h1
        _ = _ := by ring
    · intro s t hs hst ht hu
      obtain ⟨v, hv, hl⟩ := hS s t hs hst ht hu
      have h1 : extendUnitCurve γ t = extendUnitCurve γ s + (t - s) • v := hl t ⟨hst.le, le_rfl⟩
      have h2 : Φ γ t - Φ γ s = (t - s) * (ε / 8 + k * (β - f v)) := by
        change (ε / 8 + k * β) * t - k * f (extendUnitCurve γ t) -
          ((ε / 8 + k * β) * s - k * f (extendUnitCurve γ s)) = _
        rw [h1, map_add, map_smul, smul_eq_mul]
        ring
      rw [h2, h1, add_sub_cancel_left, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr hst.le)]
      exact mul_le_mul_of_nonneg_left (hest v hv) (sub_nonneg.mpr hst.le)
  let U : Set C(I, X) := {γ | k * (β - f (γ 1)) < ε / 8}
  have hU : IsOpen U := by
    refine isOpen_lt ?_ continuous_const
    exact continuous_const.mul (continuous_const.sub
      (f.continuous.comp (continuous_eval_const (1 : I))))
  refine ⟨U, hU, ?_, fun γ hγ η hη => ?_⟩
  · obtain ⟨_, ⟨v, hv, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hne.image f)
      (show β - ε / (8 * (k + 1)) < β by linarith [show 0 < ε / (8 * (k + 1)) by positivity])
    have hc : ContinuousOn (fun t : ℝ => (0 : X) + (t - 0) • v) (Icc 0 1) := by fun_prop
    refine ⟨unitCurve _ hc, ⟨?_, (affinePieces_line hv 0 0).congr
      (extendUnitCurve_unitCurve hc)⟩, ?_⟩
    · change (0 : X) + ((0 : ℝ) - 0) • v = 0
      simp
    · change k * (β - f ((0 : X) + ((1 : ℝ) - 0) • v)) < ε / 8
      rw [zero_add, sub_zero, one_smul]
      have h1 : β - f v < ε / (8 * (k + 1)) := by linarith
      calc k * (β - f v) ≤ k * (ε / (8 * (k + 1))) := mul_le_mul_of_nonneg_left h1.le hk
        _ < (k + 1) * (ε / (8 * (k + 1))) :=
            mul_lt_mul_of_pos_right (lt_add_one k) (by positivity)
        _ = ε / 8 := by field_simp
  · have hend (γ : C(I, X)) (hγ : γ ∈ slopeFamily D ∩ U) : Φ γ 1 - Φ γ 0 < ε / 4 := by
      have h0 : extendUnitCurve γ 0 = 0 := by
        rw [extendUnitCurve_apply _ ⟨le_rfl, zero_le_one⟩]
        exact hγ.1.1
      have h1 : extendUnitCurve γ 1 = γ 1 := extendUnitCurve_apply _ ⟨zero_le_one, le_rfl⟩
      have h2 : k * (β - f (γ 1)) < ε / 8 := hγ.2
      change (ε / 8 + k * β) * 1 - k * f (extendUnitCurve γ 1) -
        ((ε / 8 + k * β) * 0 - k * f (extendUnitCurve γ 0)) < ε / 4
      rw [h0, h1, map_zero]
      linarith
    rw [curveVariation_eq]
    refine (eVariationOn_le_of_control (Φ := fun t => Φ η t + Φ γ t) zero_le_one
      fun s t hs hst ht => ?_).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_)
    · have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs, hst.trans ht⟩
      have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hst, ht⟩
      have he (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : extendUnitCurve (η - γ) r =
          extendUnitCurve η r - extendUnitCurve γ r := by
        rw [extendUnitCurve_apply _ hr, extendUnitCurve_apply _ hr, extendUnitCurve_apply _ hr]
        rfl
      rw [he t ht1, he s hs1]
      calc _ = ‖((extendUnitCurve η t - extendUnitCurve η s) - (t - s) • p) -
            ((extendUnitCurve γ t - extendUnitCurve γ s) - (t - s) • p)‖ := by
            congr 1
            abel
        _ ≤ (Φ η t - Φ η s) + (Φ γ t - Φ γ s) :=
            (norm_sub_le _ _).trans (add_le_add (hΦ η hη.1 s t hs hst ht)
              (hΦ γ hγ.1 s t hs hst ht))
        _ = _ := by ring
    · have h1 := hend η hη
      have h2 := hend γ hγ
      change Φ η 1 + Φ γ 1 - (Φ η 0 + Φ γ 0) < ε
      linarith

/-- Lemat 5.1: niepusty ograniczony zbiór D jest dentowalny wtedy i tylko wtedy, gdy rodzina
R(D) jest stabilna w wahaniu. -/
theorem dentable_iff_stable_slopeFamily {D : Set X} (hne : D.Nonempty)
    (hb : Bornology.IsBounded D) : Dentable D ↔ StableInVariation (slopeFamily D) :=
  ⟨stable_slopeFamily hne hb, fun h => by_contra fun hD => not_stable_slopeFamily hb hD h⟩

/-- Wiersz 707: X ma RNP wtedy i tylko wtedy, gdy R(D) jest stabilna w wahaniu dla każdego
niepustego ograniczonego D. -/
theorem rnp_iff_stable_slopeFamily [CompleteSpace X] : HasRNP X ↔
    ∀ D : Set X, D.Nonempty → Bornology.IsBounded D → StableInVariation (slopeFamily D) := by
  rw [rnp_iff_small_slices]
  exact forall_congr' fun D => forall_congr' fun hne => forall_congr' fun hb =>
    dentable_iff_stable_slopeFamily hne hb

end Publication9.Revision20261222
