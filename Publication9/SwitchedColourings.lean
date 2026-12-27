module

public import Publication9.Colourings

/-! Switched colourings and individual response curves, before taking weak
ultrafilter limits. Main.tex def:response and the input to eq:response-curve. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
local infixr:25 " →ₛ " => MeasureTheory.SimpleFunc

namespace Publication9
variable {X : Type} [NormedAddCommGroup X]

theorem simpleColourL1_congr (f g : ℝ →ₛ X) (h : f =ᵐ[colouringMeasure] g) :
    simpleColourL1 f = simpleColourL1 g :=
  (Integrable.toL1_eq_toL1_iff f g _ _).mpr h

/-- Use f on (0,t] and g on the rest of the colouring interval. -/
def switchSimple (t : ℝ) (f g : ℝ →ₛ X) : ℝ →ₛ X :=
  SimpleFunc.piecewise (Ioc 0 t) measurableSet_Ioc f g

omit [NormedAddCommGroup X] in
theorem switchSimple_step (t : ℝ) {f g : ℝ →ₛ X}
    (hf : IntervalStep f) (hg : IntervalStep g) : IntervalStep (switchSimple t f g) :=
  .paste 0 t hf hg

omit [NormedAddCommGroup X] in
theorem switchSimple_mem (t : ℝ) {K : Set X} (f g : ℝ →ₛ X)
    (hf : ∀ s, f s ∈ K) (hg : ∀ s, g s ∈ K) : ∀ s, switchSimple t f g s ∈ K := by
  intro s
  by_cases hs : s ∈ Ioc 0 t <;> simp [switchSimple, SimpleFunc.piecewise_apply, hs, hf s, hg s]

/-- The difference between two switches is supported exactly between their times. -/
theorem switchSimple_norm_sub {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u)
    (f g : ℝ →ₛ X) (s : ℝ) :
    ‖switchSimple t f g s - switchSimple u f g s‖ =
      (Ioc t u).indicator (fun s => ‖f s - g s‖) s := by
  by_cases hst : s ∈ Ioc 0 t
  · have hsu : s ∈ Ioc 0 u := ⟨hst.1, hst.2.trans htu⟩
    have hn : s ∉ Ioc t u := fun h => (not_lt_of_ge hst.2) h.1
    simp [switchSimple, SimpleFunc.piecewise_apply, hst, hsu, Set.indicator_of_notMem hn]
  · by_cases hsu : s ∈ Ioc 0 u
    · have hcell : s ∈ Ioc t u := ⟨lt_of_not_ge (fun h => hst ⟨hsu.1, h⟩), hsu.2⟩
      simp [switchSimple, SimpleFunc.piecewise_apply, hst, hsu,
        Set.indicator_of_mem hcell, norm_sub_rev]
    · have hn : s ∉ Ioc t u := fun h => hsu ⟨ht.trans_lt h.1, h.2⟩
      simp [switchSimple, SimpleFunc.piecewise_apply, hst, hsu, Set.indicator_of_notMem hn]

theorem switchSimple_dist_eq_integral {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (htu : t ≤ u) (f g : ℝ →ₛ X) :
    dist (simpleColourL1 (switchSimple t f g)) (simpleColourL1 (switchSimple u f g)) =
      ∫ s in Ioc t u, ‖f s - g s‖ := by
  rw [simpleColourL1_dist]
  simp_rw [switchSimple_norm_sub ht.1 htu]
  rw [integral_indicator measurableSet_Ioc]
  change (∫ s, ‖f s - g s‖ ∂(volume.restrict (Ioc (0 : ℝ) 1)).restrict (Ioc t u)) = _
  rw [Measure.restrict_restrict_of_subset (Ioc_subset_Ioc ht.1 hu.2)]

namespace Colouring
variable {K : Set X}

/-- Switched colourings remain in the interval-step L¹ subspace. -/
def switch (t : ℝ) (F G : Colouring K) : Colouring K :=
  ofSimple (switchSimple t (rep F) (rep G)) (switchSimple_step t (rep_step F) (rep_step G))
    (switchSimple_mem t _ _ (rep_mem F) (rep_mem G))

@[simp] theorem switch_zero (F G : Colouring K) : switch 0 F G = G := by
  apply Subtype.ext
  change simpleColourL1 (switchSimple 0 (rep F) (rep G)) = G.val
  have heq : switchSimple 0 (rep F) (rep G) = rep G := by
    ext s
    simp [switchSimple]
  rw [heq, rep_L1]

@[simp] theorem switch_one (F G : Colouring K) : switch 1 F G = F := by
  apply Subtype.ext
  rw [← rep_L1 F]
  apply simpleColourL1_congr
  have hmem : ∀ᵐ s ∂colouringMeasure, s ∈ Ioc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [hmem] with s hs
  simp [switchSimple, SimpleFunc.piecewise_apply, hs]

theorem switch_dist_eq_integral (F G : Colouring K) {t u : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    dist (switch t F G) (switch u F G) =
      ∫ s in Ioc (min t u) (max t u), ‖rep F s - rep G s‖ := by
  rcases le_total t u with htu | hut
  · rw [min_eq_left htu, max_eq_right htu]
    exact switchSimple_dist_eq_integral ht hu htu _ _
  · rw [dist_comm, min_eq_right hut, max_eq_left hut]
    exact switchSimple_dist_eq_integral hu ht hut _ _

/-- A common bound on the colour distances controls the speed of switching. -/
theorem switch_dist_le (F G : Colouring K) (M : ℝ≥0)
    (hM : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ (M : ℝ)) {t u : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    dist (switch t F G) (switch u F G) ≤ (M : ℝ) * dist t u := by
  rw [switch_dist_eq_integral F G ht hu]
  have hsub : min t u ≤ max t u := min_le_max
  calc
    _ ≤ ∫ _ in Ioc (min t u) (max t u), (M : ℝ) := by
      apply integral_mono
      · exact (((rep F).integrable_of_isFiniteMeasure
          (μ := volume.restrict (Ioc (min t u) (max t u)))).sub
            (rep G).integrable_of_isFiniteMeasure).norm
      · exact integrable_const _
      · intro s
        exact hM _ (rep_mem F s) _ (rep_mem G s)
    _ = _ := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hsub), smul_eq_mul]
      rw [max_sub_min_eq_abs, Real.dist_eq, abs_sub_comm u t, mul_comm]

theorem switch_lipschitzOn (F G : Colouring K) (M : ℝ≥0)
    (hM : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ (M : ℝ)) :
    LipschitzOnWith M (fun t => switch t F G) (Icc (0 : ℝ) 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  exact fun t ht u hu => switch_dist_le F G M hM ht hu

theorem switch_lipschitzOn_diam_one (hd : Metric.diam K = 1) (F G : Colouring K) :
    LipschitzOnWith 1 (fun t => switch t F G) (Icc (0 : ℝ) 1) := by
  have hb : Bornology.IsBounded K := by
    by_contra hb
    have hzero := Metric.diam_eq_zero_of_unbounded hb
    rw [hd] at hzero
    norm_num at hzero
  apply switch_lipschitzOn F G 1
  intro x hx y hy
  simpa only [NNReal.coe_one, ← dist_eq_norm, ← hd] using Metric.dist_le_diam_of_mem hb hx hy

end Colouring

namespace ColourResponse
variable {K : Set X}

/-- One response curve, before weak ultrafilter limits are taken. -/
def curve (R : ColourResponse K) (F G : Colouring K) (t : ℝ) : X :=
  (R.toFun (Colouring.switch t F G)).val

theorem curve_mem (R : ColourResponse K) (F G : Colouring K) (t : ℝ) : R.curve F G t ∈ K :=
  (R.toFun (Colouring.switch t F G)).property

@[simp] theorem curve_zero (R : ColourResponse K) (F G : Colouring K) :
    R.curve F G 0 = (R.toFun G).val := by simp [curve]

@[simp] theorem curve_one (R : ColourResponse K) (F G : Colouring K) :
    R.curve F G 1 = (R.toFun F).val := by simp [curve]

theorem curve_lipschitzOn (R : ColourResponse K) (F G : Colouring K) (M : ℝ≥0)
    (hM : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ (M : ℝ)) :
    LipschitzOnWith M (R.curve F G) (Icc (0 : ℝ) 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro t ht u hu
  have h := R.nonexpansive.dist_le_mul (Colouring.switch t F G) (Colouring.switch u F G)
  simp only [NNReal.coe_one, one_mul, Subtype.dist_eq] at h
  exact h.trans (Colouring.switch_dist_le F G M hM ht hu)

theorem curve_lipschitzOn_diam_one (R : ColourResponse K) (hd : Metric.diam K = 1)
    (F G : Colouring K) : LipschitzOnWith 1 (R.curve F G) (Icc (0 : ℝ) 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro t ht u hu
  have hR := R.nonexpansive.dist_le_mul (Colouring.switch t F G) (Colouring.switch u F G)
  have hs := (Colouring.switch_lipschitzOn_diam_one hd F G).dist_le_mul t ht u hu
  simp only [NNReal.coe_one, one_mul, Subtype.dist_eq] at hR hs ⊢
  exact hR.trans hs

end ColourResponse
end Publication9
