module

public import Publication9.Revision20261222.ConvexCurvesRNP
public import Publication9.Revision20261222.DampedLoops

/-! Propozycja 5.2 (Main-2026-12-27.tex, wiersze 714–803): cztery równoważne warunki dla
niepustego domkniętego wypukłego C, także nieograniczonego, oraz pętle z dowolnym punktem
bazowym p ∈ C, gdy V(C) nie ma RNP. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal unitInterval
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pętla 1-lipschitzowska w C oparta w p. -/
structure UnitLoop (C : Set X) (p : X) (γ : C(I, X)) : Prop where
  lipschitz : LipschitzWith 1 γ
  mem : ∀ t, γ t ∈ C
  left : γ 0 = p
  right : γ 1 = p

/-- Brak pochodnej w każdym punkcie [0,1], z pochodnymi jednostronnymi na końcach. -/
def NowhereDifferentiable (γ : C(I, X)) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ¬ DifferentiableWithinAt ℝ (extendUnitCurve γ) (Icc 0 1) t

/-- Krzywa kawałkami afiniczna, o skończonej liczbie kawałków. -/
def PiecewiseAffine (γ : C(I, X)) : Prop := AffinePieces univ 0 1 (extendUnitCurve γ)

omit [NormedSpace ℝ X] in
theorem lipschitzWith_unitCurve {η : ℝ → X} {M : ℝ≥0} (h : LipschitzOnWith M η (Icc 0 1)) :
    LipschitzWith M (unitCurve η h.continuousOn) :=
  (lipschitz_restrict_unit_iff η M).mpr h

variable {K D C : Set X} {ε : ℝ} {p b : X}

/-- W zbiorze K jest punkt różny od p. -/
theorem SlopeData.exists_ne (h : SlopeData K D ε) (hK : K.Nonempty) (p : X) :
    ∃ b ∈ K, b ≠ p := by
  obtain ⟨y, hy⟩ := hK
  obtain ⟨q, hqD, hq⟩ : {q ∈ D | ε < ‖q - 0‖}.Nonempty :=
    convexHull_nonempty_iff.mp ⟨0, h.split 0 h.zero_mem⟩
  obtain ⟨θ₀, h0, hm⟩ := h.move y hy q (Submodule.subset_span hqD)
  by_cases hyp : y = p
  · refine ⟨y + θ₀ • q, hm θ₀ ⟨h0.le, le_rfl⟩, fun he => ?_⟩
    rw [hyp, add_eq_left, smul_eq_zero] at he
    rcases he with he | he
    · exact h0.ne' he
    · rw [he, sub_zero, norm_zero] at hq
      exact hq.not_gt h.pos
  · exact ⟨y, hy, hyp⟩

/-- Krok 5: nigdzie nieróżniczkowalna pętla oparta w dowolnym p ∈ C. -/
theorem SlopeData.exists_nowhere_differentiable_loop [CompleteSpace X] (h : SlopeData K D ε)
    (hcl : IsClosed C) (hC : Convex ℝ C) (hKC : K ⊆ C) (hK : K.Nonempty) (hp : p ∈ C) :
    ∃ γ : C(I, X), UnitLoop C p γ ∧ NowhereDifferentiable γ := by
  obtain ⟨b, hb, hbp⟩ := h.exists_ne hK p
  obtain ⟨Γ, hL, hmem, h0, h1, hnd⟩ := h.exists_nowhere_differentiable hb
  have hΓC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Γ t ∈ C := closure_minimal hKC hcl (hmem t ht)
  let B := 1 + ‖b - p‖
  let α := (4 * B + 1)⁻¹
  have hB0 : 0 < B := by positivity
  have hα : 0 < α := by positivity
  have hB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖Γ t - p‖ ≤ B := by
    have h2 := hL.dist_le_mul t ht 0 ⟨le_rfl, zero_le_one⟩
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq, sub_zero, abs_of_nonneg ht.1, h0] at h2
    calc ‖Γ t - p‖ = ‖(Γ t - b) + (b - p)‖ := by rw [sub_add_sub_cancel]
      _ ≤ 1 + ‖b - p‖ := norm_add_le_of_le (h2.trans ht.2) le_rfl
  have hα1 : α * (4 * B + 1) ≤ 1 := (inv_mul_cancel₀ (by positivity)).le
  have hlip := lipschitzOnWith_dampedLoop hα.le hB hα1 hL
  have hend (t : I) (ht : (t : ℝ) * (1 - t) = 0) : dampedLoop p α Γ t = p := by
    rw [dampedLoop, ht, oscFactor, zero_mul, mul_zero, zero_smul, add_zero]
  refine ⟨unitCurve _ hlip.continuousOn, ⟨lipschitzWith_unitCurve hlip, fun t => ?_,
    hend 0 (by simp), hend 1 (by simp)⟩, fun t ht hd => ?_⟩
  · refine hC.add_smul_sub_mem hp (hΓC t t.2) ⟨mul_nonneg hα.le (oscFactor_nonneg ?_), ?_⟩
    · exact mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)
    · have h2 : oscFactor ((t : ℝ) * (1 - t)) ≤ 1 := by
        refine (oscFactor_le (mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2))).trans ?_
        nlinarith [sq_nonneg (2 * (t : ℝ) - 1)]
      calc α * oscFactor ((t : ℝ) * (1 - t)) ≤ α * (4 * B + 1) :=
            mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hα.le
        _ ≤ 1 := hα1
  · exact not_differentiable_dampedLoop hα hL.continuousOn (by rwa [h0]) (by rwa [h1]) hnd t ht
      (hd.congr (fun u hu => (extendUnitCurve_unitCurve _ hu).symm)
        (extendUnitCurve_unitCurve _ ht).symm)

/-! ### Niestabilna rodzina pętli opartych w p -/

/-- Rodzina 𝓛 z wiersza 763: pętle kawałkami afiniczne w K oparte w b, o nachyleniach z D. -/
def loopFamily (K D : Set X) (b : X) : Set C(I, X) :=
  {γ | AffinePieces D 0 1 (extendUnitCurve γ) ∧ γ 0 = b ∧ γ 1 = b ∧ ∀ t, γ t ∈ K}

theorem SlopeData.const_mem_loopFamily (h : SlopeData K D ε) (hb : b ∈ K) :
    ContinuousMap.const I b ∈ loopFamily K D b :=
  ⟨(affinePieces_line h.zero_mem b 0).congr fun t _ => by simp [extendUnitCurve], rfl, rfl,
    fun _ => hb⟩

/-- Rodzina 𝓛 zawiera dowolnie blisko γ pętlę η z Var(η − γ) ≥ ε (wiersze 766–777). -/
theorem SlopeData.exists_oscillating_loop (h : SlopeData K D ε) {γ : C(I, X)}
    (hγ : γ ∈ loopFamily K D b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η ∈ loopFamily K D b, dist η γ ≤ δ ∧ ENNReal.ofReal ε ≤ curveVariation (η - γ) := by
  obtain ⟨hp, h0, h1, hK⟩ := hγ
  obtain ⟨η, N', hη⟩ := h.exists_refinement hp (fun t _ => hK _) ∅ hδ
  have hc : ContinuousOn η (Icc 0 1) := (hη.pieces.lipschitzOnWith (M := 1) h.norm_le).continuousOn
  refine ⟨unitCurve η hc, ⟨hη.pieces.congr (extendUnitCurve_unitCurve hc), ?_, ?_,
    fun t => hη.mem t t.2⟩, (ContinuousMap.dist_le hδ.le).mpr fun t => ?_, ?_⟩
  · change η 0 = b
    rw [hη.left, extendUnitCurve_apply _ ⟨le_rfl, zero_le_one⟩]
    exact h0
  · change η 1 = b
    rw [hη.right, extendUnitCurve_apply _ ⟨zero_le_one, le_rfl⟩]
    exact h1
  · have h2 := hη.near t t.2
    rw [extendUnitCurve_apply _ t.2] at h2
    rw [dist_eq_norm]
    exact h2
  · rw [curveVariation_unitCurve_sub]
    simpa using hη.variation

theorem eVariationOn_const_smul {ι : Type} [LinearOrder ι] (c : ℝ) (g : ι → X) (s : Set ι) :
    eVariationOn (fun t => c • g t) s = (‖c‖₊ : ℝ≥0∞) * eVariationOn g s := by
  simp only [eVariationOn, edist_smul₀, ENNReal.smul_def, smul_eq_mul, ← Finset.mul_sum,
    ENNReal.mul_iSup]

omit [NormedSpace ℝ X] in
theorem continuous_extendUnitCurve (γ : C(I, X)) : Continuous (extendUnitCurve γ) :=
  γ.continuous.comp continuous_projIcc

/-- Odcinek od p do b na [0,1/3], pętla γ na [1/3,2/3] i powrót na [2/3,1], po jednokładności
o środku p i skali c (wiersze 790–793). -/
def basedLoop (p b : X) (c : ℝ) (γ : C(I, X)) : C(I, X) where
  toFun t := p + c • (extendUnitCurve γ (3 * t - 1) - p +
    (max (1 - 3 * (t : ℝ)) 0 + max (3 * (t : ℝ) - 2) 0) • (p - b))
  continuous_toFun := by
    have h := (continuous_extendUnitCurve γ).comp
      (show Continuous fun t : I => 3 * (t : ℝ) - 1 by fun_prop)
    have h2 : Continuous fun t : I => max (1 - 3 * (t : ℝ)) 0 + max (3 * (t : ℝ) - 2) 0 := by
      fun_prop
    exact continuous_const.add (((h.sub continuous_const).add
      (h2.smul continuous_const)).const_smul c)

variable {c : ℝ} {γ η : C(I, X)}

omit [NormedSpace ℝ X] in
theorem extendUnitCurve_of_le (γ : C(I, X)) {t : ℝ} (ht : t ≤ 0) : extendUnitCurve γ t = γ 0 :=
  congrArg γ (projIcc_of_le_left _ ht)

omit [NormedSpace ℝ X] in
theorem extendUnitCurve_of_ge (γ : C(I, X)) {t : ℝ} (ht : 1 ≤ t) : extendUnitCurve γ t = γ 1 :=
  congrArg γ (projIcc_of_right_le _ ht)

theorem basedLoop_first (h0 : γ 0 = b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : t ≤ 1 / 3) :
    extendUnitCurve (basedLoop p b c γ) t = p + (t - 0) • ((3 * c) • (b - p)) := by
  rw [extendUnitCurve_apply _ ht]
  change p + c • (extendUnitCurve γ (3 * t - 1) - p +
    (max (1 - 3 * t) 0 + max (3 * t - 2) 0) • (p - b)) = _
  rw [extendUnitCurve_of_le γ (by linarith), h0, max_eq_left (by linarith),
    max_eq_right (by linarith)]
  module

theorem basedLoop_middle {t : ℝ} (h1 : 1 / 3 ≤ t) (h2 : t ≤ 2 / 3) :
    extendUnitCurve (basedLoop p b c γ) t = p + c • (extendUnitCurve γ (3 * t - 1) - p) := by
  rw [extendUnitCurve_apply _ ⟨by linarith, by linarith⟩]
  change p + c • (extendUnitCurve γ (3 * t - 1) - p +
    (max (1 - 3 * t) 0 + max (3 * t - 2) 0) • (p - b)) = _
  rw [max_eq_right (by linarith), max_eq_right (by linarith), add_zero, zero_smul, add_zero]

theorem basedLoop_last (h1 : γ 1 = b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : 2 / 3 ≤ t) :
    extendUnitCurve (basedLoop p b c γ) t = p + (t - 1) • ((3 * c) • (p - b)) := by
  rw [extendUnitCurve_apply _ ht]
  change p + c • (extendUnitCurve γ (3 * t - 1) - p +
    (max (1 - 3 * t) 0 + max (3 * t - 2) 0) • (p - b)) = _
  rw [extendUnitCurve_of_ge γ (by linarith), h1, max_eq_right (by linarith),
    max_eq_left (by linarith)]
  module

theorem AffinePieces.smul_add {Q : Set X} {γ : ℝ → X} {a b : ℝ} (h : AffinePieces Q a b γ)
    (c : ℝ) (x : X) : AffinePieces univ a b fun t => x + c • γ t := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S, fun s t hs hst ht hu => ?_⟩
  obtain ⟨v, -, hl⟩ := hS s t hs hst ht hu
  refine ⟨c • v, mem_univ _, fun r hr => ?_⟩
  change x + c • γ r = x + c • γ s + _
  rw [hl r hr]
  module

/-- Pętle `basedLoop` są 1-lipschitzowskie, leżą w C i są kawałkami afiniczne. -/
theorem unitLoop_basedLoop (hC : Convex ℝ C) (hp : p ∈ C) (hb : b ∈ C) (hc : 0 ≤ c)
    (hsmall : c * (3 + 6 * ‖p - b‖) ≤ 1) (hγ : LipschitzWith 1 γ) (hγC : ∀ t, γ t ∈ C)
    (h0 : γ 0 = b) (h1 : γ 1 = b) : UnitLoop C p (basedLoop p b c γ) := by
  have hc1 : c ≤ 1 := by nlinarith [norm_nonneg (p - b), mul_nonneg hc (norm_nonneg (p - b))]
  have hv (t : I) : basedLoop p b c γ t = extendUnitCurve (basedLoop p b c γ) t :=
    (extendUnitCurve_apply _ t.2).symm
  refine ⟨LipschitzWith.of_dist_le_mul fun s t => ?_, fun t => ?_, ?_, ?_⟩
  · have h2 : basedLoop p b c γ s - basedLoop p b c γ t =
        c • ((extendUnitCurve γ (3 * s - 1) - extendUnitCurve γ (3 * t - 1)) +
          ((max (1 - 3 * (s : ℝ)) 0 - max (1 - 3 * (t : ℝ)) 0) +
            (max (3 * (s : ℝ) - 2) 0 - max (3 * (t : ℝ) - 2) 0)) • (p - b)) := by
      change p + c • (extendUnitCurve γ (3 * s - 1) - p +
          (max (1 - 3 * (s : ℝ)) 0 + max (3 * (s : ℝ) - 2) 0) • (p - b)) -
        (p + c • (extendUnitCurve γ (3 * t - 1) - p +
          (max (1 - 3 * (t : ℝ)) 0 + max (3 * (t : ℝ) - 2) 0) • (p - b))) = _
      module
    have h3 : ‖extendUnitCurve γ (3 * s - 1) - extendUnitCurve γ (3 * t - 1)‖ ≤
        3 * |(s : ℝ) - t| := by
      have h := (lipschitzWith_extendUnitCurve hγ).dist_le_mul (3 * s - 1) (3 * t - 1)
      rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq, sub_sub_sub_cancel_right,
        ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h
      exact h
    have h4 : |max (1 - 3 * (s : ℝ)) 0 - max (1 - 3 * (t : ℝ)) 0| ≤ 3 * |(s : ℝ) - t| := by
      refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
      rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_sub_comm]
    have h5 : |max (3 * (s : ℝ) - 2) 0 - max (3 * (t : ℝ) - 2) 0| ≤ 3 * |(s : ℝ) - t| := by
      refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
      rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    rw [dist_eq_norm, h2, norm_smul, Real.norm_of_nonneg hc, NNReal.coe_one, one_mul,
      Subtype.dist_eq, Real.dist_eq]
    refine (mul_le_mul_of_nonneg_left (norm_add_le_of_le h3 ?_) hc).trans (b := c *
      (3 * |(s : ℝ) - t| + 6 * |(s : ℝ) - t| * ‖p - b‖)) ?_
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      linarith [abs_add_le (max (1 - 3 * (s : ℝ)) 0 - max (1 - 3 * (t : ℝ)) 0)
        (max (3 * (s : ℝ) - 2) 0 - max (3 * (t : ℝ) - 2) 0)]
    · calc _ = c * (3 + 6 * ‖p - b‖) * |(s : ℝ) - t| := by ring
        _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) hsmall
  · rw [hv]
    rcases le_total (t : ℝ) (1 / 3) with h | h
    · rw [basedLoop_first h0 t.2 h, smul_smul]
      exact hC.add_smul_sub_mem hp hb ⟨by have := t.2.1; positivity, by nlinarith [t.2.1]⟩
    rcases le_total (t : ℝ) (2 / 3) with h' | h'
    · rw [basedLoop_middle h h']
      exact hC.add_smul_sub_mem hp (hγC _) ⟨hc, hc1⟩
    · rw [basedLoop_last h1 t.2 h']
      have h2 : p + ((t : ℝ) - 1) • ((3 * c) • (p - b)) =
          p + ((1 - (t : ℝ)) * (3 * c)) • (b - p) := by module
      rw [h2]
      exact hC.add_smul_sub_mem hp hb
        ⟨mul_nonneg (sub_nonneg.mpr t.2.2) (by positivity), by nlinarith [t.2.2]⟩
  · rw [hv]
    change extendUnitCurve (basedLoop p b c γ) 0 = p
    rw [basedLoop_first h0 ⟨le_rfl, zero_le_one⟩ (by norm_num), sub_zero, zero_smul, add_zero]
  · rw [hv]
    change extendUnitCurve (basedLoop p b c γ) 1 = p
    rw [basedLoop_last h1 ⟨zero_le_one, le_rfl⟩ (by norm_num), sub_self, zero_smul, add_zero]

theorem piecewiseAffine_basedLoop {Q : Set X} (hγ : AffinePieces Q 0 1 (extendUnitCurve γ))
    (h0 : γ 0 = b) (h1 : γ 1 = b) : PiecewiseAffine (basedLoop p b c γ) := by
  have hm := (hγ.scale (a := 1 / 3) (b := 2 / 3) (by norm_num) 0).smul_add (3 * c) (p - c • p)
  refine ((affinePieces_line (mem_univ _) p 0).congr fun t ht =>
      basedLoop_first h0 ⟨ht.1, by linarith [ht.2]⟩ ht.2).append
    ((hm.congr fun t ht => ?_).append
      ((affinePieces_line (mem_univ _) p 1).congr fun t ht =>
        basedLoop_last h1 ⟨by linarith [ht.1], ht.2⟩ ht.1))
  rw [basedLoop_middle ht.1 ht.2]
  have h2 : (t - 1 / 3) / (2 / 3 - 1 / 3 : ℝ) = 3 * t - 1 := by ring
  change _ = p - c • p + (3 * c) • ((0 : X) + (2 / 3 - 1 / 3 : ℝ) •
    extendUnitCurve γ ((t - 1 / 3) / (2 / 3 - 1 / 3 : ℝ)))
  rw [h2]
  module

theorem basedLoop_sub (p b : X) (c : ℝ) (γ η : C(I, X)) (t : I) :
    (basedLoop p b c η - basedLoop p b c γ) t =
      c • (η - γ) (projIcc 0 1 zero_le_one (3 * (t : ℝ) - 1)) := by
  change p + c • (extendUnitCurve η (3 * t - 1) - p +
      (max (1 - 3 * (t : ℝ)) 0 + max (3 * (t : ℝ) - 2) 0) • (p - b)) -
    (p + c • (extendUnitCurve γ (3 * t - 1) - p +
      (max (1 - 3 * (t : ℝ)) 0 + max (3 * (t : ℝ) - 2) 0) • (p - b))) =
    c • (extendUnitCurve η (3 * t - 1) - extendUnitCurve γ (3 * t - 1))
  module

theorem curveVariation_basedLoop_sub (p b : X) (c : ℝ) (γ η : C(I, X)) :
    curveVariation (basedLoop p b c η - basedLoop p b c γ) =
      (‖c‖₊ : ℝ≥0∞) * curveVariation (η - γ) := by
  let φ : I → I := fun t => projIcc 0 1 zero_le_one (3 * (t : ℝ) - 1)
  have hφ : Monotone φ := fun s t hst => monotone_projIcc _ (by
    have : (s : ℝ) ≤ t := hst
    linarith)
  have hsurj : φ '' univ = univ := by
    refine eq_univ_of_forall fun u => ⟨⟨((u : ℝ) + 1) / 3, ?_, ?_⟩, mem_univ _, ?_⟩
    · linarith [u.2.1]
    · linarith [u.2.2]
    · change projIcc 0 1 zero_le_one (3 * (((u : ℝ) + 1) / 3) - 1) = u
      have h : 3 * (((u : ℝ) + 1) / 3) - 1 = u := by ring
      rw [h, projIcc_val]
  have h1 : (⇑(basedLoop p b c η - basedLoop p b c γ) : I → X) =
      fun t => c • ((⇑(η - γ) ∘ φ) t) := funext fun t => basedLoop_sub p b c γ η t
  rw [curveVariation, h1, eVariationOn_const_smul,
    eVariationOn.comp_eq_of_monotoneOn _ φ (hφ.monotoneOn _), hsurj, curveVariation]

/-- Krok 5: niestabilna rodzina kawałkami afinicznych pętli opartych w dowolnym p ∈ C. -/
theorem SlopeData.exists_unstable_loops (h : SlopeData K D ε) (hC : Convex ℝ C) (hKC : K ⊆ C)
    (hK : K.Nonempty) (hp : p ∈ C) : ∃ R : Set C(I, X), R.Nonempty ∧
      (∀ γ ∈ R, UnitLoop C p γ ∧ PiecewiseAffine γ) ∧ ¬ StableInVariation R := by
  obtain ⟨b, hb⟩ := hK
  let c := (3 + 6 * ‖p - b‖)⁻¹
  have hc : 0 < c := by positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg (p - b)])
  refine ⟨basedLoop p b c '' loopFamily K D b, ⟨_, _, h.const_mem_loopFamily hb, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨γ, ⟨hγ, h0, h1, hγK⟩, rfl⟩
    have hL : LipschitzWith 1 γ := by
      have h2 := lipschitzWith_unitCurve (hγ.lipschitzOnWith (M := 1) h.norm_le)
      refine LipschitzWith.of_dist_le_mul fun s t => ?_
      have h3 := h2.dist_le_mul s t
      change dist (extendUnitCurve γ s) (extendUnitCurve γ t) ≤ _ at h3
      rwa [extendUnitCurve_apply _ s.2, extendUnitCurve_apply _ t.2] at h3
    exact ⟨unitLoop_basedLoop hC hp (hKC hb) hc.le (inv_mul_cancel₀ (by positivity)).le hL
      (fun t => hKC (hγK t)) h0 h1, piecewiseAffine_basedLoop hγ h0 h1⟩
  · intro hst
    obtain ⟨U, hU, ⟨_, ⟨γ, hγ, rfl⟩, hγU⟩, hsmall⟩ := hst (c * ε) (mul_pos hc h.pos)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU _ hγU
    obtain ⟨η, hη, hd, hv⟩ := h.exists_oscillating_loop hγ (half_pos hδ)
    have hηU : basedLoop p b c η ∈ U := by
      refine hball (((ContinuousMap.dist_le (half_pos hδ).le).mpr fun t => ?_).trans_lt
        (half_lt_self hδ))
      rw [dist_eq_norm]
      change ‖(basedLoop p b c η - basedLoop p b c γ) t‖ ≤ _
      rw [basedLoop_sub, norm_smul, Real.norm_of_nonneg hc.le]
      refine (mul_le_of_le_one_left (norm_nonneg _) hc1).trans ?_
      change ‖η _ - γ _‖ ≤ _
      rw [← dist_eq_norm]
      exact (ContinuousMap.dist_apply_le_dist _).trans hd
    have h1 := hsmall _ ⟨⟨γ, hγ, rfl⟩, hγU⟩ _ ⟨⟨η, hη, rfl⟩, hηU⟩
    rw [curveVariation_basedLoop_sub, ENNReal.ofReal_mul hc.le] at h1
    refine h1.not_ge ?_
    have h2 : (‖c‖₊ : ℝ≥0∞) = ENNReal.ofReal c := by
      rw [← eNorm_eq_nnNorm, Real.eNorm_of_nonneg hc.le]
    rw [h2]
    exact mul_le_mul_right hv _

/-- Propozycja 5.2, druga część: gdy V(C) nie ma RNP, dla każdego p ∈ C istnieją nigdzie
nieróżniczkowalna pętla 1-lipschitzowska w C oparta w p oraz niestabilna w wahaniu rodzina
kawałkami afinicznych pętli 1-lipschitzowskich w C opartych w p. -/
theorem exists_loops_of_not_rnp [CompleteSpace X] (hcl : IsClosed C) (hC : Convex ℝ C)
    (h : ¬ HasRNP (differenceSpan C)) (hp : p ∈ C) :
    (∃ γ : C(I, X), UnitLoop C p γ ∧ NowhereDifferentiable γ) ∧
      ∃ R : Set C(I, X), R.Nonempty ∧ (∀ γ ∈ R, UnitLoop C p γ ∧ PiecewiseAffine γ) ∧
        ¬ StableInVariation R := by
  obtain ⟨K, D, ε, hKC, hK, hS⟩ := exists_slopeData ⟨p, hp⟩ hcl hC h
  exact ⟨hS.exists_nowhere_differentiable_loop hcl hC hKC hK hp,
    hS.exists_unstable_loops hC hKC hK hp⟩

/-- Propozycja 5.2, równoważność warunków (i)–(iv) dla niepustego domkniętego wypukłego C. -/
theorem curves_in_convex_set_tfae [CompleteSpace X] (hn : C.Nonempty) (hcl : IsClosed C)
    (hC : Convex ℝ C) : List.TFAE [
      HasRNP (differenceSpan C),
      ∀ (M : ℝ≥0) (γ : C(I, X)), LipschitzWith M γ → (∀ t, γ t ∈ C) →
        ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
          DifferentiableWithinAt ℝ (extendUnitCurve γ) (Icc 0 1) t,
      ∀ γ : C(I, X), LipschitzWith 1 γ → (∀ t, γ t ∈ C) → γ 0 = γ 1 →
        ∃ t ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (extendUnitCurve γ) (Icc 0 1) t,
      ∀ (M : ℝ≥0) (R : Set C(I, X)), R.Nonempty →
        (∀ γ ∈ R, LipschitzWith M γ ∧ ∀ t, γ t ∈ C) → StableInVariation R] := by
  obtain ⟨p, hp⟩ := hn
  tfae_have 1 → 2 := fun h M γ hM hγ => ae_differentiable_of_rnp h hM hγ
  tfae_have 2 → 3 := fun h γ hM hγ _ => by
    have h1 := (h 1 γ hM hγ).and (ae_restrict_mem measurableSet_Icc)
    have : (ae (volume.restrict (Icc (0 : ℝ) 1))).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Icc]
      simp
    obtain ⟨t, ht, hmem⟩ := h1.exists
    exact ⟨t, hmem, ht⟩
  tfae_have 3 → 1 := fun h => by
    by_contra hf
    obtain ⟨⟨γ, hγ, hnd⟩, -⟩ := exists_loops_of_not_rnp hcl hC hf hp
    obtain ⟨t, ht, hd⟩ := h γ hγ.lipschitz hγ.mem (hγ.left.trans hγ.right.symm)
    exact hnd t ht hd
  tfae_have 1 → 4 := fun h M R hne hR => stable_of_rnp h hne hR
  tfae_have 4 → 1 := fun h => by
    by_contra hf
    obtain ⟨-, R, hne, hR, hs⟩ := exists_loops_of_not_rnp hcl hC hf hp
    exact hs (h 1 R hne fun γ hγ => ⟨(hR γ hγ).1.lipschitz, (hR γ hγ).1.mem⟩)
  tfae_finish

end Publication9.Revision20261222
