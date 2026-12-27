module

public import Publication9.Revision20261222.LoneStar
public import Publication9.Revision20261222.LpSums

/-! Uniform convexity of ℓ_p(ι) for 1 < p < ∞ and the resulting versions
of Lemma 4.8 and Proposition 4.9 for ℓ_p-sums without extra
assumptions. One argument covers p < 2 and p > 2 using strict convexity
of |t|^p, compactness of the unit sphere in ℝ² and homogeneity. -/

@[expose] public section
noncomputable section
open Set
open scoped Classical ENNReal
namespace Publication9.Revision20261222

/-- The convexity gap of |t|^r at the midpoint of [a, b]. -/
def rpowGap (r a b : ℝ) : ℝ := (|a| ^ r + |b| ^ r) / 2 - |(a + b) / 2| ^ r

theorem rpowGap_pos {r a b : ℝ} (hr : 1 < r) (h : a ≠ b) : 0 < rpowGap r a b := by
  have h0 : 0 < r := by linarith
  have habs : |(a + b) / 2| ≤ (|a| + |b|) / 2 := by
    rw [abs_div, abs_two]
    linarith [abs_add_le a b]
  unfold rpowGap
  rcases eq_or_ne |a| |b| with hab | hab
  · obtain hab' | hab' := abs_eq_abs.1 hab
    · exact absurd hab' h
    · have hb : b ≠ 0 := by
        rintro rfl
        exact h (by simpa using hab')
      have hp : 0 < |b| ^ r := Real.rpow_pos_of_pos (abs_pos.2 hb) r
      subst hab'
      simp only [abs_neg, neg_add_cancel, zero_div, abs_zero, Real.zero_rpow h0.ne']
      linarith
  · have hs := (strictConvexOn_rpow hr).2 (abs_nonneg a) (abs_nonneg b) hab
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hs
    have hm : |(a + b) / 2| ^ r ≤ (1 / 2 * |a| + 1 / 2 * |b|) ^ r :=
      Real.rpow_le_rpow (abs_nonneg _) (by linarith) h0.le
    linarith

theorem rpowGap_nonneg {r : ℝ} (hr : 1 < r) (a b : ℝ) : 0 ≤ rpowGap r a b := by
  rcases eq_or_ne a b with rfl | h
  · simp [rpowGap]
  · exact (rpowGap_pos hr h).le

theorem rpowGap_mul {r t : ℝ} (ht : 0 ≤ t) (a b : ℝ) :
    rpowGap r (t * a) (t * b) = t ^ r * rpowGap r a b := by
  have h : (t * a + t * b) / 2 = t * ((a + b) / 2) := by ring
  simp only [rpowGap, h, abs_mul, abs_of_nonneg ht, Real.mul_rpow ht (abs_nonneg _)]
  ring

/-- Bound |a - b|^r by the convexity gap up to an arbitrarily small relative error. -/
theorem exists_abs_sub_rpow_le {r η : ℝ} (hr : 1 < r) (hη : 0 < η) :
    ∃ K, 0 < K ∧ ∀ a b : ℝ, |a - b| ^ r ≤ η * (|a| ^ r + |b| ^ r) + K * rpowGap r a b := by
  have h0 : 0 < r := by linarith
  have hc (f : ℝ × ℝ → ℝ) (hf : Continuous f) : Continuous fun z => |f z| ^ r :=
    hf.abs.rpow_const fun _ => Or.inr h0.le
  have hd : Continuous fun z : ℝ × ℝ => |z.1 - z.2| ^ r :=
    hc _ (continuous_fst.sub continuous_snd)
  have hn : Continuous fun z : ℝ × ℝ => |z.1| ^ r + |z.2| ^ r :=
    (hc _ continuous_fst).add (hc _ continuous_snd)
  have hg : Continuous fun z : ℝ × ℝ => rpowGap r z.1 z.2 :=
    (hn.div_const 2).sub (hc _ ((continuous_fst.add continuous_snd).div_const 2))
  let S : Set (ℝ × ℝ) := Metric.sphere 0 1 ∩ {z | η * (|z.1| ^ r + |z.2| ^ r) ≤ |z.1 - z.2| ^ r}
  have hS : IsCompact S :=
    (isCompact_sphere _ _).inter_right (isClosed_le (continuous_const.mul hn) hd)
  -- Choose the constant on the unit sphere.
  obtain ⟨K, hK, hKS⟩ : ∃ K, 0 < K ∧ ∀ z ∈ S, |z.1 - z.2| ^ r ≤ K * rpowGap r z.1 z.2 := by
    have hpos : ∀ z ∈ S, 0 < rpowGap r z.1 z.2 := by
      rintro z ⟨hz, hz'⟩
      refine rpowGap_pos hr fun he => ?_
      have hz0 : z ≠ 0 := by
        rintro rfl
        simp at hz
      have h1 : z.1 ≠ 0 := fun h => hz0 (Prod.ext h (he ▸ h))
      have h2 : 0 < |z.1| ^ r := Real.rpow_pos_of_pos (abs_pos.2 h1) r
      have h3 : 0 ≤ |z.2| ^ r := Real.rpow_nonneg (abs_nonneg _) r
      simp only [mem_ofPred_eq] at hz'
      rw [sub_eq_zero.2 he, abs_zero, Real.zero_rpow h0.ne'] at hz'
      nlinarith [mul_pos hη (add_pos_of_pos_of_nonneg h2 h3)]
    obtain ⟨K, hK⟩ := (hS.image_of_continuousOn
      (hd.continuousOn.div hg.continuousOn fun z hz => (hpos z hz).ne')).bddAbove
    refine ⟨max K 1, by positivity, fun z hz => ?_⟩
    exact (div_le_iff₀ (hpos z hz)).1 ((hK (mem_image_of_mem _ hz)).trans (le_max_left _ _))
  have hsphere (z : ℝ × ℝ) (hz : ‖z‖ = 1) :
      |z.1 - z.2| ^ r ≤ η * (|z.1| ^ r + |z.2| ^ r) + K * rpowGap r z.1 z.2 := by
    by_cases h : η * (|z.1| ^ r + |z.2| ^ r) ≤ |z.1 - z.2| ^ r
    · have := hKS z ⟨by simpa using hz, h⟩
      have : 0 ≤ η * (|z.1| ^ r + |z.2| ^ r) := by positivity
      linarith
    · have := mul_nonneg hK.le (rpowGap_nonneg hr z.1 z.2)
      linarith
  refine ⟨K, hK, fun a b => ?_⟩
  rcases eq_or_ne ((a, b) : ℝ × ℝ) 0 with h | h
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by simpa using h
    simp [rpowGap, Real.zero_rpow h0.ne']
  · set t := ‖((a, b) : ℝ × ℝ)‖ with htdef
    have ht : 0 < t := norm_pos_iff.2 h
    have hz : ‖(t⁻¹ • (a, b) : ℝ × ℝ)‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le, ← htdef, inv_mul_cancel₀ ht.ne']
    have key := mul_le_mul_of_nonneg_left (hsphere _ hz) (Real.rpow_nonneg ht.le r)
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at key
    have e (c : ℝ) : t ^ r * |t⁻¹ * c| ^ r = |c| ^ r := by
      rw [← Real.mul_rpow ht.le (abs_nonneg _), abs_mul, abs_of_pos (inv_pos.2 ht),
        mul_inv_cancel_left₀ ht.ne']
    have eg : t ^ r * rpowGap r (t⁻¹ * a) (t⁻¹ * b) = rpowGap r a b := by
      rw [← rpowGap_mul ht.le, mul_inv_cancel_left₀ ht.ne', mul_inv_cancel_left₀ ht.ne']
    calc |a - b| ^ r = t ^ r * |t⁻¹ * a - t⁻¹ * b| ^ r := by rw [← mul_sub, e]
      _ ≤ _ := key
      _ = η * (t ^ r * |t⁻¹ * a| ^ r + t ^ r * |t⁻¹ * b| ^ r)
          + K * (t ^ r * rpowGap r (t⁻¹ * a) (t⁻¹ * b)) := by ring
      _ = _ := by rw [e, e, eg]

variable {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]

/-- The space ℓ_p(ι) is uniformly convex for every 1 < p < ∞ and every index set. -/
theorem uniformConvexSpace_lp (ι : Type) (h1 : 1 < p) (ht : p ≠ ∞) :
    UniformConvexSpace (lp (fun _ : ι => ℝ) p) := by
  have hr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht).2 h1
  set r := p.toReal with hrdef
  have h0 : 0 < r := by linarith
  refine ⟨fun ε hε => ?_⟩
  have hεr : 0 < ε ^ r := Real.rpow_pos_of_pos hε r
  obtain ⟨K, hK, hKab⟩ := exists_abs_sub_rpow_le hr (by positivity : 0 < ε ^ r / 4)
  refine ⟨ε ^ r / (K * r), by positivity, fun x hx y hy hxy => ?_⟩
  have sx := lp.hasSum_norm h0 x
  have sy := lp.hasSum_norm h0 y
  have sd := lp.hasSum_norm h0 (x - y)
  have sm := lp.hasSum_norm h0 ((2 : ℝ)⁻¹ • (x + y))
  rw [hx, Real.one_rpow] at sx
  rw [hy, Real.one_rpow] at sy
  have hle := hasSum_le (fun i => ?_) sd
    (((sx.add sy).mul_left (ε ^ r / 4)).add ((((sx.add sy).div_const 2).sub sm).mul_left K))
  swap
  · have hi : ((2 : ℝ)⁻¹ • (x + y)) i = (x i + y i) / 2 := by
      change (2 : ℝ)⁻¹ * (x i + y i) = _
      ring
    have hj : (x - y) i = x i - y i := rfl
    rw [hi, hj]
    exact hKab (x i) (y i)
  have hn : ‖(2 : ℝ)⁻¹ • (x + y)‖ = ‖x + y‖ / 2 := by
    rw [norm_smul]
    norm_num
    ring
  rw [hn] at hle
  have hdr : ε ^ r ≤ ‖x - y‖ ^ r := Real.rpow_le_rpow hε.le hxy h0.le
  have hb := one_add_mul_self_le_rpow_one_add (s := ‖x + y‖ / 2 - 1)
    (by linarith [norm_nonneg (x + y)]) hr.le
  rw [add_sub_cancel] at hb
  -- ε^r / 2 ≤ K (1 - ‖(x+y)/2‖^r) ≤ K r (1 - ‖x+y‖/2)
  have h2 : ε ^ r / 2 ≤ K * (r * (1 - ‖x + y‖ / 2)) := by
    have := mul_le_mul_of_nonneg_left hb hK.le
    linarith
  have h3 : ε ^ r / (K * r) ≤ 2 - ‖x + y‖ := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

variable {ι : Type} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- Lemma 4.8 for ℓ_p-sums, 1 ≤ p < ∞, without additional assumptions. -/
theorem hasStar_lpSum (ht : p ≠ ∞) (hs : ∀ i, HasStar (E i)) : HasStar (lp E p) := by
  rcases hp.out.eq_or_lt with h | h
  · subst h
    exact hasStar_lone hs
  · have := uniformConvexSpace_lp ι h ht
    exact hasStar_lp ht hs

variable [∀ i, CompleteSpace (E i)] {A : Set (lp E p)}

/-- Proposition 4.9 for ℓ_p-sums, 1 < p < ∞, without additional assumptions. -/
theorem normalStructureStar_lpSum (h1 : 1 < p) (ht : p ≠ ∞) (hw : WeaklyCompact A)
    (hc : Convex ℝ A) (hs : ∀ i, HasNormalStructureStar ((fun x : lp E p => x i) '' A)) :
    HasNormalStructureStar A :=
  have := uniformConvexSpace_lp ι h1 ht
  normalStructureStar_lp ht hw hc hs

theorem normalStructureStar_lpSum_of_factors (h1 : 1 < p) (ht : p ≠ ∞) (hw : WeaklyCompact A)
    (hc : Convex ℝ A) (hs : ∀ i, HasStar (E i) ∨ HasWeakNormalStructure (E i)) :
    HasNormalStructureStar A :=
  have := uniformConvexSpace_lp ι h1 ht
  normalStructureStar_lp_of_factors ht hw hc hs

theorem rf0InvLR_lpSum (h1 : 1 < p) (ht : p ≠ ∞) (hn : A.Nonempty) (hw : WeaklyCompact A)
    (hc : Convex ℝ A)
    (hs : ∀ i, HasNormalStructureStar ((fun x : lp E p => x i) '' A)) : HasRF0InvLR A :=
  have := uniformConvexSpace_lp ι h1 ht
  rf0InvLR_lp ht hn hw hc hs

end Publication9.Revision20261222
