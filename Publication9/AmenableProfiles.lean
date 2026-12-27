module

public import Publication9.CompactActionProfiles

/-! The amenable constancy argument for compact convex profile families. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9
variable {S X Y : Type} [Semigroup S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace Y] [T2Space Y]
  {K : Set X} {T : NonexpansiveAction S K} {A : S → Y → Y} {L : Set Y} {D : ℝ}

namespace LeftInvariantMean

theorem eval_abs_le (m : LeftInvariantMean S) {f : S → ℝ} (hf : BoundedFunction f)
    (M : ℝ) (hb : ∀ s, |f s| ≤ M) : |m.eval f| ≤ M := by
  have hu := m.eval_mono hf (BoundedFunction.const M) (fun s => (abs_le.mp (hb s)).2)
  have hl := m.eval_mono (BoundedFunction.const (-M)) hf (fun s => (abs_le.mp (hb s)).1)
  rw [m.eval_const] at hu hl
  exact abs_le.mpr ⟨hl, hu⟩

end LeftInvariantMean

namespace CompactActionProfiles
variable (F : CompactActionProfiles T A L D)

def squareMean (m : LeftInvariantMean S) (ω₀ : Y) (p : X) : ℝ :=
  m.eval (fun s => F.profile (A s ω₀) p ^ 2)

omit [T2Space Y] in
theorem squareMean_bounded (hL : MinimalCompactAction A L) {ω₀ : Y} (hω₀ : ω₀ ∈ L)
    (p : X) : BoundedFunction (fun s => F.profile (A s ω₀) p ^ 2) :=
  hL.bounded_orbit hω₀ ((F.continuous p).pow 2)

omit [T2Space Y] in
theorem squareMean_lipschitzOn (hL : MinimalCompactAction A L) {ω₀ : Y} (hω₀ : ω₀ ∈ L)
    (m : LeftInvariantMean S) (hD : 0 ≤ D) :
    LipschitzOnWith ⟨2 * D, mul_nonneg (by norm_num) hD⟩ (F.squareMean m ω₀) K := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro p hp q hq
  rw [Real.dist_eq]
  change |F.squareMean m ω₀ p - F.squareMean m ω₀ q| ≤ (2 * D) * dist p q
  unfold squareMean
  rw [← m.eval_sub (F.squareMean_bounded hL hω₀ p) (F.squareMean_bounded hL hω₀ q)]
  apply m.eval_abs_le ((F.squareMean_bounded hL hω₀ p).sub (F.squareMean_bounded hL hω₀ q))
  intro s
  have hω := hL.2.2.1 s hω₀
  have hp0 := F.nonneg _ hω p hp
  have hq0 := F.nonneg _ hω q hq
  have hpu := F.upper _ hω p hp
  have hqu := F.upper _ hω q hq
  have hdist : |F.profile (A s ω₀) p - F.profile (A s ω₀) q| ≤ dist p q := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using (F.lipschitz (A s ω₀)).dist_le_mul p q
  calc
    |F.profile (A s ω₀) p ^ 2 - F.profile (A s ω₀) q ^ 2| =
        |F.profile (A s ω₀) p - F.profile (A s ω₀) q| *
          |F.profile (A s ω₀) p + F.profile (A s ω₀) q| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ dist p q * (2 * D) := mul_le_mul hdist (by
      rw [abs_of_nonneg (add_nonneg hp0 hq0)]
      linarith) (abs_nonneg _) dist_nonneg
    _ = (2 * D) * dist p q := mul_comm _ _

omit [T2Space Y] in
theorem squareMean_convex (hL : MinimalCompactAction A L) {ω₀ : Y} (hω₀ : ω₀ ∈ L)
    (m : LeftInvariantMean S) : ConvexOn ℝ K (F.squareMean m ω₀) := by
  refine ⟨(F.convex ω₀ hω₀).1, ?_⟩
  intro p hp q hq a b ha hb hab
  have hmid := (F.convex ω₀ hω₀).1 hp hq ha hb hab
  have hpoint (s : S) : F.profile (A s ω₀) (a • p + b • q)^2 ≤
      a * F.profile (A s ω₀) p^2 + b * F.profile (A s ω₀) q^2 := by
    have hω := hL.2.2.1 s hω₀
    have hm0 := F.nonneg _ hω _ hmid
    have hp0 := F.nonneg _ hω p hp
    have hq0 := F.nonneg _ hω q hq
    have hmle := (F.convex _ hω).2 hp hq ha hb hab
    simp only [smul_eq_mul] at hmle
    have hsq := (sq_le_sq₀ hm0 (add_nonneg (mul_nonneg ha hp0) (mul_nonneg hb hq0))).mpr hmle
    have hi : a * F.profile (A s ω₀) p^2 + b * F.profile (A s ω₀) q^2 -
        (a * F.profile (A s ω₀) p + b * F.profile (A s ω₀) q)^2 =
        a * b * (F.profile (A s ω₀) p - F.profile (A s ω₀) q)^2 := by
      have hb' : b = 1 - a := by linarith
      rw [hb']
      ring
    have hn := mul_nonneg (mul_nonneg ha hb)
      (sq_nonneg (F.profile (A s ω₀) p - F.profile (A s ω₀) q))
    linarith
  have h := m.eval_mono (F.squareMean_bounded hL hω₀ _)
    (((F.squareMean_bounded hL hω₀ p).smul a).add ((F.squareMean_bounded hL hω₀ q).smul b)) hpoint
  rw [m.add _ _ ((F.squareMean_bounded hL hω₀ p).smul a)
      ((F.squareMean_bounded hL hω₀ q).smul b),
    m.smul a _ (F.squareMean_bounded hL hω₀ p),
    m.smul b _ (F.squareMean_bounded hL hω₀ q)] at h
  exact h

omit [T2Space Y] in
theorem squareMean_nonincreasing (hL : MinimalCompactAction A L) {ω₀ : Y} (hω₀ : ω₀ ∈ L)
    (hmul : ∀ s t y, A (s * t) y = A s (A t y))
    (m : LeftInvariantMean S) (s : S) (p : X) (hp : p ∈ K) :
    F.squareMean m ω₀ (T.map s p) ≤ F.squareMean m ω₀ p := by
  let g : S → ℝ := fun t => F.profile (A t ω₀) (T.map s p)^2
  have hg : BoundedFunction g := F.squareMean_bounded hL hω₀ _
  have hb : BoundedFunction (fun t => g (s * t)) := by
    obtain ⟨M, hM⟩ := hg
    exact ⟨M, fun t => hM (s * t)⟩
  have hpoint (t : S) : g (s * t) ≤ F.profile (A t ω₀) p^2 := by
    have ht := hL.2.2.1 t hω₀
    have hst := hL.2.2.1 s ht
    dsimp [g]
    rw [hmul]
    exact (sq_le_sq₀ (F.nonneg _ hst _ (T.mapsTo s hp))
      (F.nonneg _ ht p hp)).mpr (F.shift s _ ht p hp)
  have h := m.eval_mono hb (F.squareMean_bounded hL hω₀ p) hpoint
  rw [m.invariant s g hg] at h
  exact h

omit [T2Space Y] in
theorem squareMean_midpoint_deficit (hL : MinimalCompactAction A L)
    {ω₀ : Y} (hω₀ : ω₀ ∈ L) (m : LeftInvariantMean S)
    (p : X) (hp : p ∈ K) (q : X) (hq : q ∈ K) :
    F.squareMean m ω₀ ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) +
      (1 / 4 : ℝ) * m.eval (fun s => (F.profile (A s ω₀) p - F.profile (A s ω₀) q)^2) ≤
      (F.squareMean m ω₀ p + F.squareMean m ω₀ q) / 2 := by
  let mid := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  let diff : S → ℝ := fun s => (F.profile (A s ω₀) p - F.profile (A s ω₀) q)^2
  have hdiff : BoundedFunction diff := hL.bounded_orbit hω₀
    (((F.continuous p).sub (F.continuous q)).pow 2)
  have hmid := (F.convex ω₀ hω₀).1 hp hq
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have hpoint (s : S) : F.profile (A s ω₀) mid^2 + (1 / 4 : ℝ) * diff s ≤
      (1 / 2 : ℝ) * (F.profile (A s ω₀) p^2 + F.profile (A s ω₀) q^2) := by
    have hω := hL.2.2.1 s hω₀
    have hm0 := F.nonneg _ hω mid hmid
    have hp0 := F.nonneg _ hω p hp
    have hq0 := F.nonneg _ hω q hq
    have hcv := (F.convex _ hω).2 hp hq
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    simp only [smul_eq_mul] at hcv
    have hsq := (sq_le_sq₀ hm0 (by linarith : 0 ≤
      (1 / 2 : ℝ) * F.profile (A s ω₀) p + (1 / 2 : ℝ) * F.profile (A s ω₀) q)).mpr hcv
    dsimp [diff]
    nlinarith
  have h := m.eval_mono
    ((F.squareMean_bounded hL hω₀ mid).add (hdiff.smul (1 / 4)))
    (((F.squareMean_bounded hL hω₀ p).add (F.squareMean_bounded hL hω₀ q)).smul (1 / 2)) hpoint
  rw [m.add _ _ (F.squareMean_bounded hL hω₀ mid) (hdiff.smul (1 / 4)),
    m.smul (1 / 4) _ hdiff,
    m.smul (1 / 2) _ ((F.squareMean_bounded hL hω₀ p).add (F.squareMean_bounded hL hω₀ q)),
    m.add _ _ (F.squareMean_bounded hL hω₀ p) (F.squareMean_bounded hL hω₀ q)] at h
  simpa only [squareMean, mid, diff, one_div, inv_mul_eq_div] using h

/-- The mean-of-squares argument for left amenable semigroups. -/
theorem constant_of_amenable [Nonempty S] (hL : MinimalCompactAction A L)
    (hcont : ∀ s, Continuous (A s))
    (hmul : ∀ s t y, A (s * t) y = A s (A t y))
    (hne : K.Nonempty) (hk : IsClosed K) (hmin : MinimalInvariant T)
    (hD : 0 ≤ D) (m : LeftInvariantMean S) :
    ∃ r : ℝ, ∀ ω ∈ L, ∀ p ∈ K, F.profile ω p = r := by
  obtain ⟨ω₀, hω₀⟩ := hL.1
  have hconst := hmin.convex_function_constant hk (F.squareMean m ω₀)
    (F.squareMean_lipschitzOn hL hω₀ m hD).continuousOn
    (F.squareMean_convex hL hω₀ m) (F.squareMean_nonincreasing hL hω₀ hmul m)
  apply F.constant_of_point_independent hL hne
  intro ω hω p hp q hq
  have hmid := (F.convex ω₀ hω₀).1 hp hq
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have hdef := F.squareMean_midpoint_deficit hL hω₀ m p hp q hq
  rw [hconst _ hmid p hp, hconst q hq p hp] at hdef
  have hle : m.eval (fun s => (F.profile (A s ω₀) p - F.profile (A s ω₀) q)^2) ≤ 0 := by
    linarith
  by_contra hneq
  have hpos := hL.mean_positive hcont hmul m hω₀
    (((F.continuous p).sub (F.continuous q)).pow 2)
    (fun η _ => sq_nonneg (F.profile η p - F.profile η q))
    ⟨ω, hω, sq_pos_of_ne_zero (sub_ne_zero.mpr hneq)⟩
  exact (not_lt_of_ge hle) hpos

end CompactActionProfiles
end Publication9
