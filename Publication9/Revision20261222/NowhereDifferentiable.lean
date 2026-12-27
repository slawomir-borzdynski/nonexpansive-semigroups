module

public import Publication9.Revision20261222.CurveRefinement
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Krok 4 dowodu propozycji 5.2 (Main-2026-12-27.tex, wiersze 779–787): granica kolejnych
zagęszczeń jest pętlą 1-lipschitzowską bez pochodnej w żadnym punkcie [0,1], także
jednostronnej na końcach. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Sieczne o nachyleniach odległych o więcej niż ε na dowolnie krótkich przedziałach
zawierających t wykluczają pochodną w t. -/
theorem not_differentiableWithinAt_of_secants {Γ : ℝ → X} {t ε : ℝ} (hε : 0 < ε) {A : Set ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, a ≤ c ∧ c ≤ t ∧ t ≤ d ∧ d ≤ b ∧
      c < d ∧ b - a ≤ δ ∧ ε < ‖slope Γ a b - slope Γ c d‖) :
    ¬ DifferentiableWithinAt ℝ Γ A t := by
  intro hd
  have h1 := (hasDerivWithinAt_iff_isLittleO.mp hd.hasDerivWithinAt).def (half_pos hε)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp h1
  let L := derivWithin Γ A t
  have hsec (a b : ℝ) (ha : a ∈ A) (hb : b ∈ A) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b)
      (hs : b - a < r) : ‖slope Γ a b - L‖ ≤ ε / 2 := by
    have hba : 0 < b - a := sub_pos.mpr hab
    have h2 : ‖Γ a - Γ t - (a - t) • L‖ ≤ ε / 2 * ‖a - t‖ :=
      hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg] <;> linarith, ha⟩
    have h3 : ‖Γ b - Γ t - (b - t) • L‖ ≤ ε / 2 * ‖b - t‖ :=
      hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg] <;> linarith, hb⟩
    rw [Real.norm_of_nonpos (by linarith)] at h2
    rw [Real.norm_of_nonneg (by linarith)] at h3
    have h4 : slope Γ a b - L = (b - a)⁻¹ •
        ((Γ b - Γ t - (b - t) • L) - (Γ a - Γ t - (a - t) • L)) := by
      have h5 : (Γ b - Γ t - (b - t) • L) - (Γ a - Γ t - (a - t) • L) =
          (Γ b - Γ a) - (b - a) • L := by module
      rw [h5, smul_sub, inv_smul_smul₀ hba.ne', slope_def_module]
    rw [h4, norm_smul, norm_inv, Real.norm_of_nonneg hba.le, inv_mul_le_iff₀ hba]
    calc _ ≤ ε / 2 * (b - t) + ε / 2 * -(a - t) := (norm_sub_le _ _).trans (add_le_add h3 h2)
      _ = _ := by ring
  obtain ⟨a, ha, b, hb, c, hc, d, hd, h2, h3, h4, h5, h6, h7, h8⟩ := h (r / 2) (half_pos hr)
  have h9 := hsec a b ha hb (h2.trans h3) (h4.trans h5) (by linarith) (by linarith)
  have h10 := hsec c d hc hd h3 h4 h6 (by linarith)
  have h11 : slope Γ a b - slope Γ c d = (slope Γ a b - L) - (slope Γ c d - L) := by abel
  rw [h11] at h8
  linarith [norm_sub_le (slope Γ a b - L) (slope Γ c d - L)]

variable {K D : Set X} {ε : ℝ}

/-- Krok 4: pętla oparta w b ∈ K, bez pochodnej w żadnym punkcie [0,1]. -/
theorem SlopeData.exists_nowhere_differentiable [CompleteSpace X] (h : SlopeData K D ε) {b : X}
    (hb : b ∈ K) : ∃ Γ : ℝ → X, LipschitzOnWith 1 Γ (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Γ t ∈ closure K) ∧ Γ 0 = b ∧ Γ 1 = b ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ¬ DifferentiableWithinAt ℝ Γ (Icc 0 1) t := by
  classical
  let State := {p : (ℝ → X) × Finset ℝ // AffinePieces D 0 1 p.1 ∧ p.1 0 = b ∧ p.1 1 = b ∧
    ∀ t ∈ Icc (0 : ℝ) 1, p.1 t ∈ K}
  have hstep (k : ℕ) (s : State) : ∃ (s' : State) (N' : Finset ℝ), s.1.2 ⊆ s'.1.2 ∧
      N' ⊆ s'.1.2 ∧ Refines K D ε ((1 / 2) ^ k) s.1.2 s.1.1 0 1 s'.1.1 N' := by
    obtain ⟨⟨γ, N⟩, hp, h0, h1, hK⟩ := s
    obtain ⟨η, N', hη⟩ := h.exists_refinement hp hK N (δ := (1 / 2) ^ k) (by positivity)
    exact ⟨⟨(η, N ∪ N'), hη.pieces, hη.left.trans h0, hη.right.trans h1, hη.mem⟩, N',
      Finset.subset_union_left, Finset.subset_union_right, hη⟩
  choose next N' hsub hN' hnext using hstep
  let s₀ : State := ⟨(fun _ => b, ∅),
    (affinePieces_line h.zero_mem b 0).congr fun t _ => by simp, rfl, rfl, fun _ _ => hb⟩
  let seq : ℕ → State := fun n => Nat.rec s₀ (fun k s => next k s) n
  let γ : ℕ → ℝ → X := fun k => (seq k).1.1
  let M : ℕ → Finset ℝ := fun k => (seq k).1.2
  have hrel (k : ℕ) : Refines K D ε ((1 / 2) ^ k) (M k) (γ k) 0 1 (γ (k + 1)) (N' k (seq k)) :=
    hnext k (seq k)
  have hM : Monotone M := monotone_nat_of_le_succ fun k => hsub k (seq k)
  have hcauchy (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : CauchySeq fun k => γ k t := by
    refine cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun k => ?_
    rw [dist_comm, dist_eq_norm, one_mul]
    exact (hrel k).near t ht
  choose! Γ hΓ using fun t ht => cauchySeq_tendsto_of_complete (hcauchy t ht)
  have hval (k : ℕ) (t : ℝ) (htM : t ∈ M k) (ht : t ∈ Icc (0 : ℝ) 1) : Γ t = γ k t := by
    have hconst (m : ℕ) (hm : k ≤ m) : γ m t = γ k t := by
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m hm ih => exact ((hrel m).nodes t (hM hm htM) ht).trans ih
    exact tendsto_nhds_unique (hΓ t ht) (tendsto_const_nhds.congr'
      ((eventually_ge_atTop k).mono fun m hm => (hconst m hm).symm))
  have hend (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hc : ∀ k, γ k t = b) : Γ t = b :=
    tendsto_nhds_unique (hΓ t ht) (tendsto_const_nhds.congr fun k => (hc k).symm)
  refine ⟨Γ, LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_, fun t ht => ?_,
    hend 0 ⟨le_rfl, zero_le_one⟩ fun k => (seq k).2.2.1,
    hend 1 ⟨zero_le_one, le_rfl⟩ fun k => (seq k).2.2.2.1, fun t ht => ?_⟩
  · refine le_of_tendsto ((hΓ s hs).dist (hΓ t ht)) (Eventually.of_forall fun k => ?_)
    exact ((seq k).2.1.lipschitzOnWith (M := 1) h.norm_le).dist_le_mul s hs t ht
  · exact mem_closure_of_tendsto (hΓ t ht) (Eventually.of_forall fun k => (seq k).2.2.2.2 t ht)
  · refine not_differentiableWithinAt_of_secants h.pos fun δ hδ => ?_
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨a, ha, b', hb', c, hc, d, hd, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ :=
      (hrel k).osc t ht
    have ha1 : a ∈ Icc (0 : ℝ) 1 := ⟨g1, by linarith⟩
    have hb1 : b' ∈ Icc (0 : ℝ) 1 := ⟨by linarith, g6⟩
    have hc1 : c ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hd1 : d ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hv (x : ℝ) (hx : x ∈ N' k (seq k)) (hx1 : x ∈ Icc (0 : ℝ) 1) : Γ x = γ (k + 1) x :=
      hval (k + 1) x (hN' k (seq k) hx) hx1
    refine ⟨a, ha1, b', hb1, c, hc1, d, hd1, g2, g3, g4, g5, g7, g8.trans hk.le, ?_⟩
    rwa [slope_congr_ends (hv a ha ha1) (hv b' hb' hb1),
      slope_congr_ends (hv c hc hc1) (hv d hd hd1)]

end Publication9.Revision20261222
