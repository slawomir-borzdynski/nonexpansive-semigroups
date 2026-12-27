module

public import Publication9.Revision20261222.FiniteCodimension

/-! Propozycja 4.7 w Main-2026-12-22.tex, wiersze 482, 485 i 489.
Pracujemy od założenia o normie AUS. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

/-- Warunek AUS dla danej normy, z kwantyfikacją po małych skalach. -/
def IsAUS (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
    ∀ x : X, ‖x‖ = 1 → ∃ Y : Submodule ℝ X, IsClosed (Y : Set X) ∧
      FiniteDimensional ℝ (X ⧸ Y) ∧ ∀ y ∈ submoduleBall Y, ‖x + t • y‖ ≤ 1 + t * η

def AUSRadius (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (η R : ℝ) : Prop :=
  ∀ x : X, ‖x‖ = R → ∃ Y : Submodule ℝ X, IsClosed (Y : Set X) ∧
    FiniteDimensional ℝ (X ⧸ Y) ∧ ∀ y ∈ submoduleBall Y, ‖x + y‖ ≤ R + η

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {η R : ℝ}

theorem IsAUS.radius (h : IsAUS X) (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ AUSRadius X η R := by
  obtain ⟨t, ht, hδ⟩ := h η hη
  refine ⟨t⁻¹, inv_pos.mpr ht, ?_⟩
  intro x hx
  have he : ‖t • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, hx, mul_inv_cancel₀ ht.ne']
  obtain ⟨Y, hc, hf, hY⟩ := hδ t ht le_rfl _ he
  refine ⟨Y, hc, hf, ?_⟩
  intro y hy
  have hxy := hY y hy
  rw [← smul_add, norm_smul, Real.norm_of_nonneg ht.le] at hxy
  apply (mul_le_mul_iff_right₀ ht).mp
  rwa [mul_add, mul_inv_cancel₀ ht.ne']

/-- Postać oszacowania limsup z dowolnym dodatnim błędem ε. -/
theorem AUSRadius.eventually_le (h : AUSRadius X η R) (hr : 0 < R)
    {z : X} (hz : R ≤ ‖z‖) {u : ℕ → X} (hu : WeakTendsto u atTop 0)
    (hb : ∀ n, ‖u n‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ‖z + u n‖ ≤ ‖z‖ + η + ε := by
  have hz' := hr.trans_le hz
  let a := R / ‖z‖
  have ha : 0 < a := div_pos hr hz'
  have ha' : a ≤ 1 := (div_le_one hz').mpr hz
  let x := a • z
  have hx : ‖x‖ = R := by
    rw [show x = a • z from rfl, norm_smul, Real.norm_of_nonneg ha.le]
    exact div_mul_cancel₀ R hz'.ne'
  have hd : ‖z - x‖ = ‖z‖ - R := by
    rw [show z - x = (1 - a) • z by rw [sub_smul, one_smul],
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha'), sub_mul, one_mul]
    rw [show a * ‖z‖ = R from div_mul_cancel₀ R hz'.ne']
  obtain ⟨Y, hc, hf, hY⟩ := h x hx
  have ht := tendsto_infDist_submoduleBall Y hu hb
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  obtain ⟨y, hy, hnear⟩ := (Metric.infDist_lt_iff
    (show (submoduleBall Y).Nonempty from ⟨0, Y.zero_mem, by simp⟩)).mp hn
  rw [dist_eq_norm] at hnear
  calc
    ‖z + u n‖ = ‖(z - x) + (x + y) + (u n - y)‖ := by congr 1; abel
    _ ≤ ‖z - x‖ + ‖x + y‖ + ‖u n - y‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖z‖ + η + ε := by linarith [hY y hy]

theorem AUSRadius.step (h : AUSRadius X η R) (hr : 0 < R) (hη : 0 < η)
    (z : X) {u : ℕ → X} (hu : WeakTendsto u atTop 0) (hb : ∀ n, ‖u n‖ ≤ 1) :
    ∃ n, ‖z + u n‖ ≤ max (R + 1) (‖z‖ + 2 * η) := by
  rcases le_total R ‖z‖ with hz | hz
  · obtain ⟨n, hn⟩ := (h.eventually_le hr hz hu hb hη).exists
    exact ⟨n, le_max_of_le_right (by linarith)⟩
  · exact ⟨0, le_max_of_le_left ((norm_add_le _ _).trans (add_le_add hz (hb 0)))⟩

end Publication9.Revision20261222
