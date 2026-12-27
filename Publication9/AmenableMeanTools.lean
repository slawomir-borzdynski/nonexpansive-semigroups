module

public import Publication9.MinimalUltrafilterAction

/-! Elementary mean estimates for the amenable branch of `lem:profiles`.
The laws are applied only to bounded functions. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9
variable {S : Type} [Semigroup S]

namespace BoundedFunction

omit [Semigroup S] in
theorem const (c : ℝ) : BoundedFunction (fun _ : S => c) := by
  exact ⟨|c|, fun _ => le_rfl⟩

omit [Semigroup S] in
theorem add {f g : S → ℝ} (hf : BoundedFunction f) (hg : BoundedFunction g) :
    BoundedFunction (fun s => f s + g s) := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  exact ⟨M + N, fun s => (abs_add_le _ _).trans (add_le_add (hM s) (hN s))⟩

omit [Semigroup S] in
theorem smul (c : ℝ) {f : S → ℝ} (hf : BoundedFunction f) :
    BoundedFunction (fun s => c * f s) := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨|c| * M, fun s => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM s) (abs_nonneg c)⟩

omit [Semigroup S] in
theorem sub {f g : S → ℝ} (hf : BoundedFunction f) (hg : BoundedFunction g) :
    BoundedFunction (fun s => f s - g s) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.smul (-1))

end BoundedFunction

namespace LeftInvariantMean

theorem eval_const (m : LeftInvariantMean S) (c : ℝ) : m.eval (fun _ => c) = c := by
  simpa only [mul_one, m.unit] using m.smul c (fun _ => 1) (BoundedFunction.const 1)

theorem eval_sub (m : LeftInvariantMean S) {f g : S → ℝ}
    (hf : BoundedFunction f) (hg : BoundedFunction g) :
    m.eval (fun s => f s - g s) = m.eval f - m.eval g := by
  have h := m.add f (fun s => -1 * g s) hf (hg.smul (-1))
  rw [m.smul (-1) g hg] at h
  simpa only [neg_one_mul, sub_eq_add_neg] using h

theorem eval_mono (m : LeftInvariantMean S) {f g : S → ℝ}
    (hf : BoundedFunction f) (hg : BoundedFunction g) (hfg : ∀ s, f s ≤ g s) :
    m.eval f ≤ m.eval g := by
  have hp := m.positive (fun s => g s - f s) (hg.sub hf) (fun s => sub_nonneg.mpr (hfg s))
  rw [m.eval_sub hg hf] at hp
  exact sub_nonneg.mp hp

end LeftInvariantMean

/-- Amenability supplies common right multiples without using the open Algebra lemma. -/
theorem leftAmenable_leftReversible_of_mean (h : LeftAmenable S) : LeftReversible S := by
  classical
  obtain ⟨m⟩ := h
  intro a b
  by_contra hn
  let f : S → ℝ := fun t => if ∃ p, t = a * p then 1 else 0
  let g : S → ℝ := fun t => if ∃ q, t = b * q then 1 else 0
  have hf : BoundedFunction f := ⟨1, fun t => by dsimp [f]; split <;> norm_num⟩
  have hg : BoundedFunction g := ⟨1, fun t => by dsimp [g]; split <;> norm_num⟩
  have hfa : (fun t => f (a * t)) = (fun _ => 1) := by
    funext t
    exact ite_eq_left ⟨t, rfl⟩
  have hgb : (fun t => g (b * t)) = (fun _ => 1) := by
    funext t
    exact ite_eq_left ⟨t, rfl⟩
  have hmf : m.eval f = 1 := by
    rw [← m.invariant a f hf, hfa, m.eval_const]
  have hmg : m.eval g = 1 := by
    rw [← m.invariant b g hg, hgb, m.eval_const]
  have hsum : ∀ t, f t + g t ≤ 1 := by
    intro t
    by_cases ha : ∃ p, t = a * p
    · by_cases hb : ∃ q, t = b * q
      · obtain ⟨p, hp⟩ := ha
        obtain ⟨q, hq⟩ := hb
        exact False.elim (hn ⟨p, q, hp.symm.trans hq⟩)
      · simp [f, g, ha, hb]
    · by_cases hb : ∃ q, t = b * q <;> simp [f, g, ha, hb]
  have hle := m.eval_mono (hf.add hg) (BoundedFunction.const 1) hsum
  rw [m.add f g hf hg, m.eval_const, hmf, hmg] at hle
  norm_num at hle

/-- Common compact dynamical input for either alternative defining AR. -/
theorem exists_minimal_ultrafilter_action_of_inAR [Nonempty S] (hAR : InAR S) :
    ∃ L : Set (Ultrafilter S), MinimalCompactAction (LeftTranslate (S := S)) L ∧
      ∀ s, LeftTranslate s '' L = L := by
  apply exists_minimal_ultrafilter_action
  rcases hAR with h | h
  · exact leftAmenable_leftReversible_of_mean h
  · exact h.1

end Publication9
