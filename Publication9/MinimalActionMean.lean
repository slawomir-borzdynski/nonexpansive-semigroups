module

public import Publication9.AmenableMeanTools

/-! Strict positivity of an invariant mean on a minimal compact action.
This is the compact dynamical input to the amenable profile argument. -/
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators
namespace Publication9
variable {S : Type} [Semigroup S]

namespace BoundedFunction

omit [Semigroup S] in
theorem sum {ι : Type*} (F : Finset ι) (f : ι → S → ℝ)
    (hf : ∀ i ∈ F, BoundedFunction (f i)) :
    BoundedFunction (fun s => ∑ i ∈ F, f i s) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using const (S := S) 0
  | @insert i F hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i F)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end BoundedFunction

namespace LeftInvariantMean

theorem eval_sum (m : LeftInvariantMean S) {ι : Type*} (F : Finset ι) (f : ι → S → ℝ)
    (hf : ∀ i ∈ F, BoundedFunction (f i)) :
    m.eval (fun s => ∑ i ∈ F, f i s) = ∑ i ∈ F, m.eval (f i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using m.eval_const 0
  | @insert i F hi ih =>
    simp only [Finset.sum_insert hi]
    rw [m.add _ _ (hf i (Finset.mem_insert_self i F))
      (BoundedFunction.sum F f fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

end LeftInvariantMean

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

omit [Semigroup S] [T2Space Y] in
/-- A continuous function is bounded along an orbit in a compact invariant set. -/
theorem MinimalCompactAction.bounded_orbit {A : S → Y → Y} {L : Set Y}
    (hL : MinimalCompactAction A L) {y : Y} (hy : y ∈ L)
    {f : Y → ℝ} (hf : Continuous f) : BoundedFunction (fun s => f (A s y)) := by
  obtain ⟨z, hz, hmax⟩ := hL.2.1.exists_isMaxOn hL.1 hf.abs.continuousOn
  exact ⟨|f z|, fun s => hmax (hL.2.2.1 s hy)⟩

/-- Every nonzero nonnegative continuous function has positive orbit mean. -/
theorem MinimalCompactAction.mean_positive [Nonempty S]
    {A : S → Y → Y} {L : Set Y} (hL : MinimalCompactAction A L)
    (hcont : ∀ s, Continuous (A s))
    (hmul : ∀ s t y, A (s * t) y = A s (A t y))
    (m : LeftInvariantMean S) {y : Y} (hy : y ∈ L)
    {f : Y → ℝ} (hf : Continuous f) (hnonneg : ∀ z ∈ L, 0 ≤ f z)
    (hpos : ∃ z ∈ L, 0 < f z) :
    0 < m.eval (fun s => f (A s y)) := by
  classical
  obtain ⟨z, hz, hzp⟩ := hpos
  let ε := f z / 2
  have hε : 0 < ε := half_pos hzp
  let U : S → Set Y := fun s => {w | ε < f (A s w)}
  have hU : ∀ s, IsOpen (U s) := fun s => isOpen_lt continuous_const (hf.comp (hcont s))
  have hcover : L ⊆ ⋃ s, U s := by
    intro w hw
    have hzcl : z ∈ closure (range fun s => A s w) :=
      (hL.closure_orbit_eq hcont hmul hw).symm ▸ hz
    obtain ⟨_, hv, t, rfl⟩ := mem_closure_iff.mp hzcl
      {v | ε < f v} (isOpen_lt continuous_const hf) (by dsimp [ε]; linarith)
    exact mem_iUnion.mpr ⟨t, hv⟩
  obtain ⟨F, hF⟩ := hL.2.1.elim_finite_subcover U hU hcover
  have hsum : ∀ w ∈ L, ε ≤ ∑ s ∈ F, f (A s w) := by
    intro w hw
    obtain ⟨s, hs⟩ := mem_iUnion.mp (hF hw)
    obtain ⟨hsF, hws⟩ := mem_iUnion.mp hs
    exact le_of_lt (lt_of_lt_of_le hws (Finset.single_le_sum
      (fun t _ => hnonneg _ (hL.2.2.1 t hw)) hsF))
  let g : S → ℝ := fun t => f (A t y)
  have hg : BoundedFunction g := hL.bounded_orbit hy hf
  have hb (s : S) : BoundedFunction (fun t => g (s * t)) := by
    obtain ⟨M, hM⟩ := hg
    exact ⟨M, fun t => hM (s * t)⟩
  have heval : m.eval (fun t => ∑ s ∈ F, g (s * t)) =
      (F.card : ℝ) * m.eval g := by
    rw [m.eval_sum F (fun s t => g (s * t)) (fun s _ => hb s)]
    calc
      (∑ s ∈ F, m.eval (fun t => g (s * t))) = ∑ _s ∈ F, m.eval g :=
        Finset.sum_congr rfl fun s _ => m.invariant s g hg
      _ = (F.card : ℝ) * m.eval g := by simp
  have hle := m.eval_mono (BoundedFunction.const ε)
    (BoundedFunction.sum F (fun s t => g (s * t)) (fun s _ => hb s)) (fun t => by
      simpa only [g, hmul] using hsum (A t y) (hL.2.2.1 t hy))
  rw [m.eval_const, heval] at hle
  change 0 < m.eval g
  by_contra hnot
  have hprod : (F.card : ℝ) * m.eval g ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_gt hnot)
  exact (not_le_of_gt hε) (hle.trans hprod)

/-- The strict positivity used for the ultrafilter distance-profile family. -/
theorem minimal_ultrafilter_mean_positive [Nonempty S]
    {L : Set (Ultrafilter S)} (hL : MinimalCompactAction (LeftTranslate (S := S)) L)
    (m : LeftInvariantMean S) {ω : Ultrafilter S} (hω : ω ∈ L)
    {f : Ultrafilter S → ℝ} (hf : Continuous f) (hn : ∀ η ∈ L, 0 ≤ f η)
    (hp : ∃ η ∈ L, 0 < f η) :
    0 < m.eval (fun s => f (LeftTranslate s ω)) :=
  hL.mean_positive continuous_leftTranslate leftTranslate_mul m hω hf hn hp

end Publication9
