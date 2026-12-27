module

public import Publication9.AdaptiveTools

/-! Successive legal choices and a triangular family of scalar tests. -/

@[expose] public section

noncomputable section
open Set
open scoped BigOperators

namespace Publication9
namespace AdaptiveAveraging

variable {X B : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Stage (z : B → X) (L : Set (List B)) (x : X) (ε : ℝ) (n : ℕ) where
  b : Fin n → B
  f : Fin n → StrongDual ℝ X
  legal : List.ofFn b ∈ L
  positive : ∀ i, 0 < ‖f i‖
  separates : ∀ i j, j ≤ i → ε / 2 * ‖f i‖ ≤ f i (z (b j) - x)
  small : ∀ i j, i < j → |f i (z (b j) - x)| ≤ ε / 4 * ‖f i‖

theorem extend_stage (z : B → X) (L : Set (List B)) (x : X) (ε : ℝ)
    (hε : 0 < ε)
    (hnext : ∀ l ∈ L, x ∈ WeakClosure {y | ∃ b, l ++ [b] ∈ L ∧ z b = y})
    (havoid : ∀ {n : ℕ} (b : Fin n → B), List.ofFn b ∈ L →
      ∀ y ∈ convexHull ℝ (range (z ∘ b)), ε ≤ ‖y - x‖)
    {n : ℕ} (p : Stage z L x ε n) :
    ∃ q : Stage z L x ε (n + 1),
      ∀ i : Fin n, q.b i.castSucc = p.b i ∧ q.f i.castSucc = p.f i := by
  obtain ⟨b, hb, hsmall⟩ := exists_next_with_small_tests z L x (List.ofFn p.b)
    (hnext _ p.legal) p.f (fun i => ε / 4 * ‖p.f i‖)
    (fun i => mul_pos (by linarith) (p.positive i))
  let b' : Fin (n + 1) → B := Fin.snoc p.b b
  have hlegal : List.ofFn b' ∈ L := by
    simpa only [List.ofFn_succ_last, b', Fin.snoc_castSucc, Fin.snoc_last] using hb
  obtain ⟨f, hf, hsep⟩ := separator_of_avoids_ball
    (convexHull ℝ (range (z ∘ b')))
    ⟨z (b' 0), subset_convexHull ℝ _ ⟨0, rfl⟩⟩
    (convex_convexHull ℝ _) x ε hε (havoid b' hlegal)
  let f' : Fin (n + 1) → StrongDual ℝ X := Fin.snoc p.f f
  have hpos : ∀ i, 0 < ‖f' i‖ := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [f', Fin.snoc_last] using hf
    · simpa only [f', Fin.snoc_castSucc] using p.positive j
  have hseparates : ∀ i j : Fin (n + 1), j ≤ i →
      ε / 2 * ‖f' i‖ ≤ f' i (z (b' j) - x) := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · intro j _
      simpa only [f', Fin.snoc_last] using
        hsep (z (b' j)) (subset_convexHull ℝ _ ⟨j, rfl⟩)
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · intro hij
        have hi := i.isLt
        change n ≤ i.val at hij
        omega
      · intro hij
        simpa only [f', b', Fin.snoc_castSucc] using p.separates i j hij
  have hsmall' : ∀ i j : Fin (n + 1), i < j →
      |f' i (z (b' j) - x)| ≤ ε / 4 * ‖f' i‖ := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · intro j hij
      have hj := j.isLt
      change n < j.val at hij
      omega
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · intro _
        simpa only [f', b', Fin.snoc_castSucc, Fin.snoc_last] using (hsmall i).le
      · intro hij
        simpa only [f', b', Fin.snoc_castSucc] using p.small i j hij
  refine ⟨⟨b', f', hlegal, hpos, hseparates, hsmall'⟩, ?_⟩
  intro i
  constructor <;> simp only [b', f', Fin.snoc_castSucc]

theorem exists_triangular_sequence (z : B → X) (L : Set (List B))
    (hempty : [] ∈ L) (x : X) (ε : ℝ) (hε : 0 < ε)
    (hnext : ∀ l ∈ L, x ∈ WeakClosure {y | ∃ b, l ++ [b] ∈ L ∧ z b = y})
    (havoid : ∀ {n : ℕ} (b : Fin n → B), List.ofFn b ∈ L →
      ∀ y ∈ convexHull ℝ (range (z ∘ b)), ε ≤ ‖y - x‖) :
    ∃ (b : ℕ → B) (f : ℕ → StrongDual ℝ X),
      (∀ n, List.ofFn (fun i : Fin n => b i) ∈ L) ∧
      (∀ i, 0 < ‖f i‖) ∧
      (∀ i j, j ≤ i → ε / 2 * ‖f i‖ ≤ f i (z (b j) - x)) ∧
      (∀ i j, i < j → |f i (z (b j) - x)| ≤ ε / 4 * ‖f i‖) := by
  classical
  let initial : Stage z L x ε 0 :=
    ⟨Fin.elim0, Fin.elim0, by simpa using hempty,
      (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), (fun i => Fin.elim0 i)⟩
  let next (n : ℕ) (p : Stage z L x ε n) : Stage z L x ε (n + 1) :=
    Classical.choose (extend_stage z L x ε hε hnext havoid p)
  let run : (n : ℕ) → Stage z L x ε n :=
    fun n => Nat.rec initial (fun n p => next n p) n
  have hstep (n : ℕ) (i : Fin n) :
      (run (n + 1)).b i.castSucc = (run n).b i ∧
      (run (n + 1)).f i.castSucc = (run n).f i :=
    Classical.choose_spec (extend_stage z L x ε hε hnext havoid (run n)) i
  let b : ℕ → B := fun n => (run (n + 1)).b (Fin.last n)
  let f : ℕ → StrongDual ℝ X := fun n => (run (n + 1)).f (Fin.last n)
  have hb (n : ℕ) : ∀ i : Fin n, (run n).b i = b i := by
    induction n with
    | zero => exact fun i => Fin.elim0 i
    | succ n ih =>
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rfl
      · exact (hstep n j).1.trans (ih j)
  have hf (n : ℕ) : ∀ i : Fin n, (run n).f i = f i := by
    induction n with
    | zero => exact fun i => Fin.elim0 i
    | succ n ih =>
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rfl
      · exact (hstep n j).2.trans (ih j)
  refine ⟨b, f, ?_, ?_, ?_, ?_⟩
  · intro n
    have heq : (run n).b = fun i : Fin n => b i := funext (hb n)
    simpa only [heq] using (run n).legal
  · intro i
    exact (run (i + 1)).positive (Fin.last i)
  · intro i j hji
    have hh := (run (i + 1)).separates (Fin.last i) ⟨j, by omega⟩ hji
    simpa only [hf, hb, Fin.val_last] using hh
  · intro i j hij
    have hh := (run (j + 1)).small ⟨i, by omega⟩ (Fin.last j) hij
    simpa only [hf, hb, Fin.val_last] using hh

end AdaptiveAveraging
end Publication9
