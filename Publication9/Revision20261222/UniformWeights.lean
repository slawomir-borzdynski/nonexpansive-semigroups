module

public import Publication9.Revision20261222.IncrementTrees

/-! Lemat 3.5, wiersze 335–340 w Main-2026-12-22.tex.
Wybór zbioru ultrafiltru przed wyborem wag i liczby składników. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Jednostajność w argumencie y pozwala wybrać jeden zbiór filtru dla
całego zwartego zbioru parametrów, z uwzględnieniem wyrazu stałego. -/
theorem eventually_uniform_score {W Y : Type} [TopologicalSpace W] [CompactSpace W]
    {p : Filter Y} (f : W → Y → E) (a : W → ℝ) (g : StrongDual ℝ E)
    (hf : ∀ w, TendstoUniformly f (f w) (𝓝 w)) (ha : Continuous a)
    {ε : ℝ} (he : 0 < ε) (h : ∀ w, ∀ᶠ y in p, g (f w y) - a w < ε / 2) :
    ∀ᶠ y in p, ∀ w, g (f w y) - a w < ε := by
  have local_bound (w : W) : ∃ U ∈ 𝓝 w, ∀ v ∈ U, ∀ y, g (f w y) - a w < ε / 2 →
      g (f v y) - a v < ε := by
    have hu := g.uniformContinuous.comp_tendstoUniformly (hf w)
    have h₁ := Metric.tendstoUniformly_iff.mp hu (ε / 4) (by positivity)
    have h₂ := Metric.tendsto_nhds.mp (ha.tendsto w) (ε / 4) (by positivity)
    refine ⟨_, h₁.and h₂, ?_⟩
    intro v hv y hy
    have hleft := (abs_lt.mp (show |g (f w y) - g (f v y)| < ε / 4 by
      simpa only [Real.dist_eq, Function.comp_apply] using hv.1 y)).1
    have hright := (abs_lt.mp (show |a v - a w| < ε / 4 by
      simpa only [Real.dist_eq] using hv.2)).1
    linarith
  choose U hU hloc using local_bound
  have hcov : (univ : Set W) ⊆ ⋃ w, interior (U w) :=
    fun w _ => mem_iUnion.mpr ⟨w, mem_interior_iff_mem_nhds.mpr (hU w)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_interior) hcov
  filter_upwards [(eventually_all_finset t).mpr (fun w _ => h w)] with y hy v
  obtain ⟨w, hw, hv⟩ := mem_iUnion₂.mp (ht (mem_univ v))
  exact hloc w v (interior_subset hv) y (hy w hw)

namespace IncrementRepresentation
variable {S X : Type} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} {T : NonexpansiveAction S C} {A : S → Set X} {L : S → Set (Ultrafilter C)}
    {s : S} {Q : C → E} {g : SliceScore E} {ν : Ultrafilter C} {ε : ℝ}
    (D : IncrementRepresentation L Q) (hc : Convex ℝ C)
    (hb : Bornology.IsBounded C) (hL : ProfileFamily T A L)
    (he : Escapes L s Q)
    (hν : ∀ P ∈ increments E L s, ∃ z, WeakTendsto P (ν : Filter C) z ∧ g z ≤ 0)

include hb hL he hν in
theorem eventually_weights {n : ℕ} (x : Fin n → C) (i : Fin n) (hε : 0 < ε) :
    ∀ᶠ y in (ν : Filter C), ∀ w : Weights n, w.val i * g (D.piece hc w x i y) < ε := by
  let : CompactSpace (Weights n) := by
    refine isCompact_iff_compactSpace.mp (show IsCompact
      {v : Fin n → ℝ | (∀ j, 0 ≤ v j) ∧ ∑ j, v j = 1} from ?_)
    refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · have hpos : IsClosed {v : Fin n → ℝ | ∀ j, 0 ≤ v j} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
      have hs : Continuous (fun v : Fin n → ℝ => ∑ j, v j) := by
        apply continuous_finsetSum
        exact fun j _ => continuous_apply j
      exact hpos.inter (isClosed_eq hs continuous_const)
    · intro v hv
      refine ⟨hv.1, fun j => ?_⟩
      exact (Finset.single_le_sum (f := v) (fun k _ => hv.1 k) (Finset.mem_univ j)).trans_eq hv.2
  let f (w : Weights n) (y : C) := w.val i • D.piece hc w x i y
  let a (w : Weights n) := w.val i * g.level
  have ha : Continuous a := ((continuous_apply i).comp continuous_subtype_val).mul continuous_const
  have hf (w : Weights n) : TendstoUniformly f (f w) (𝓝 w) :=
    UniformFun.tendsto_iff_tendstoUniformly.mp ((D.continuous_piece hc x i hb).tendsto w)
  have heq (w : Weights n) (y : C) :
      g.lin (f w y) - a w = w.val i * g (D.piece hc w x i y) := by
    unfold f a
    rw [map_smul, smul_eq_mul, ← mul_sub]
  have h (w : Weights n) : ∀ᶠ y in (ν : Filter C), g.lin (f w y) - a w < ε / 2 := by
    obtain ⟨z, hz, hle⟩ := hν _ (D.piece_mem hc w x i hL he)
    have ht : Tendsto (fun y => g (D.piece hc w x i y)) (ν : Filter C) (𝓝 (g z)) :=
      (g.weak.tendsto _).comp hz
    have hl := mul_nonpos_of_nonneg_of_nonpos (w.property.1 i) hle
    filter_upwards [(ht.const_mul (w.val i)).eventually
      (gt_mem_nhds (hl.trans_lt (half_pos hε)))] with y hy
    rwa [heq]
  filter_upwards [eventually_uniform_score f a g.lin hf ha hε h] with y hy w
  rw [← heq]
  exact hy w

/-- Przepisujemy wagi do i włącznie i dopisujemy brakującą masę. -/
theorem complete_weights {n m : ℕ} (w : Weights n) (i : Fin n) (hi : i.val = m) :
    ∃ v : Weights (m + 2), ∀ (j : Fin n) (k : Fin (m + 2)),
      j.val = k.val → j ≤ i → w.val j = v.val k := by
  let e : Fin (m+1) ↪ Fin n :=
    ⟨fun j => ⟨j.val, by omega⟩, fun _ _ h => Fin.ext (congrArg (fun z : Fin n => z.val) h)⟩
  let a (j : Fin (m+1)) := w.val (e j)
  have ha : ∑ j, a j ≤ 1 := by
    have hm := mass_le w (Finset.univ.map e)
    rw [Finset.sum_map] at hm
    exact hm
  let v : Fin (m+2) → ℝ := Fin.snoc a (1 - ∑ j, a j)
  have hv : (∀ k, 0 ≤ v k) ∧ ∑ k, v k = 1 := by
    constructor
    · intro k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simpa only [v, Fin.snoc_last] using sub_nonneg.mpr ha
      · simpa only [v, Fin.snoc_castSucc] using w.property.1 (e j)
    · rw [Fin.sum_univ_castSucc]
      simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
      rw [add_comm, sub_add_cancel]
  refine ⟨⟨v, hv⟩, ?_⟩
  intro j k hjk hj
  let r : Fin (m+1) := ⟨j.val, by omega⟩
  have he : e r = j := Fin.ext rfl
  have hk : k = r.castSucc := Fin.ext hjk.symm
  change w.val j = v k
  rw [hk]
  simp only [v, Fin.snoc_castSucc, a, he]

/-- Po historii l nierówność ma obowiązywać dla każdej kombinacji, której
pierwsze l.length punktów jest zapisane w l. -/
def historySet (D : IncrementRepresentation L Q) (hc : Convex ℝ C) (g : SliceScore E)
    (l : List C) (ε : ℝ) : Set C :=
  {y | ∀ (n : ℕ) (w : Weights n) (x : Fin n → C) (i : Fin n), i.val = l.length →
    (∀ j : Fin n, j < i → l[j.val]? = some (x j)) →
    w.val i * g (D.piece hc w x i y) < ε}

include hb hL he hν in
theorem historySet_mem (l : List C) (hε : 0 < ε) :
    D.historySet hc g l ε ∈ ν := by
  let : Nonempty C := nonempty_of_neBot (ν : Filter C)
  let p (k : Fin (l.length + 2)) : C := l[k.val]?.getD (Classical.arbitrary C)
  let u : Fin (l.length + 2) := ⟨l.length, by omega⟩
  have ht := D.eventually_weights hc hb hL he hν p u hε
  refine mem_of_superset ht ?_
  intro y hy n w x i hi hx
  obtain ⟨v, hv⟩ := complete_weights w i hi
  have hp (j : Fin n) (k : Fin (l.length + 2)) (hjk : j.val = k.val) (hj : j < i) :
      x j = p k := by
    unfold p
    rw [← hjk, hx j hj]
    rfl
  rw [D.piece_congr hc w x i v p u hi hv hp, hv i u hi le_rfl]
  exact hy v

end IncrementRepresentation

end Publication9.Revision20261222
