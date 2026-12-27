module

public import Publication9.UnitIntervalVariation
public import Mathlib.Analysis.Convex.Topology

/-! Krzywe kawałkami afiniczne o nachyleniach w zadanym zbiorze, używane w §5
(Main-2026-12-27.tex, wiersze 671–788). Dowody o takich krzywych prowadzą dwie zasady:
relacja przechodnia na przedziałach, zachodząca między sąsiednimi punktami podziału
(`chain_finset`) albo na krótkich przedziałach (`chain_small`), zachodzi na każdym przedziale. -/

@[expose] public section
noncomputable section
open Set
open scoped ENNReal NNReal
namespace Publication9.Revision20261222

theorem chain_finset {r : ℝ → ℝ → Prop} {a b : ℝ} (S : Finset ℝ)
    (ht : ∀ s t u, a ≤ s → s < t → t < u → u ≤ b → r s t → r t u → r s u)
    (hl : ∀ s t, a ≤ s → s < t → t ≤ b → (∀ u ∈ S, u ∉ Ioo s t) → r s t) :
    ∀ s t, a ≤ s → s < t → t ≤ b → r s t := by
  classical
  have h (n : ℕ) : ∀ s t, a ≤ s → s < t → t ≤ b →
      (S.filter fun u => u ∈ Ioo s t).card ≤ n → r s t := by
    induction n with
    | zero =>
      intro s t hs hst htb hc
      refine hl s t hs hst htb fun u hu hm => ?_
      have h0 := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
      exact Finset.notMem_empty u (h0 ▸ Finset.mem_filter.mpr ⟨hu, hm⟩)
    | succ n ih =>
      intro s t hs hst htb hc
      by_cases hu : ∃ u ∈ S, u ∈ Ioo s t
      · obtain ⟨u, huS, hsu, hut⟩ := hu
        have hmem : u ∈ S.filter fun u => u ∈ Ioo s t :=
          Finset.mem_filter.mpr ⟨huS, hsu, hut⟩
        have h1 : (S.filter fun w => w ∈ Ioo s u).card <
            (S.filter fun u => u ∈ Ioo s t).card := by
          refine Finset.card_lt_card ⟨fun w hw => ?_, fun hsub => ?_⟩
          · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hw
            exact Finset.mem_filter.mpr ⟨h1, h2, h3.trans hut⟩
          · exact lt_irrefl u (Finset.mem_filter.mp (hsub hmem)).2.2
        have h2 : (S.filter fun w => w ∈ Ioo u t).card <
            (S.filter fun u => u ∈ Ioo s t).card := by
          refine Finset.card_lt_card ⟨fun w hw => ?_, fun hsub => ?_⟩
          · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hw
            exact Finset.mem_filter.mpr ⟨h1, hsu.trans h2, h3⟩
          · exact lt_irrefl u (Finset.mem_filter.mp (hsub hmem)).2.1
        exact ht s u t hs hsu hut htb (ih s u hs hsu (hut.le.trans htb) (by omega))
          (ih u t (hs.trans hsu.le) hut htb (by omega))
      · push Not at hu
        exact hl s t hs hst htb hu
  exact fun s t hs hst htb => h _ s t hs hst htb le_rfl

theorem chain_small {r : ℝ → ℝ → Prop} {a b θ : ℝ} (hθ : 0 < θ)
    (ht : ∀ s t u, a ≤ s → s < t → t < u → u ≤ b → r s t → r t u → r s u)
    (hl : ∀ s t, a ≤ s → s < t → t ≤ b → t - s ≤ θ → r s t) :
    ∀ s t, a ≤ s → s < t → t ≤ b → r s t := by
  have h (n : ℕ) : ∀ s t, a ≤ s → s < t → t ≤ b → t - s ≤ n * θ → r s t := by
    induction n with
    | zero =>
      intro s t _ hst _ hc
      rw [Nat.cast_zero, zero_mul] at hc
      linarith
    | succ n ih =>
      intro s t hs hst htb hc
      by_cases h1 : t - s ≤ θ
      · exact hl s t hs hst htb h1
      · push Not at h1
        rw [Nat.cast_succ] at hc
        exact ht s (s + θ) t hs (by linarith) (by linarith) htb
          (hl s (s + θ) hs (by linarith) (by linarith) (by linarith))
          (ih (s + θ) t (by linarith) (by linarith) htb (by linarith))
  intro s t hs hst htb
  obtain ⟨n, hn⟩ := exists_nat_ge ((t - s) / θ)
  exact h n s t hs hst htb ((div_le_iff₀ hθ).mp hn)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Krzywa γ jest na [a, b] kawałkami afiniczna, a jej nachylenia leżą w D: poza skończonym
zbiorem S punktów podziału, to znaczy na każdym przedziale [s, t] ⊆ [a, b] o wnętrzu
rozłącznym z S, krzywa jest afiniczna z jednym nachyleniem z D. -/
def AffinePieces (D : Set X) (a b : ℝ) (γ : ℝ → X) : Prop :=
  ∃ S : Finset ℝ, ∀ s t, a ≤ s → s < t → t ≤ b → (∀ u ∈ S, u ∉ Ioo s t) →
    ∃ v ∈ D, ∀ r ∈ Icc s t, γ r = γ s + (r - s) • v

variable {D D' : Set X} {a b c : ℝ} {γ γ' : ℝ → X}

theorem AffinePieces.mono (h : AffinePieces D a b γ) (hD : D ⊆ D') : AffinePieces D' a b γ := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S, fun s t hs hst ht hu => ?_⟩
  obtain ⟨v, hv, h⟩ := hS s t hs hst ht hu
  exact ⟨v, hD hv, h⟩

theorem AffinePieces.congr (h : AffinePieces D a b γ) (he : EqOn γ' γ (Icc a b)) :
    AffinePieces D a b γ' := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S, fun s t hs hst ht hu => ?_⟩
  obtain ⟨v, hv, h⟩ := hS s t hs hst ht hu
  refine ⟨v, hv, fun r hr => ?_⟩
  rw [he ⟨hs.trans hr.1, hr.2.trans ht⟩, he ⟨hs, hst.le.trans ht⟩, h r hr]

theorem AffinePieces.append (h1 : AffinePieces D a b γ) (h2 : AffinePieces D b c γ) :
    AffinePieces D a c γ := by
  classical
  obtain ⟨S, hS⟩ := h1
  obtain ⟨S', hS'⟩ := h2
  refine ⟨insert b (S ∪ S'), fun s t hs hst ht hu => ?_⟩
  have hb : ¬ (s < b ∧ b < t) := hu b (Finset.mem_insert_self _ _)
  rcases le_or_gt t b with h | h
  · exact hS s t hs hst h fun u hm => hu u (Finset.mem_insert_of_mem (Finset.mem_union_left _ hm))
  · exact hS' s t (not_lt.mp fun h3 => hb ⟨h3, h⟩) hst ht
      fun u hm => hu u (Finset.mem_insert_of_mem (Finset.mem_union_right _ hm))

theorem affinePieces_line {v : X} (hv : v ∈ D) (x : X) (c : ℝ) :
    AffinePieces D a b fun t => x + (t - c) • v := by
  refine ⟨∅, fun s t _ _ _ _ => ⟨v, hv, fun r _ => ?_⟩⟩
  module

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- Sklejenie dwóch krzywych o wspólnej wartości w punkcie b. -/
theorem exists_glue {γ₁ γ₂ : ℝ → X} (h : γ₁ b = γ₂ b) (a c : ℝ) :
    ∃ γ : ℝ → X, EqOn γ γ₁ (Icc a b) ∧ EqOn γ γ₂ (Icc b c) := by
  classical
  refine ⟨fun t => if t ≤ b then γ₁ t else γ₂ t, fun t ht => ?_, fun t ht => ?_⟩
  · exact ite_eq_left ht.2
  · by_cases hb : t ≤ b
    · have he : t = b := le_antisymm hb ht.1
      subst he
      exact (ite_eq_left le_rfl).trans h
    · exact ite_eq_right hb

/-- Krzywa o nachyleniach z Q, której średnie nachylenie jest równe q ∈ co Q. -/
theorem exists_affinePieces_of_mem_convexHull {Q : Set X} {q : X} (hq : q ∈ convexHull ℝ Q) :
    ∀ a b : ℝ, a < b → ∀ x : X,
      ∃ η : ℝ → X, AffinePieces Q a b η ∧ η a = x ∧ η b = x + (b - a) • q := by
  refine convexHull_min (t := {q | ∀ a b : ℝ, a < b → ∀ x : X,
    ∃ η : ℝ → X, AffinePieces Q a b η ∧ η a = x ∧ η b = x + (b - a) • q}) ?_ ?_ hq
  · intro v hv a b _ x
    exact ⟨fun t => x + (t - a) • v, affinePieces_line hv x a, by simp, rfl⟩
  · intro q₁ h₁ q₂ h₂ s t hs ht hst a b hab x
    rcases hs.eq_or_lt with rfl | hs
    · rw [zero_add] at hst
      subst hst
      simpa using h₂ a b hab x
    rcases ht.eq_or_lt with rfl | ht
    · rw [add_zero] at hst
      subst hst
      simpa using h₁ a b hab x
    have hba : 0 < b - a := sub_pos.mpr hab
    let c := a + s * (b - a)
    have hac : a < c := lt_add_of_pos_right _ (mul_pos hs hba)
    have hcb : c < b := by
      have h3 : 0 < t * (b - a) := mul_pos ht hba
      have h4 : c = b - t * (b - a) := by
        change a + s * (b - a) = _
        linear_combination (b - a) * hst
      linarith
    obtain ⟨η₁, h1, h1a, h1b⟩ := h₁ a c hac x
    obtain ⟨η₂, h2, h2a, h2b⟩ := h₂ c b hcb (x + (c - a) • q₁)
    obtain ⟨η, he1, he2⟩ := exists_glue (h1b.trans h2a.symm) a b
    refine ⟨η, (h1.congr he1).append (h2.congr he2), ?_, ?_⟩
    · rw [he1 ⟨le_rfl, hac.le⟩, h1a]
    · rw [he2 ⟨hcb.le, le_rfl⟩, h2b]
      have h5 : c - a = (b - a) * s := by change a + s * (b - a) - a = _; ring
      have h6 : b - c = (b - a) * t := by
        change b - (a + s * (b - a)) = _
        linear_combination (a - b) * hst
      rw [h5, h6]
      module

/-- Nachylenia o normie ≤ M dają stałą Lipschitza M. -/
theorem AffinePieces.norm_sub_le (h : AffinePieces D a b γ) {M : ℝ} (hD : ∀ v ∈ D, ‖v‖ ≤ M)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) : ‖γ t - γ s‖ ≤ M * (t - s) := by
  rcases hst.eq_or_lt with rfl | hst
  · simp
  obtain ⟨S, hS⟩ := h
  refine chain_finset (r := fun s t => ‖γ t - γ s‖ ≤ M * (t - s)) S ?_ ?_ s t hs hst ht
  · intro s t u _ _ _ _ h1 h2
    calc ‖γ u - γ s‖ = ‖(γ u - γ t) + (γ t - γ s)‖ := by rw [sub_add_sub_cancel]
      _ ≤ M * (u - t) + M * (t - s) := norm_add_le_of_le h2 h1
      _ = M * (u - s) := by ring
  · intro s t hs hst ht hu
    obtain ⟨v, hv, h⟩ := hS s t hs hst ht hu
    rw [h t ⟨hst.le, le_rfl⟩, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr hst.le), mul_comm]
    exact mul_le_mul_of_nonneg_right (hD v hv) (sub_nonneg.mpr hst.le)

theorem AffinePieces.lipschitzOnWith (h : AffinePieces D a b γ) {M : ℝ≥0}
    (hD : ∀ v ∈ D, ‖v‖ ≤ M) : LipschitzOnWith M γ (Icc a b) := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  rcases le_total s t with hst | hst
  · rw [dist_comm, dist_eq_norm, dist_comm s, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact h.norm_sub_le hD hs.1 hst ht.2
  · rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact h.norm_sub_le hD ht.1 hst hs.2

omit [NormedSpace ℝ X] in
/-- Oszacowanie wahania z dołu przez przyrosty na kawałkach. -/
theorem le_eVariationOn_of_pieces {g : ℝ → X} {ε : ℝ} (hε : 0 ≤ ε) (S : Finset ℝ)
    (h : ∀ s t, a ≤ s → s < t → t ≤ b → (∀ u ∈ S, u ∉ Ioo s t) → ε * (t - s) ≤ ‖g t - g s‖)
    (hab : a < b) : ENNReal.ofReal (ε * (b - a)) ≤ eVariationOn g (Icc a b) := by
  refine chain_finset (r := fun s t => ENNReal.ofReal (ε * (t - s)) ≤ eVariationOn g (Icc s t))
    S ?_ ?_ a b le_rfl hab le_rfl
  · intro s t u _ hst htu _ h1 h2
    have h3 := eVariationOn.Icc_add_Icc g (s := univ) hst.le htu.le (mem_univ t)
    rw [univ_inter, univ_inter, univ_inter] at h3
    rw [← h3]
    calc _ = ENNReal.ofReal (ε * (t - s)) + ENNReal.ofReal (ε * (u - t)) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hε (by linarith)) (mul_nonneg hε (by linarith))]
          congr 1
          ring
      _ ≤ _ := add_le_add h1 h2
  · intro s t hs hst ht hu
    refine (ENNReal.ofReal_le_ofReal (h s t hs hst ht hu)).trans ?_
    rw [← dist_eq_norm, ← edist_dist]
    exact eVariationOn.edist_le g ⟨hst.le, le_rfl⟩ ⟨le_rfl, hst.le⟩

omit [NormedSpace ℝ X] in
/-- Oszacowanie wahania z góry przez funkcję kontrolującą przyrosty. -/
theorem eVariationOn_le_of_control {g : ℝ → X} {Φ : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖g t - g s‖ ≤ Φ t - Φ s) :
    eVariationOn g (Icc a b) ≤ ENNReal.ofReal (Φ b - Φ a) := by
  have hm : MonotoneOn Φ (Icc a b) := fun s hs t ht hst =>
    sub_nonneg.mp ((norm_nonneg _).trans (h s t hs.1 hst ht.2))
  have h1 : eVariationOn g (Icc a b) ≤ eVariationOn Φ (Icc a b) := by
    refine iSup_mono fun p => Finset.sum_le_sum fun i _ => ?_
    have h2 := h _ _ (p.2.2.2 i).1 (p.2.2.1 (Nat.le_succ i)) (p.2.2.2 (i + 1)).2
    rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (h2.trans (le_abs_self _))
  refine h1.trans ?_
  have h2 := hm.eVariationOn_eq (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [inter_self] at h2
  exact h2.le

end Publication9.Revision20261222
