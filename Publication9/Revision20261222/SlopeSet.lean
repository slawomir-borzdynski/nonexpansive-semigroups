module

public import Publication9.Revision20261222.ConvexCore
public import Publication9.Revision20261222.SubspaceProperty

/-! Zbiór nachyleń D z kroku 2 dowodu propozycji 5.2 (Main-2026-12-27.tex, wiersze 740–757). -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Dane kroków 3–4: zbiór wypukły K, w którym można wykonywać małe ruchy w kierunkach z
span D, oraz zbiór D w kuli jednostkowej, zawierający zero, którego każdy punkt jest dokładną
kombinacją wypukłą punktów D odległych o więcej niż ε (wzór (5.2)). -/
structure SlopeData (K D : Set X) (ε : ℝ) : Prop where
  convex : Convex ℝ K
  move : ∀ y ∈ K, ∀ z ∈ Submodule.span ℝ D, ∃ θ₀ : ℝ, 0 < θ₀ ∧
    ∀ θ ∈ Icc (0 : ℝ) θ₀, y + θ • z ∈ K
  zero_mem : (0 : X) ∈ D
  norm_le : ∀ v ∈ D, ‖v‖ ≤ 1
  split : ∀ v ∈ D, v ∈ convexHull ℝ {q ∈ D | ε < ‖q - v‖}
  pos : 0 < ε

/-- Niedentowalny zbiór w podprzestrzeni bez RNP, po przesunięciu i przeskalowaniu
(wiersze 743–744). -/
theorem exists_normalized_nondentable {V : Submodule ℝ X} [CompleteSpace V] (h : ¬ HasRNP V) :
    ∃ (A : Set X) (ε : ℝ), 0 < ε ∧ ε ≤ 1 / 2 ∧ A ⊆ V ∧ (0 : X) ∈ A ∧ (∀ a ∈ A, ‖a‖ ≤ 1 / 2) ∧
      ∀ a ∈ A, a ∈ closure (convexHull ℝ {u ∈ A | 3 * ε ≤ ‖u - a‖}) := by
  rw [rnp_iff_boundedSetDentability] at h
  unfold HasBoundedSetDentability at h
  push Not at h
  obtain ⟨B, ⟨x₀, hx₀⟩, M, hM, ε₀, hε₀, hB⟩ := h
  let c : ℝ := (4 * (M : ℝ) + 1)⁻¹
  have hc : 0 < c := by positivity
  let φ : V → X := fun v => c • ((v : X) - x₀)
  have hφ (v w : V) : ‖φ v - φ w‖ = c * ‖v - w‖ := by
    change ‖c • ((v : X) - x₀) - c • ((w : X) - x₀)‖ = _
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg hc.le]
    rfl
  have hφc : Continuous φ := by fun_prop
  refine ⟨φ '' B, min (c * ε₀ / 3) (1 / 2), lt_min (by positivity) (by norm_num),
    min_le_right _ _, ?_, ⟨x₀, hx₀, by simp [φ]⟩, ?_, ?_⟩
  · rintro _ ⟨v, -, rfl⟩
    exact V.smul_mem _ (V.sub_mem v.2 x₀.2)
  · rintro _ ⟨v, hv, rfl⟩
    have h1 : ‖φ v‖ = c * ‖v - x₀‖ := by
      have h2 := hφ v x₀
      have h3 : φ x₀ = 0 := by simp [φ]
      rwa [h3, sub_zero] at h2
    have h2 : ‖v - x₀‖ ≤ 2 * M := by linarith [norm_sub_le v x₀, hM v hv, hM x₀ hx₀]
    rw [h1, inv_mul_le_iff₀ (by positivity)]
    linarith
  · rintro _ ⟨x, hx, rfl⟩
    let T : Set X := {u ∈ φ '' B | 3 * min (c * ε₀ / 3) (1 / 2) ≤ ‖u - φ x‖}
    have hcv : Convex ℝ (closure (convexHull ℝ T)) := (convex_convexHull ℝ T).closure
    have hsub : closure (convexHull ℝ {y ∈ B | ε₀ ≤ ‖y - x‖}) ⊆
        φ ⁻¹' closure (convexHull ℝ T) := by
      refine closure_minimal (convexHull_min ?_ ?_) (isClosed_closure.preimage hφc)
      · rintro y ⟨hy, hyx⟩
        refine subset_closure (subset_convexHull ℝ T ⟨mem_image_of_mem φ hy, ?_⟩)
        rw [hφ]
        have h1 := min_le_left (c * ε₀ / 3) (1 / 2)
        have h2 := mul_le_mul_of_nonneg_left hyx hc.le
        linarith
      · intro v hv w hw s t hs ht hst
        have h1 := hcv hv hw hs ht hst
        have h2 : φ (s • v + t • w) = s • φ v + t • φ w := by
          change c • (((s • v + t • w : V) : X) - x₀) = _
          have h3 : (x₀ : X) = s • (x₀ : X) + t • (x₀ : X) := by rw [← add_smul, hst, one_smul]
          rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
          nth_rw 1 [h3]
          change _ = s • c • ((v : X) - x₀) + t • c • ((w : X) - x₀)
          module
        change φ (s • v + t • w) ∈ closure (convexHull ℝ T)
        rwa [h2]
    exact hsub (hB x hx)

/-- Dokładna kombinacja wypukła (5.2) po zagęszczeniu w gęstej podprzestrzeni
(wiersze 745–757). -/
theorem mem_convexHull_thickening {A : Set X} {Z : Submodule ℝ X} {ε : ℝ}
    (hAZ : A ⊆ closure (Z : Set X))
    (hA : ∀ a ∈ A, a ∈ closure (convexHull ℝ {u ∈ A | 3 * ε ≤ ‖u - a‖})) {v : X} (hv : v ∈ Z)
    {a : X} (ha : a ∈ A) (hva : ‖v - a‖ < ε) :
    v ∈ convexHull ℝ {q | (q ∈ Z ∧ ∃ u ∈ A, ‖q - u‖ < ε) ∧ ε < ‖q - v‖} := by
  let r := (ε - ‖v - a‖) / 4
  have hr : 0 < r := div_pos (sub_pos.mpr hva) (by norm_num)
  obtain ⟨c, hc, hac⟩ := Metric.mem_closure_iff.mp (hA a ha) r hr
  obtain ⟨ι, _, p, w, hp, -, hw, hs, hmean⟩ := eq_pos_convex_span_of_mem_convexHull hc
  have hp' (i : ι) := hp (mem_range_self i)
  choose u hu hpu using fun i => Metric.mem_closure_iff.mp (hAZ (hp' i).1) r hr
  let s := ∑ i, w i • u i
  have hsc : ‖c - s‖ ≤ r := by
    rw [← hmean, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ i, w i * r := Finset.sum_le_sum fun i _ => by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw i).le, ← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (hpu i).le (hw i).le
      _ = r := by rw [← Finset.sum_mul, hs, one_mul]
  rw [dist_eq_norm] at hac
  have h4 : 4 * r = ε - ‖v - a‖ := by change 4 * ((ε - ‖v - a‖) / 4) = _; ring
  have hq (i : ι) : ‖u i + (v - s) - p i‖ < ε := by
    have h1 : u i + (v - s) - p i = (u i - p i) + (v - a) + (a - c) + (c - s) := by abel
    have h2 : ‖u i - p i‖ < r := by
      rw [← dist_eq_norm, dist_comm]
      exact hpu i
    rw [h1]
    have h3 := norm_add_le ((u i - p i) + (v - a) + (a - c)) (c - s)
    have h5 := norm_add_le ((u i - p i) + (v - a)) (a - c)
    have h6 := norm_add_le (u i - p i) (v - a)
    linarith
  refine mem_convexHull_of_exists_fintype w (fun i => u i + (v - s)) (fun i => (hw i).le) hs
    (fun i => ⟨⟨?_, p i, (hp' i).1, hq i⟩, ?_⟩) ?_
  · exact Z.add_mem (hu i) (Z.sub_mem hv (Z.sum_mem fun j _ => Z.smul_mem _ (hu j)))
  · have h1 : p i - a = (u i + (v - s) - v) - (u i + (v - s) - p i) + (v - a) := by abel
    have h2 : 3 * ε ≤ ‖p i - a‖ := (hp' i).2
    rw [h1] at h2
    have h3 := norm_add_le ((u i + (v - s) - v) - (u i + (v - s) - p i)) (v - a)
    have h5 := norm_sub_le (u i + (v - s) - v) (u i + (v - s) - p i)
    linarith [hq i]
  · simp_rw [smul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, hs, one_smul]
    exact add_sub_cancel _ _

/-- Krok 2: gdy V(C) nie ma RNP, istnieją dane kroków 3–4 ze zbiorem K ⊆ C. -/
theorem exists_slopeData [CompleteSpace X] {C : Set X} (hn : C.Nonempty) (hcl : IsClosed C)
    (hC : Convex ℝ C) (h : ¬ HasRNP (differenceSpan C)) :
    ∃ (K D : Set X) (ε : ℝ), K ⊆ C ∧ K.Nonempty ∧ SlopeData K D ε := by
  obtain ⟨x, hx, hlim, -, hR⟩ := exists_small_sequence_not_hasRNP hn hC h one_pos
  let Z : Submodule ℝ X := Submodule.span ℝ (range fun n => x n - x 0)
  have hVZ : (differenceSpan (range x) : Set X) ⊆ closure (Z : Set X) := by
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨_, ⟨n, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    change x n - x k ∈ Z
    rw [← sub_sub_sub_cancel_right _ _ (x 0)]
    exact Z.sub_mem (Submodule.subset_span ⟨n, rfl⟩) (Submodule.subset_span ⟨k, rfl⟩)
  have : CompleteSpace (differenceSpan (range x)) :=
    (isClosed_differenceSpan (range x)).completeSpace_coe
  obtain ⟨A, ε, hε, hε2, hAV, hA0, hAn, hA⟩ := exists_normalized_nondentable hR
  let D : Set X := {q | q ∈ Z ∧ ∃ u ∈ A, ‖q - u‖ < ε}
  have hDZ : Submodule.span ℝ D ≤ Z := Submodule.span_le.mpr fun q hq => hq.1
  refine ⟨movableCore C Z, D, ε, movableCore_subset, ?_, ?_⟩
  · exact movableCore_nonempty hcl hC (fun n => hx (mem_range_self n))
      ((Metric.isBounded_range_of_tendsto x hlim).exists_norm_le.imp
        fun _ h n => h _ (mem_range_self n))
  · refine ⟨convex_movableCore hC, fun y hy z hz => exists_move_mem hC hy (hDZ hz),
      ⟨Z.zero_mem, 0, hA0, by simpa using hε⟩, fun v hv => ?_, fun v hv => ?_, hε⟩
    · obtain ⟨-, u, hu, huv⟩ := hv
      have h1 := norm_sub_norm_le v u
      linarith [hAn u hu]
    · obtain ⟨hvZ, a, ha, hva⟩ := hv
      exact mem_convexHull_thickening (hAV.trans hVZ) hA hvZ ha hva

end Publication9.Revision20261222
