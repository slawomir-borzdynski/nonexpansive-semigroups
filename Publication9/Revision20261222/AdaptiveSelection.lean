module

public import Publication9.Basic

/-! Lemat 3.4 z Main-2026-12-22.tex (wiersze 267–281).
Motywacja wyboru adaptacyjnego jak w artykule (OpenAI2026, ExactRNP2026).
Historia ma porządek chronologiczny, pierwszy punkt ma indeks 0. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Skończona rodzina z kuli dualnej normująca V z dokładnością do czynnika 2. -/
theorem exists_finite_norming (V : Submodule ℝ X) [FiniteDimensional ℝ V] :
    ∃ Γ : Finset (StrongDual ℝ X), (∀ f ∈ Γ, ‖f‖ ≤ 1) ∧
      ∀ v ∈ V, ∃ f ∈ Γ, ‖v‖ ≤ 2 * ‖f v‖ := by
  classical
  let := FiniteDimensional.proper_real V
  choose f hf he using fun v : V => exists_dual_vector'' ℝ (v : X)
  let U (v : V) := {w : V | 1 < 2 * ‖f v w‖}
  have ho : ∀ v, IsOpen (U v) := fun v =>
    isOpen_lt continuous_const (continuous_const.mul
      (((f v).continuous.comp continuous_subtype_val).norm))
  have hc : Metric.sphere (0 : V) 1 ⊆ ⋃ v, U v := by
    intro w hw
    refine mem_iUnion.mpr ⟨w, ?_⟩
    have hw' : ‖(w : X)‖ = 1 := by
      change ‖w‖ = 1
      simpa only [Metric.mem_sphere, dist_zero_right] using hw
    change (1 : ℝ) < 2 * ‖f w w‖
    rw [he, hw']
    norm_num
  obtain ⟨t, ht⟩ := (isCompact_sphere (0 : V) 1).elim_finite_subcover U ho hc
  refine ⟨insert 0 (t.image f), ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · simp
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hg
    exact hf v
  intro v hv
  by_cases h : v = 0
  · exact ⟨0, Finset.mem_insert_self _ _, by simp [h]⟩
  have hp := norm_pos_iff.mpr h
  let w : V := ‖v‖⁻¹ • (⟨v, hv⟩ : V)
  have hw : w ∈ Metric.sphere (0 : V) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖‖v‖⁻¹ • (⟨v, hv⟩ : V)‖ = 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hp.le]
    exact inv_mul_cancel₀ hp.ne'
  obtain ⟨a, ha, hw'⟩ := mem_iUnion₂.mp (ht hw)
  refine ⟨f a, Finset.mem_insert_of_mem (Finset.mem_image_of_mem f ha), ?_⟩
  change (1 : ℝ) < 2 * ‖f a (‖v‖⁻¹ • v)‖ at hw'
  rw [map_smul, norm_smul, norm_inv, Real.norm_of_nonneg hp.le,
    mul_left_comm, inv_mul_eq_div] at hw'
  exact (one_lt_div hp).mp hw' |>.le

namespace Selection

def span (u : ι → X) (x : X) (l : List ι) : Submodule ℝ X :=
  Submodule.span ℝ ((fun i => u i - x) '' {i | i ∈ l})

instance (u : ι → X) (x : X) (l : List ι) : FiniteDimensional ℝ (span u x l) := by
  exact Module.Finite.span_of_finite ℝ (l.finite_toSet.image _)

variable {u : ι → X} {x : X} {p : Filter ι} {K : Set X}

/-- Przy wyborze pamiętamy funkcjonały ze wszystkich prefiksów. -/
theorem choose_sequence [p.NeBot] (hx : WeakTendsto u p x)
    (H : List ι → Set ι) (hH : ∀ l, H l ∈ p) (Γ : List ι → Finset (StrongDual ℝ X)) :
    ∃ b : ℕ → ι, (∀ n, b n ∈ H ((List.range n).map b)) ∧
      ∀ k, ∀ f ∈ Γ ((List.range k).map b),
        Tendsto (fun n => f (u (b n) - x)) atTop (𝓝 0) := by
  have good (l : List ι) : ∃ i ∈ H l, ∀ k ∈ Finset.range (l.length + 1),
      ∀ f ∈ Γ (l.take k), ‖f (u i - x)‖ < (1/2 : ℝ) ^ l.length := by
    apply Eventually.exists (f := p)
    apply (show ∀ᶠ i in p, i ∈ H l from hH l).and
    refine (eventually_all_finset _).mpr fun k _ =>
      (eventually_all_finset _).mpr fun f _ => ?_
    have hf : Tendsto (fun i => f (u i)) p (𝓝 (f x)) :=
      (WeakBilin.eval_continuous (topDualPairing ℝ X).flip f).continuousAt.tendsto.comp hx
    simpa only [dist_eq_norm, map_sub] using
      Metric.tendsto_nhds.mp hf ((1/2 : ℝ) ^ l.length) (by positivity)
  choose next hm hg using good
  let L : ℕ → List ι := Nat.rec [] (fun _ l => l ++ [next l])
  let b := fun n => next (L n)
  have pref (n : ℕ) : (List.range n).map b = L n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, ih]
      rfl
  have step (n : ℕ) : b n ∈ H ((List.range n).map b) ∧
      ∀ k ∈ Finset.range (n + 1), ∀ f ∈ Γ (((List.range n).map b).take k),
        ‖f (u (b n) - x)‖ < (1/2 : ℝ) ^ n := by
    rw [pref n]
    have len : (L n).length = n := by rw [← pref n, List.length_map, List.length_range]
    exact ⟨hm _, by simpa only [len, b] using hg (L n)⟩
  refine ⟨b, fun n => (step n).1, ?_⟩
  intro k f hf
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
    (by norm_num) (by norm_num)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop k, hlim.eventually (gt_mem_nhds hε)] with n hn he
  rw [dist_zero_right]
  apply lt_trans _ (show (1/2 : ℝ) ^ n < ε from he)
  apply (step n).2 k (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) f
  rwa [← List.map_take, List.take_range, min_eq_left hn]

/-- Każdy słaby punkt skupienia różnic należy do domknięcia sumy rosnących
rozpiętości i zeruje wszystkie funkcjonały wybrane na tych rozpiętościach. -/
theorem converge (hK : WeaklyCompact K) (hu : ∀ i, u i ∈ K) (b : ℕ → ι)
    (Γ : List ι → Finset (StrongDual ℝ X)) (hΓ : ∀ l, ∀ f ∈ Γ l, ‖f‖ ≤ 1)
    (hn : ∀ l, ∀ v ∈ span u x l, ∃ f ∈ Γ l, ‖v‖ ≤ 2 * ‖f v‖)
    (ht : ∀ k, ∀ f ∈ Γ ((List.range k).map b),
      Tendsto (fun n => f (u (b n) - x)) atTop (𝓝 0)) :
    WeakTendsto (u ∘ b) atTop x := by
  let W := toWeakSpace ℝ X
  let V (n : ℕ) := span u x ((List.range n).map b)
  have mono : Monotone (fun n => (V n : Set X)) := by
    intro m n h
    apply SetLike.coe_subset_coe.mpr
    apply Submodule.span_mono
    apply image_mono
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr ((List.mem_range.mp hj).trans_le h), rfl⟩
  let D := ⋃ n, (V n : Set X)
  have hc : Convex ℝ D := mono.directed_le.convex_iUnion fun n => (V n).convex
  change Tendsto (fun n => W (u (b n))) atTop (𝓝 (W x))
  apply (show IsCompact (W '' K) from hK).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => ⟨_, hu (b n), rfl⟩)
  rintro _ ⟨y, _, rfl⟩ hy
  have hd : MapClusterPt (W (y - x)) atTop (fun n => W (u (b n) - x)) := by
    simp only [map_sub]
    exact hy.continuousAt_comp (continuous_id.sub continuous_const).continuousAt
  have hmem : y - x ∈ closure D := by
    have hw : W (y - x) ∈ closure (W '' D) := by
      apply isClosed_closure.mem_of_mapClusterPt hd
      refine Eventually.of_forall fun n => subset_closure ⟨_, ?_, rfl⟩
      apply mem_iUnion.mpr
      refine ⟨n+1, Submodule.subset_span ?_⟩
      exact ⟨b n, List.mem_map.mpr ⟨n, List.mem_range.mpr n.lt_succ_self, rfl⟩, rfl⟩
    rw [show W = toWeakSpace ℝ X from rfl, ← hc.toWeakSpace_closure ℝ] at hw
    obtain ⟨v, hv, heq⟩ := hw
    exact W.injective heq ▸ hv
  have he : D ⊆ {v : X | ‖v‖ ≤ 2 * ‖v - (y - x)‖} := by
    intro v hv
    obtain ⟨n, hn'⟩ := mem_iUnion.mp hv
    obtain ⟨f, hf, hfv⟩ := hn _ v hn'
    have hzero : f (y - x) = 0 := by
      have hf' := hd.continuousAt_comp
        (WeakBilin.eval_continuous (topDualPairing ℝ X).flip f).continuousAt
      exact eq_of_nhds_neBot (ClusterPt.mono hf' (ht n f hf))
    have hb := (f.le_opNorm (v - (y - x))).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hΓ _ f hf))
    rw [map_sub, hzero, sub_zero] at hb
    exact hfv.trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  have hclosed : IsClosed {v : X | ‖v‖ ≤ 2 * ‖v - (y - x)‖} :=
    isClosed_le continuous_norm (continuous_const.mul (continuous_id.sub continuous_const).norm)
  have hz : ‖y - x‖ ≤ 2 * ‖y - x - (y - x)‖ := closure_minimal he hclosed hmem
  rw [sub_self, norm_zero, mul_zero] at hz
  exact congrArg W (sub_eq_zero.mp (norm_le_zero_iff.mp hz))

end Selection

/-- Lemat 3.4 dla obrazu dowolnego filtru właściwego. Warunki dotyczą
indeksów, więc wybór zachowuje także dane niewidoczne w obrazie. -/
theorem weakly_convergent_selection {u : ι → X} {K : Set X} {x : X} {p : Filter ι}
    [p.NeBot] (hK : WeaklyCompact K) (hu : ∀ i, u i ∈ K) (hx : WeakTendsto u p x)
    (H : List ι → Set ι) (hH : ∀ l, H l ∈ p) :
    ∃ b : ℕ → ι, (∀ n, b n ∈ H ((List.range n).map b)) ∧ WeakTendsto (u ∘ b) atTop x := by
  choose Γ hΓ hn using fun l => exists_finite_norming (Selection.span u x l)
  obtain ⟨b, hb, ht⟩ := Selection.choose_sequence hx H hH Γ
  exact ⟨b, hb, Selection.converge hK hu b Γ hΓ hn ht⟩

/-- Lemat 3.4 w sformułowaniu z artykułu. -/
theorem adaptive_selection {K : Set X} {x : X} (hK : WeaklyCompact K) (ν : Ultrafilter K)
    (hx : WeakTendsto (fun a : K => (a : X)) (ν : Filter K) x)
    (H : List K → Set K) (hH : ∀ l, H l ∈ ν) :
    ∃ b : ℕ → K, (∀ n, b n ∈ H ((List.range n).map b)) ∧
      WeakTendsto (fun n => (b n : X)) atTop x :=
  weakly_convergent_selection hK (fun a : K => a.property) hx H hH

end Publication9.Revision20261222