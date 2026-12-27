module

public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section
noncomputable section
open Set Filter Topology

namespace Publication9

/-- A pointwise limit of continuous maps has arbitrarily small oscillation
on some nonempty open set of a nonempty complete metric space. -/
theorem exists_open_small_oscillation {A B : Type*} [MetricSpace A] [CompleteSpace A]
    [Nonempty A] [PseudoMetricSpace B] (f : A → B) (u : ℕ → A → B)
    (hu : ∀ n, Continuous (u n)) (hlim : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    {c : ℝ} (hc : 0 < c) :
    ∃ U : Set A, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, ∀ y ∈ U, dist (f x) (f y) < c := by
  let E : ℕ → Set A := fun n => {x | ∀ m, n ≤ m → dist (u m x) (u n x) ≤ c / 8}
  have hclosed (n : ℕ) : IsClosed (E n) := by
    simp only [E, ofPred_forall]
    exact isClosed_iInter (fun m => isClosed_iInter (fun _ =>
      isClosed_le ((hu m).dist (hu n)) continuous_const))
  have hcover : ⋃ n, E n = univ := by
    apply eq_univ_of_forall
    intro x
    have ht := (Metric.tendsto_atTop.mp (hlim x)) (c / 16) (by linarith)
    obtain ⟨n, hn⟩ := ht
    refine mem_iUnion.mpr ⟨n, ?_⟩
    intro m hm
    exact le_of_lt (by
      have := dist_triangle (u m x) (f x) (u n x)
      have hn' := hn n le_rfl
      have hm' := hn m hm
      rw [dist_comm (f x)] at this
      linarith)
  obtain ⟨n, z, hz⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  let U := interior (E n) ∩ (u n) ⁻¹' Metric.ball (u n z) (c / 8)
  have htail (x : A) (hx : x ∈ E n) : dist (f x) (u n x) ≤ c / 8 := by
    exact le_of_tendsto ((hlim x).dist tendsto_const_nhds)
      (eventually_atTop.2 ⟨n, fun m hm => hx m hm⟩)
  refine ⟨U, isOpen_interior.inter (Metric.isOpen_ball.preimage (hu n)),
    ⟨z, hz, ?_⟩, ?_⟩
  · simpa only [mem_preimage, Metric.mem_ball, dist_self] using (show 0 < c / 8 by linarith)
  · intro x hx y hy
    have hx' := htail x (interior_subset hx.1)
    have hy' := htail y (interior_subset hy.1)
    have hxz : dist (u n x) (u n z) < c / 8 := hx.2
    have hyz : dist (u n y) (u n z) < c / 8 := hy.2
    have hxy := dist_triangle (f x) (u n x) (f y)
    have hmid := dist_triangle (u n x) (u n y) (f y)
    have hz' := dist_triangle (u n x) (u n z) (u n y)
    rw [dist_comm (u n z)] at hz'
    rw [dist_comm (u n y)] at hmid
    linarith

/-- Localization to any nonempty family, without assuming it is closed. -/
theorem exists_mem_small_oscillation {A B : Type*} [MetricSpace A] [CompleteSpace A]
    [PseudoMetricSpace B] (f : A → B) (u : ℕ → A → B)
    (hu : ∀ n, Continuous (u n)) (hlim : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (S : Set A) (hS : S.Nonempty) {c : ℝ} (hc : 0 < c) :
    ∃ x ∈ S, ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ S, dist y x < ε → dist (f y) (f x) < c := by
  have : Nonempty (closure S) := (hS.mono subset_closure).to_subtype
  have : CompleteSpace (closure S) := isClosed_closure.completeSpace_coe
  obtain ⟨U, hU, hUne, hosc⟩ := exists_open_small_oscillation
    (fun x : closure S => f x) (fun n x => u n x)
    (fun n => (hu n).comp continuous_subtype_val) (fun x => hlim x) hc
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.mp hU
  obtain ⟨z, hz⟩ := hUne
  have hzV : z.val ∈ V := by rw [← hVU] at hz; exact hz
  obtain ⟨x, hxS, hxV⟩ := (closure_inter_open_nonempty_iff hV).mp ⟨z.val, z.property, hzV⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV x hxV
  refine ⟨x, hxS, ε, hε, ?_⟩
  intro y hyS hy
  apply hosc ⟨y, subset_closure hyS⟩ _ ⟨x, subset_closure hxS⟩ _
  · rw [← hVU]
    exact hball hy
  · rw [← hVU]
    exact hxV

end Publication9
