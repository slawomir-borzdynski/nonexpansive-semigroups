module

public import Publication9.Revision20261222.FlatProfileSeed
public import Publication9.Revision20261222.AffineLowerBound

/-! Lemat 4.2, wiersze 380–391 w Main-2026-12-22.tex. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {B H : Set X} {ω : Ultrafilter B} {r t : ℝ} {q : X}
  {P : Submodule ℝ X → Prop}

/-- Homotetia o środku q i skali 1/(1+t). -/
def profilePoint (q : X) (t : ℝ) (a : X) : X := (1+t)⁻¹ • (a + t • q)

theorem profilePoint_mem (hc : Convex ℝ B) (hq : q ∈ B) (ht : 0 < t)
    {a : X} (ha : a ∈ B) : profilePoint q t a ∈ B := by
  have hd : 0 < 1+t := by positivity
  unfold profilePoint
  rw [smul_add, smul_smul]
  refine hc ha hq (by positivity) (by positivity) ?_
  exact (show (1+t)⁻¹ + (1+t)⁻¹ * t = (1+t)⁻¹ * (1+t) by ring).trans
    (inv_mul_cancel₀ hd.ne')

theorem FlatDistanceProfile.step_limit (h : FlatDistanceProfile B ω r)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hs : H ⊆ B) (hk : IsCompact H)
    (hq : q ∈ H) (ht : 0 < t) {y : X} (hy : y ∈ H) :
    ∃ c : ℝ, Tendsto (fun a : B => dist (profilePoint q t a) y) (ω : Filter B) (𝓝 c) ∧
      r / (1+t) ≤ c ∧ c ≤ (r + t * Metric.diam H) / (1+t) := by
  let : Nonempty B := ⟨⟨q, hs hq⟩⟩
  obtain ⟨F⟩ := exists_ultrafilterDistanceFamily hb (fun a : B => (a : X)) (fun a => a.property)
  have he (p : X) (hp : p ∈ B) : F.profile ω p = r :=
    tendsto_nhds_unique (F.tendsto ω p) (h.2 p hp)
  let z := (1+t) • y - t • q
  have hz : z ∈ affineSpan ℝ B := by
    have hz' := AffineMap.lineMap_mem (1+t) (subset_affineSpan ℝ B (hs hq))
      (subset_affineSpan ℝ B (hs hy))
    rw [AffineMap.lineMap_apply_module, show 1 - (1+t) = -t by ring, neg_smul, neg_add_eq_sub] at hz'
    exact hz'
  have hlo := le_on_affineSpan_of_constant hc
    ((F.convex ω).subset (subset_univ _) (affineSpan ℝ B).convex) he hz
  have hd : 0 < 1+t := by positivity
  refine ⟨F.profile ω z / (1+t), ?_, div_le_div_of_nonneg_right hlo hd.le, ?_⟩
  · have eq (a : B) : dist (profilePoint q t a) y = dist z (a : X) / (1+t) := by
      have hh : (1+t) • (y - profilePoint q t a) = z - (a : X) := by
        unfold profilePoint z
        rw [smul_sub, smul_inv_smul₀ hd.ne']
        abel
      rw [dist_comm, dist_eq_norm, dist_eq_norm, ← hh, norm_smul, Real.norm_of_nonneg hd.le,
        mul_div_cancel_left₀ _ hd.ne']
    simp_rw [eq]
    exact (F.tendsto ω z).div_const _
  · apply div_le_div_of_nonneg_right _ hd.le
    have hl := (F.lipschitz ω).dist_le_mul z y
    have hz' : z - y = t • (y - q) := by
      unfold z
      rw [add_smul, one_smul, smul_sub]
      abel
    rw [NNReal.coe_one, one_mul, he y (hs hy), Real.dist_eq, dist_eq_norm, hz',
      norm_smul, Real.norm_of_nonneg ht.le, ← dist_eq_norm] at hl
    have hbound := mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hk.isBounded hy hq) ht.le
    linarith [(abs_le.mp hl).2]

theorem FlatDistanceProfile.step_eventually (h : FlatDistanceProfile B ω r)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hs : H ⊆ B) (hk : IsCompact H)
    (hd : Metric.diam H < r) (hq : q ∈ H) (ht : 0 < t) :
    ∀ᶠ a : B in (ω : Filter B), ∀ y ∈ H,
      (1-t)*r < dist (profilePoint q t (a : X)) y ∧ dist (profilePoint q t (a : X)) y < r := by
  have hr := Metric.diam_nonneg.trans_lt hd
  have hd' : 0 < 1+t := by positivity
  let P := {p : X × B | (1-t)*r < dist (profilePoint q t p.2) p.1 ∧
    dist (profilePoint q t p.2) p.1 < r}
  have hP : P ∈ (𝓝ˢ H) ×ˢ (ω : Filter B) := by
    apply hk.mem_nhdsSet_prod_of_forall
    intro y hy
    obtain ⟨c, hlim, hlo, hhi⟩ := h.step_limit hb hc hs hk hq ht hy
    have hl : (1-t)*r < c := by
      refine lt_of_lt_of_le ((lt_div_iff₀ hd').mpr ?_) hlo
      nlinarith [mul_pos (sq_pos_of_pos ht) hr]
    have hu : c < r := by
      apply lt_of_le_of_lt hhi
      rw [div_lt_iff₀ hd']
      nlinarith [mul_lt_mul_of_pos_left hd ht]
    obtain ⟨l, h₁, h₂⟩ := exists_between hl
    obtain ⟨u, h₃, h₄⟩ := exists_between hu
    let ε := min (l - (1-t)*r) (r-u)
    have hε : 0 < ε := lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₄)
    refine mem_prod_iff.mpr ⟨Metric.ball y ε, Metric.ball_mem_nhds y hε, _,
      (hlim.eventually (lt_mem_nhds h₂)).and (hlim.eventually (gt_mem_nhds h₃)), ?_⟩
    rintro ⟨z, a⟩ ⟨hz, hla, hua⟩
    change l < dist (profilePoint q t a) y at hla
    change dist (profilePoint q t a) y < u at hua
    obtain ⟨hz₁, hz₂⟩ := lt_min_iff.mp (Metric.mem_ball.mp hz)
    change (1-t)*r < dist (profilePoint q t a) z ∧ dist (profilePoint q t a) z < r
    constructor
    · linarith [dist_triangle (profilePoint q t a) z y]
    · linarith [dist_triangle_right (profilePoint q t a) z y]
  obtain ⟨U, hU, V, hV, hp⟩ := mem_prod_iff.mp hP
  exact mem_of_superset hV fun a ha y hy =>
    hp (show (y, a) ∈ U ×ˢ V from ⟨mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hU y hy), ha⟩)

theorem compact_convexHull_insert (hn : H.Nonempty) (hk : IsCompact H) (hv : Convex ℝ H)
    (x : X) : IsCompact (convexHull ℝ (insert x H)) := by
  let f (p : X × ℝ) := (1-p.2) • x + p.2 • p.1
  have hf : Continuous f :=
    ((continuous_const.sub continuous_snd).smul continuous_const).add
      (continuous_snd.smul continuous_fst)
  have he : convexHull ℝ (insert x H) = f '' (H ×ˢ Icc (0 : ℝ) 1) := by
    rw [convexHull_insert hn, hv.convexHull_eq, convexJoin_singleton_left]
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, hseg⟩ := mem_iUnion₂.mp hz
      rw [segment_eq_image] at hseg
      obtain ⟨a, ha, rfl⟩ := hseg
      exact ⟨(y, a), ⟨hy, ha⟩, rfl⟩
    · rintro ⟨⟨y, a⟩, ⟨hy, ha⟩, rfl⟩
      refine mem_iUnion₂.mpr ⟨y, hy, ?_⟩
      rw [segment_eq_image]
      exact ⟨a, ha, rfl⟩
  rw [he]
  exact (hk.prod isCompact_Icc).image hf

/-- Wszystkie własności H₀ przechodzą na następną otoczkę. -/
theorem FlatProfileSeed.enlarge (hP : IsSubspaceProperty P)
    (h : FlatProfileSeed P B r H) (hc : Convex ℝ B)
    {x : X} (hx : x ∈ B) (hd : ∀ y ∈ H, dist x y < r) :
    FlatProfileSeed P B r (convexHull ℝ (insert x H)) := by
  have hs : H ⊆ convexHull ℝ (insert x H) :=
    (subset_insert _ _).trans (subset_convexHull ℝ _)
  refine ⟨convexHull_min (insert_subset hx h.subset) hc, h.nonempty.mono hs,
    compact_convexHull_insert h.nonempty h.compact h.convex x, convex_convexHull ℝ _, ?_,
    fun hstar => h.fails (hP.differenceSpan_mono hs hstar)⟩
  rw [convexHull_diam]
  obtain ⟨z, hz, hm⟩ := h.compact.exists_isMaxOn h.nonempty
    (continuous_const.dist continuous_id : Continuous (fun y => dist x y)).continuousOn
  refine lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le_of_nonempty
    (insert_nonempty x H) ?_) (max_lt h.small (hd z hz))
  rintro a (rfl | ha) b (rfl | hb)
  · rw [dist_self]
    exact le_max_of_le_left Metric.diam_nonneg
  · exact le_max_of_le_right (hm hb)
  · rw [dist_comm]
    exact le_max_of_le_right (hm ha)
  · exact le_max_of_le_left (Metric.dist_le_diam_of_mem h.compact.isBounded ha hb)

theorem FlatProfileSeed.step (hP : IsSubspaceProperty P)
    (h : FlatProfileSeed P B r H) (hp : FlatDistanceProfile B ω r)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hq : q ∈ H) (ht : 0 < t) :
    ∀ᶠ a : B in (ω : Filter B),
      (∀ y ∈ H, (1-t)*r < dist (profilePoint q t (a : X)) y) ∧
      FlatProfileSeed P B r (convexHull ℝ (insert (profilePoint q t (a : X)) H)) := by
  filter_upwards [hp.step_eventually hb hc h.subset h.compact h.small hq ht] with a ha
  exact ⟨fun y hy => (ha y hy).1,
    h.enlarge hP hc (profilePoint_mem hc (h.subset hq) ht a.property) (fun y hy => (ha y hy).2)⟩

end Publication9.Revision20261222
