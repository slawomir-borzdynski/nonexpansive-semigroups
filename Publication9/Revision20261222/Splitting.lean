module

public import Publication9.Revision20261222.Increments
import Publication9.UltrafilterDistanceProfiles

/-! Lemma 3.3. Splitting an increment as in (3.7). -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222.IncrementRepresentation

/-- The simplex with the subspace topology inherited from functions on Fin n. -/
abbrev Weights (n : ℕ) := {w : Fin n → ℝ // (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1}

variable {S X E : Type} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set X}
    {T : NonexpansiveAction S C} {A : S → Set X} {L : S → Set (Ultrafilter C)}
    {s : S} {Q : C → E} (D : IncrementRepresentation L Q) (hc : Convex ℝ C)
    {n : ℕ} (w : Weights n) (x : Fin n → C) (i : Fin n)

theorem mass_le (J : Finset (Fin n)) : ∑ j ∈ J, w.val j ≤ 1 := by
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
    (fun j _ _ => w.property.1 j)).trans_eq w.property.2

include hc in
theorem partial_mem (J : Finset (Fin n)) (a : C) :
    (1 - ∑ j ∈ J, w.val j) • (a : X) + ∑ j ∈ J, w.val j • (x j : X) ∈ C := by
  let v (k : Option (Fin n)) := k.elim (1 - ∑ j ∈ J, w.val j) w.val
  let p (k : Option (Fin n)) := k.elim (a : X) (fun j => (x j : X))
  have h : ∑ k ∈ J.insertNone, v k • p k ∈ C := by
    refine hc.sum_mem ?_ ?_ ?_
    · rintro (_ | j) _
      · exact sub_nonneg.mpr (mass_le w J)
      · exact w.property.1 j
    · rw [Finset.sum_insertNone]
      exact sub_add_cancel _ _
    · rintro (_ | j) _
      · exact a.property
      · exact (x j).property
  rw [Finset.sum_insertNone] at h
  exact h

/-- Unused mass stays at a. -/
def partialPoint (J : Finset (Fin n)) (a : C) : C :=
  ⟨_, partial_mem hc w x J a⟩

theorem partial_formula (J : Finset (Fin n)) (a : C) :
    (partialPoint hc w x J a : X) = (a : X) + ∑ j ∈ J, w.val j • ((x j : X) - a) := by
  unfold partialPoint
  simp only [smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul, Finset.sum_smul]
  abel

def before (a : C) := partialPoint hc w x (Finset.Iio i) a

def after (a y : C) :=
  partialPoint hc w (Function.update x i y) (insert i (Finset.Iio i)) a

theorem after_eq (a y : C) :
    (after hc w x i a y : X) = (before hc w x i a : X) + w.val i • ((y : X) - a) := by
  unfold after before
  rw [partial_formula, partial_formula, Finset.sum_insert (by simp), Function.update_self]
  have h : ∑ j ∈ Finset.Iio i, w.val j • ((Function.update x i y j : X) - a) =
      ∑ j ∈ Finset.Iio i, w.val j • ((x j : X) - a) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_Iio.mp hj).ne]
  rw [h]
  abel

section
omit [NormedSpace ℝ X]

/-- The limit depends only on the argument function, even for lists of different lengths. -/
def value (u : C → C) : E :=
  (D.compact.exists_weak_ultrafilter_limit (fun a => D.F a (u a))
    (fun a => D.values a (u a)) D.ω).choose

theorem value_limit (u : C → C) :
    WeakTendsto (fun a => D.F a (u a)) (D.ω : Filter C) (D.value u) := by
  exact (D.compact.exists_weak_ultrafilter_limit (fun a => D.F a (u a))
    (fun a => D.values a (u a)) D.ω).choose_spec.2

theorem value_const (b : C) : D.value (fun _ => b) = Q b := by
  let : T2Space (WeakSpace ℝ E) := OAI.ReflexiveFixedPoints.weakSpaceT2Space
  exact (toWeakSpace ℝ E).injective
    (tendsto_nhds_unique (D.value_limit (fun _ => b)) (D.limit b))

theorem value_id : D.value id = 0 := by
  have h := norm_le_of_weakTendsto (r := 0) (D.value_limit id)
    (Eventually.of_forall fun a => by simp [D.zero])
  exact norm_le_zero_iff.mp h

end

/-- A zero weight leaves the original increment unchanged. For positive
weight we divide the difference of two weak limits by the weight. -/
def piece (y : C) : E :=
  if w.val i = 0 then Q y else
    (w.val i)⁻¹ • (D.value (fun a => after hc w x i a y) - D.value (before hc w x i))

theorem weighted_piece (y : C) :
    w.val i • D.piece hc w x i y =
      D.value (fun a => after hc w x i a y) - D.value (before hc w x i) := by
  by_cases hi : w.val i = 0
  · have hu : (fun a => after hc w x i a y) = before hc w x i := by
      funext a
      apply Subtype.ext
      rw [after_eq, hi, zero_smul, add_zero]
    rw [hi, zero_smul, hu, sub_self]
  · unfold piece
    rw [ite_eq_right hi, smul_inv_smul₀ hi]

theorem before_congr {m : ℕ} (v : Weights m) (p : Fin m → C) (k : Fin m)
    (hik : i.val = k.val)
    (hw : ∀ (j : Fin n) (l : Fin m), j.val = l.val → j ≤ i → w.val j = v.val l)
    (hx : ∀ (j : Fin n) (l : Fin m), j.val = l.val → j < i → x j = p l) :
    before hc w x i = before hc v p k := by
  funext a
  apply Subtype.ext
  unfold before
  rw [partial_formula, partial_formula]
  congr 1
  let f (j : Fin n) (hj : j ∈ Finset.Iio i) : Fin m :=
    ⟨j.val, by have := Finset.mem_Iio.mp hj; omega⟩
  refine Finset.sum_bij f ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_Iio.mpr (show j.val < k.val by rw [← hik]; exact (Finset.mem_Iio.mp hj : j < i))
  · intro j _ l _ he
    have he' := congrArg (fun z : Fin m => z.val) he
    exact Fin.ext he'
  · intro l hl
    have := Finset.mem_Iio.mp hl
    exact ⟨⟨l.val, by omega⟩, Finset.mem_Iio.mpr (show l.val < i.val by omega), Fin.ext rfl⟩
  · intro j hj
    have hji := Finset.mem_Iio.mp hj
    rw [hw j (f j hj) rfl hji.le, hx j (f j hj) rfl hji]

/-- Agreement of the weights through i and of the points strictly
before i suffices even if the number of terms changes. -/
theorem piece_congr {m : ℕ} (v : Weights m) (p : Fin m → C) (k : Fin m)
    (hik : i.val = k.val)
    (hw : ∀ (j : Fin n) (l : Fin m), j.val = l.val → j ≤ i → w.val j = v.val l)
    (hx : ∀ (j : Fin n) (l : Fin m), j.val = l.val → j < i → x j = p l) :
    D.piece hc w x i = D.piece hc v p k := by
  have hu := before_congr hc w x i v p k hik hw hx
  have hi := hw i k hik le_rfl
  funext y
  have ha : (fun a => after hc w x i a y) = fun a => after hc v p k a y := by
    funext a
    apply Subtype.ext
    rw [after_eq, after_eq, hu, hi]
  unfold piece
  rw [hu, hi, ha]

theorem piece_rep : Nonempty (IncrementRepresentation L (D.piece hc w x i)) := by
  by_cases hi : w.val i = 0
  · have h : D.piece hc w x i = Q := by funext y; simp [piece, hi]
    rw [h]
    exact ⟨D⟩
  let W := toWeakSpace ℝ E
  let g (p : WeakSpace ℝ E × WeakSpace ℝ E) := (w.val i)⁻¹ • (p.1 - p.2)
  let K := W '' D.K
  have hk : IsCompact K := D.compact
  have hg : Continuous g := (continuous_fst.sub continuous_snd).const_smul _
  let G (a y : C) := (w.val i)⁻¹ • (D.F a (after hc w x i a y) - D.F a (before hc w x i a))
  refine ⟨⟨D.ω, D.mem, W ⁻¹' (g '' (K ×ˢ K)), ?_, G, ?_, ?_, ?_, ?_⟩⟩
  · change IsCompact (W '' (W ⁻¹' (g '' (K ×ˢ K))))
    rw [Set.image_preimage_eq _ W.surjective]
    exact (hk.prod hk).image hg
  · intro a y
    refine ⟨(W (D.F a (after hc w x i a y)), W (D.F a (before hc w x i a))),
      ⟨⟨_, D.values _ _, rfl⟩, ⟨_, D.values _ _, rfl⟩⟩, ?_⟩
    simp only [G, g, map_smul, map_sub]
  · intro a y z
    unfold G
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul]
    refine (mul_le_mul_of_nonneg_left (D.nonexpansive _ _ _) (norm_nonneg _)).trans ?_
    rw [after_eq, after_eq, add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right,
      norm_smul, ← mul_assoc, ← norm_mul, inv_mul_cancel₀ hi, norm_one, one_mul]
  · intro a
    have hu : after hc w x i a a = before hc w x i a := by
      apply Subtype.ext
      rw [after_eq, sub_self, smul_zero, add_zero]
    simp only [G, hu, sub_self, smul_zero]
  · intro y
    have ht := D.value_limit (fun a => after hc w x i a y)
    have hu := D.value_limit (before hc w x i)
    unfold WeakTendsto at ht hu ⊢
    simpa only [piece, ite_eq_right hi, G, map_smul, map_sub] using
      (ht.sub hu).const_smul (w.val i)⁻¹

theorem after_dist (a b : C) :
    ‖(b : X) - after hc w x i a b‖ ≤
      (1 - (w.val i + ∑ j ∈ Finset.Iio i, w.val j)) * ‖(a : X) - b‖ +
      ∑ j ∈ Finset.Iio i, w.val j * ‖(b : X) - x j‖ := by
  let J := Finset.Iio i
  have hm := mass_le w (insert i J)
  rw [Finset.sum_insert (by simp [J])] at hm
  have h : (b : X) - after hc w x i a b =
      (1 - (w.val i + ∑ j ∈ J, w.val j)) • ((b : X) - a) +
        ∑ j ∈ J, w.val j • ((b : X) - x j) := by
    rw [after_eq, before, partial_formula]
    simp only [J, sub_smul, one_smul, add_smul, Finset.sum_smul, smul_sub,
      Finset.sum_sub_distrib]
    abel
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm), norm_sub_rev]
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (w.property.1 j)]

/-- The estimate after taking the limit in a along ω. -/
theorem comparison (hL : ProfileFamily T A L) (b : C) :
    ‖Q b - D.value (fun a => after hc w x i a b)‖ ≤
      (1 - (w.val i + ∑ j ∈ Finset.Iio i, w.val j)) * relativeChebyshevRadius C +
      ∑ j ∈ Finset.Iio i, w.val j * ‖(b : X) - x j‖ := by
  by_contra! h
  obtain ⟨r, hr, hlt⟩ := exists_between h
  have ht := ((hL.profile 1 D.ω D.mem b b.property).const_mul
    (1 - (w.val i + ∑ j ∈ Finset.Iio i, w.val j))).add_const
      (∑ j ∈ Finset.Iio i, w.val j * ‖(b : X) - x j‖)
  apply hlt.not_ge
  apply norm_sub_le_of_weakTendsto (D.limit b) (D.value_limit _)
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with a ha
  exact (D.nonexpansive _ _ _).trans ((after_dist hc w x i a b).trans (le_of_lt ha))

/-- Take the second limit in b along any ν ∈ L_s. -/
theorem piece_mem (hL : ProfileFamily T A L) (he : Escapes L s Q) :
    D.piece hc w x i ∈ increments E L s := by
  obtain ⟨P⟩ := D.piece_rep hc w x i
  refine ⟨⟨P⟩, ?_⟩
  rcases (w.property.1 i).eq_or_lt with hi | hi
  · have h : D.piece hc w x i = Q := by funext y; simp [piece, ← hi]
    rwa [h]
  intro ν hν z
  let : Nonempty C := nonempty_of_neBot (ν : Filter C)
  obtain ⟨F⟩ := exists_ultrafilterDistanceFamily P.compact.isBounded
    (D.piece hc w x i) P.mem_compact
  have ht : Tendsto (fun b => ‖D.piece hc w x i b - z‖) (ν : Filter C)
      (𝓝 (F.profile ν z)) := by
    simpa only [dist_eq_norm, norm_sub_rev] using F.tendsto ν z
  refine ⟨F.profile ν z, ?_, ht⟩
  let r := relativeChebyshevRadius C
  let J := Finset.Iio i
  let c := D.value (before hc w x i)
  obtain ⟨R, hR, hQ⟩ := he ν hν (c + w.val i • z)
  have hs : Tendsto (fun b : C => ∑ j ∈ J, w.val j * ‖(b : X) - x j‖)
      (ν : Filter C) (𝓝 (∑ j ∈ J, w.val j * r)) :=
    tendsto_finsetSum J fun j _ =>
      (hL.profile s ν hν (x j) (x j).property).const_mul (w.val j)
  have hlim := (hs.const_add ((1 - (w.val i + ∑ j ∈ J, w.val j)) * r)).add
    (ht.const_mul (w.val i))
  have hle := le_of_tendsto_of_tendsto hQ hlim (Eventually.of_forall fun b => by
    have h := D.comparison hc w x i hL b
    have hid : Q b - (c + w.val i • z) =
        (Q b - D.value (fun a => after hc w x i a b)) +
        w.val i • (D.piece hc w x i b - z) := by
      rw [smul_sub, D.weighted_piece]
      unfold c
      abel
    dsimp only
    rw [hid]
    refine (norm_add_le _ _).trans (add_le_add h ?_)
    rw [norm_smul, Real.norm_of_nonneg hi.le])
  rw [← Finset.sum_mul] at hle
  apply le_of_mul_le_mul_left _ hi
  change w.val i * r ≤ _
  change r ≤ R at hR
  linarith only [hle, hR]

theorem value_bound (hb : Bornology.IsBounded C) (v : Weights n)
    (J : Finset (Fin n)) :
    ‖D.value (partialPoint hc w x J) - D.value (partialPoint hc v x J)‖ ≤
      ∑ j ∈ J, |w.val j - v.val j| * Metric.diam C := by
  apply norm_sub_le_of_weakTendsto (D.value_limit _) (D.value_limit _)
  apply Eventually.of_forall
  intro a
  refine (D.nonexpansive _ _ _).trans ?_
  rw [partial_formula, partial_formula, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hb (x j).property a.property)
    (abs_nonneg _)

theorem continuous_piece (hb : Bornology.IsBounded C) :
    Continuous (fun v : Weights n =>
      UniformFun.ofFun (fun y => v.val i • D.piece hc v x i y)) := by
  rw [continuous_iff_continuousAt]
  intro w
  rw [ContinuousAt, UniformFun.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  intro ε hε
  let R (J : Finset (Fin n)) (v : Weights n) :=
    ∑ j ∈ J, |w.val j - v.val j| * Metric.diam C
  have ht (J) : Tendsto (R J) (𝓝 w) (𝓝 0) := by
    have hc' : Continuous (R J) := by
      apply continuous_finsetSum
      intro j _
      exact (continuous_const.sub ((continuous_apply j).comp continuous_subtype_val)).abs.mul
        continuous_const
    simpa only [R, sub_self, abs_zero, zero_mul, Finset.sum_const_zero] using hc'.tendsto w
  let J := Finset.Iio i
  filter_upwards [((ht (insert i J)).add (ht J)).eventually
    (gt_mem_nhds (show (0 : ℝ) + 0 < ε by simpa using hε))] with v hv
  intro y
  change dist (w.val i • D.piece hc w x i y) (v.val i • D.piece hc v x i y) < ε
  rw [dist_eq_norm, D.weighted_piece, D.weighted_piece, sub_sub_sub_comm]
  exact lt_of_le_of_lt ((norm_sub_le _ _).trans (add_le_add
    (D.value_bound hc w (Function.update x i y) hb v (insert i J))
    (D.value_bound hc w x hb v J))) hv

/-- Qᵢ as a bounded continuous map on C. -/
def boundedPiece (hb : Bornology.IsBounded C) : BoundedContinuousFunction C E := by
  let P := (D.piece_rep hc w x i).some
  have h (y z : C) : dist (D.piece hc w x i y) (D.piece hc w x i z) ≤ dist y z := by
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact P.nonexpansive_limit y z
  have hl : LipschitzWith 1 (D.piece hc w x i) :=
    LipschitzWith.of_dist_le_mul fun y z => by simpa using h y z
  exact BoundedContinuousFunction.mkOfBound ⟨_, hl.continuous⟩ (Metric.diam C)
    fun y z => (h y z).trans (Metric.dist_le_diam_of_mem hb y.property z.property)

/-- Continuity in the supremum norm, including on the face wᵢ = 0. -/
theorem continuous_weighted (hb : Bornology.IsBounded C) :
    Continuous (fun v : Weights n => v.val i • D.boundedPiece hc v x i hb) := by
  rw [continuous_iff_continuousAt]
  intro w
  rw [ContinuousAt, BoundedContinuousFunction.tendsto_iff_tendstoUniformly]
  exact UniformFun.tendsto_iff_tendstoUniformly.mp
    ((D.continuous_piece hc x i hb).tendsto w)

def barycenter : C :=
  ⟨∑ j, w.val j • (x j : X), hc.sum_mem (fun j _ => w.property.1 j)
    w.property.2 (fun j _ => (x j).property)⟩

theorem partial_sum (J : Finset (Fin n)) (hJ : ∀ j ∈ J, ∀ k < j, k ∈ J) :
    D.value (partialPoint hc w x J) = ∑ j ∈ J, w.val j • D.piece hc w x j (x j) := by
  induction J using Finset.induction_on_max with
  | empty =>
    have hz : partialPoint hc w x ∅ = id := by
      funext a
      apply Subtype.ext
      simp [partial_formula]
    rw [hz, D.value_id, Finset.sum_empty]
  | insert j J hmax ih =>
    have h : J = Finset.Iio j := by
      ext k
      rw [Finset.mem_Iio]
      exact ⟨hmax k, fun hk => (Finset.mem_insert.mp
        (hJ j (Finset.mem_insert_self _ _) k hk)).resolve_left hk.ne⟩
    subst J
    have hsum := ih (fun _ hl _ hk => Finset.mem_Iio.mpr (hk.trans (Finset.mem_Iio.mp hl)))
    rw [Finset.sum_insert (by simp), D.weighted_piece, ← hsum]
    unfold after before
    rw [Function.update_eq_self, sub_add_cancel]

/-- For (3.7), piece_mem gives membership of the terms, piece_congr describes their
dependence on the data, and continuous_weighted gives continuity of the weighted maps. -/
theorem splitting :
    Q (barycenter hc w x) = ∑ j, w.val j • D.piece hc w x j (x j) := by
  have h : partialPoint hc w x Finset.univ = fun _ => barycenter hc w x := by
    funext a
    apply Subtype.ext
    simp only [partialPoint, barycenter, w.property.2, sub_self, zero_smul, zero_add]
  rw [← D.partial_sum hc w x Finset.univ (fun _ _ _ _ => Finset.mem_univ _), h, D.value_const]

end Publication9.Revision20261222.IncrementRepresentation
