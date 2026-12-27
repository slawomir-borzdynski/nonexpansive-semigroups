module

public import Publication9.Revision20261222.Profiles
public import Publication9.Revision20261222.ShortFacts

/-! Lemat 3.1 w redakcji R115. Wewnętrzny filtr może być dowolnym
nietrywialnym filtrem, w szczególności filtrem ogonów sieci.
Rodzina ultrafiltrów na I jest wybrana przed siecią i zbiorem jej indeksów. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X}

/-- Rozszerzenie granic górnych na βI. Słabe granice po obu filtrach
dają punkt, którego odległości są ograniczone przez profil. -/
theorem asymptotic_profiles [Nonempty I] {J : Type} (l : Filter J) [l.NeBot]
    (hw : WeaklyCompact C) (u : I → J → X) (hu : ∀ i j, u i j ∈ C) :
    ∃ F : Ultrafilter I → X → ℝ,
      (∀ (w : Ultrafilter I) p, Tendsto (fun i => limsup (fun j => dist p (u i j)) l)
        (w : Filter I) (𝓝 (F w p))) ∧
      (∀ p, Continuous (fun w => F w p)) ∧ (∀ w, Continuous (F w)) ∧
      (∀ w, ConvexOn ℝ univ (F w)) ∧ (∀ w, ∃ x ∈ C, ∀ p, dist x p ≤ F w p) := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hw.isBounded
  let d (i : I) (p : X) := limsup (fun j => dist p (u i j)) l
  have bound (i : I) (p : X) (j : J) : dist p (u i j) ≤ ‖p‖ + B := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hB _ (hu i j)))
  have hb (i : I) (p : X) : l.IsBoundedUnder (· ≤ ·) (fun j => dist p (u i j)) :=
    isBoundedUnder_of ⟨_, bound i p⟩
  have approx (i : I) (p : X) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ j in l, dist p (u i j) < d i p + ε :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε) (hb i p)
  -- Słaba granica wewnętrzna daje jednocześnie dolne ograniczenie dla wszystkich p.
  let η := Ultrafilter.of l
  choose x hx hxw using fun i => hw.exists_weak_ultrafilter_limit (u i) (hu i) η
  have lower (i : I) (p : X) : dist (x i) p ≤ d i p := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := norm_sub_le_of_weakTendsto (hxw i)
      (show WeakTendsto (fun _ : J => p) (η : Filter J) p from tendsto_const_nhds)
      (((approx i p hε).filter_mono (Ultrafilter.of_le l)).mono fun j hj => by
        simpa only [dist_eq_norm, norm_sub_rev] using hj.le)
    simpa only [dist_eq_norm] using h
  let g (p : X) (i : I) : Icc (0 : ℝ) (‖p‖ + B) :=
    ⟨d i p, dist_nonneg.trans (lower i p),
      limsup_le_of_le (isCoboundedUnder_le_of_le l (fun _ => dist_nonneg))
        (Eventually.of_forall (bound i p))⟩
  let F (w : Ultrafilter I) (p : X) := (Ultrafilter.extend (g p) w).val
  have ht (w : Ultrafilter I) (p : X) : Tendsto (fun i => d i p) (w : Filter I) (𝓝 (F w p)) := by
    have hg : Tendsto (g p) (w : Filter I) (𝓝 (Ultrafilter.extend (g p) w)) :=
      ultrafilter_extend_eq_iff.mp rfl
    exact continuous_subtype_val.continuousAt.tendsto.comp hg
  refine ⟨F, ht, fun p => continuous_subtype_val.comp (continuous_ultrafilter_extend (g p)),
    ?_, ?_, ?_⟩
  · intro w
    have hle (p q : X) : F w p ≤ F w q + dist p q := by
      refine le_of_tendsto_of_tendsto (ht w p) ((ht w q).add_const _) ?_
      refine Eventually.of_forall fun i => le_of_forall_pos_le_add fun ε hε => ?_
      apply limsup_le_of_le (isCoboundedUnder_le_of_le l (fun _ => dist_nonneg))
      filter_upwards [approx i q hε] with j hj
      change dist p (u i j) ≤ d i q + dist p q + ε
      linarith [dist_triangle p q (u i j)]
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro p q
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    have h := hle q p
    rw [dist_comm q p] at h
    exact abs_le.mpr ⟨by linarith, by linarith [hle p q]⟩
  · intro w
    refine ⟨convex_univ, ?_⟩
    intro p _ q _ a b ha hb' hab
    refine le_of_tendsto_of_tendsto (ht w (a • p + b • q))
      (((ht w p).const_mul a).add ((ht w q).const_mul b)) ?_
    refine Eventually.of_forall fun i => le_of_forall_pos_le_add fun ε hε => ?_
    apply limsup_le_of_le (isCoboundedUnder_le_of_le l (fun _ => dist_nonneg))
    filter_upwards [approx i p hε, approx i q hε] with j hp hq
    have h := (convexOn_dist (u i j) convex_univ).2 (mem_univ p) (mem_univ q) ha hb' hab
    change dist (a • p + b • q) (u i j) ≤ a * dist p (u i j) + b * dist q (u i j) at h
    change dist (a • p + b • q) (u i j) ≤ a * d i p + b * d i q + ε
    have hm := add_le_add (mul_le_mul_of_nonneg_left hp.le ha) (mul_le_mul_of_nonneg_left hq.le hb')
    nlinarith [h.trans hm]
  · intro w
    obtain ⟨z, hz, hzw⟩ := hw.exists_weak_ultrafilter_limit x hx w
    refine ⟨z, hz, fun p => le_of_forall_pos_le_add fun ε hε => ?_⟩
    have hev := (ht w p).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
    have h := norm_sub_le_of_weakTendsto hzw
      (show WeakTendsto (fun _ : I => p) (w : Filter I) p from tendsto_const_nhds)
      (hev.mono fun i hi => by simpa only [dist_eq_norm] using (lower i p).trans hi.le)
    simpa only [dist_eq_norm] using h

variable {S : Type} [Monoid S] {T : NonexpansiveAction S C} {b : S → I → I}

/-- Uogólniony lemat Goebla–Karlovitza. Ta sama minimalna rodzina działa
dla wszystkich asymptotycznie ekwiwariantnych sieci odwzorowań. -/
theorem generalized_goebel_karlovitz [Nonempty I] (hLR : LeftReversible S)
    (hb1 : ∀ i, b 1 i = i) (hbmul : ∀ s t i, b (s * t) i = b s (b t i))
    (hne : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hmin : MinimalInvariant T) {A : S → Set I}
    (hn : ∀ s, (A s).Nonempty) (hA : FamilyLaws b A) :
    (∃ L ≤ (fun s => beta (A s)), MinimalFamily (liftAction b) L) ∧
    ∀ L, MinimalFamily (liftAction b) L →
      (∀ s t, liftAction b t '' L (s * t) = L s) ∧
      ∀ (J : Type) (l : Filter J) [l.NeBot] (φ : J → I → X), (∀ j i, φ j i ∈ C) →
        (∀ s i, Tendsto (fun j => ‖φ j (b s i) - T.map s (φ j i)‖) l (𝓝 0)) →
        ∀ w ∈ L 1, ∀ p ∈ C,
          Tendsto (fun i => limsup (fun j => ‖φ j i - p‖) l) (w : Filter I)
            (𝓝 (relativeChebyshevRadius C)) := by
  refine ⟨exists_minimalFamily (beta_compactFamily hn hA), fun L hL => ?_⟩
  have hact (s : S) : Continuous (liftAction b s) := by
    apply ultrafilterBasis_is_basis.continuous_iff.mpr
    rintro _ ⟨U, rfl⟩
    exact ultrafilter_isOpen_basic (b s ⁻¹' U)
  have he (w : Ultrafilter I) : liftAction b 1 w = w := by
    have e : b 1 = id := funext hb1
    rw [liftAction, e, Ultrafilter.map_id]
  have hm (s t : S) (w : Ultrafilter I) :
      liftAction b (s * t) w = liftAction b s (liftAction b t w) := by
    have e : b (s * t) = b s ∘ b t := funext (hbmul s t)
    simp only [liftAction, e, Ultrafilter.map_map, Function.comp_def]
  have hlift := MinimalFamily.image_eq hL hLR hact hm
  refine ⟨hlift, ?_⟩
  intro J l hne' φ hφ heq
  obtain ⟨F, ht, hcont, hcts, hcv, hlo⟩ :=
    asymptotic_profiles l hw (fun i j => φ j i) (fun i j => hφ j i)
  have shift (s : S) (w : Ultrafilter I) (_ : w ∈ L s) (p : X) (hp : p ∈ C) :
      F (liftAction b s w) (T.map s p) ≤ F w p := by
    have h := ht (liftAction b s w) (T.map s p)
    rw [liftAction, Ultrafilter.coe_map, Tendsto, Filter.map_map] at h
    apply le_of_tendsto_of_tendsto
      (show Tendsto (fun i => limsup (fun j => dist (T.map s p) (φ j (b s i))) l)
        (w : Filter I) (𝓝 (F (liftAction b s w) (T.map s p))) from h) (ht w p)
    refine Eventually.of_forall fun i => le_of_forall_pos_le_add fun ε hε => ?_
    have hb : l.IsBoundedUnder (· ≤ ·) (fun j => dist p (φ j i)) :=
      isBoundedUnder_of ⟨Metric.diam C, fun j => Metric.dist_le_diam_of_mem hw.isBounded hp (hφ j i)⟩
    have hd := eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (half_pos hε)) hb
    have ha := (heq s i).eventually (gt_mem_nhds (half_pos hε))
    apply limsup_le_of_le (isCoboundedUnder_le_of_le l (fun _ => dist_nonneg))
    filter_upwards [hd, ha] with j hj hk
    have hne : dist (T.map s p) (T.map s (φ j i)) ≤ dist p (φ j i) := by
      rw [dist_eq_norm, dist_eq_norm]
      exact T.nonexpansive s p hp (φ j i) (hφ j i)
    have hsmall : dist (T.map s (φ j i)) (φ j (b s i)) < ε / 2 := by
      rw [dist_comm, dist_eq_norm]
      exact hk
    exact (dist_triangle _ (T.map s (φ j i)) _).trans (by linarith)
  obtain ⟨r, hr⟩ := constant_profiles hL hact he hm hlift hne hw.isClosed hmin
    F hcont hcts (fun w => (hcv w).subset (subset_univ C) hc) shift
  intro w hw' p hp
  have hrad := isLeast_chebyshevRadius hne hw
  obtain ⟨c, hc', hcen⟩ := hrad.1
  obtain ⟨x, hx, hl⟩ := hlo w
  have heqRad : r = relativeChebyshevRadius C := by
    refine le_antisymm ?_ (hrad.2 ⟨x, hx, fun q hq => (hl q).trans_eq (hr w hw' q hq)⟩)
    rw [← hr w hw' c hc']
    exact le_of_tendsto (ht w c) (Eventually.of_forall fun i =>
      limsup_le_of_le (isCoboundedUnder_le_of_le l (fun _ => dist_nonneg))
        (Eventually.of_forall fun j => hcen _ (hφ j i)))
  rw [← heqRad, ← hr w hw' p hp]
  simpa only [dist_eq_norm, norm_sub_rev] using ht w p

end Publication9.Revision20261222
