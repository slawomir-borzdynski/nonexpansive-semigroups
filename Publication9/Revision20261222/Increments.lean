module

public import Publication9.Revision20261222.ImageProfiles
public import Publication9.Revision20261222.StarDifferenceSpan
import Publication9.Revision20261222.AffineLowerBound
import Publication9.UltrafilterDistanceProfiles

/-! Definicja 3.2, własności przyrostów i (3.6)
(Main-2026-12-22.tex, wiersze 203–228). -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {S X E Y : Type} [Monoid S] [NormedAddCommGroup X] {C : Set X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : NonexpansiveAction S C} {A : S → Set X} {L : S → Set (Ultrafilter C)}

/-- Dane jednej reprezentacji (3.4). K jest wspólny dla wszystkich parametrów a. -/
structure IncrementRepresentation (L : S → Set (Ultrafilter C)) (Q : C → E) where
  ω : Ultrafilter C
  mem : ω ∈ L 1
  K : Set E
  compact : WeaklyCompact K
  F : C → C → E
  values : ∀ a x, F a x ∈ K
  nonexpansive : ∀ a x y, ‖F a x - F a y‖ ≤ ‖(x : X) - y‖
  zero : ∀ a, F a a = 0
  limit : ∀ x, WeakTendsto (fun a => F a x) (ω : Filter C) (Q x)

/-- Warunek (3.5) zawiera istnienie granicy. -/
def Escapes (L : S → Set (Ultrafilter C)) (s : S) (Q : C → E) : Prop :=
  ∀ ν ∈ L s, ∀ z : E, ∃ R ≥ relativeChebyshevRadius C,
    Tendsto (fun b => ‖Q b - z‖) (ν : Filter C) (𝓝 R)

/-- Rodzina z definicji 3.2. Przy zastosowaniu do U bierzemy E = V(B). -/
def increments (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : S → Set (Ultrafilter C)) (s : S) : Set (C → E) :=
  {Q | Nonempty (IncrementRepresentation L Q) ∧ Escapes L s Q}

namespace IncrementRepresentation
variable {Q : C → E} (D : IncrementRepresentation L Q)
include D

theorem mem_compact (x : C) : Q x ∈ D.K := by
  let : T2Space (WeakSpace ℝ E) := OAI.ReflexiveFixedPoints.weakSpaceT2Space
  have hc : IsClosed (toWeakSpace ℝ E '' D.K) := (show IsCompact _ from D.compact).isClosed
  obtain ⟨y, hy, heq⟩ := hc.mem_of_tendsto (D.limit x)
    (Eventually.of_forall fun a => ⟨D.F a x, D.values a x, rfl⟩)
  exact (toWeakSpace ℝ E).injective heq ▸ hy

theorem nonexpansive_limit (x y : C) : ‖Q x - Q y‖ ≤ ‖(x : X) - y‖ := by
  exact norm_sub_le_of_weakTendsto (D.limit x) (D.limit y)
    (Eventually.of_forall fun a => D.nonexpansive a x y)

theorem norm_le (hL : ProfileFamily T A L) (x : C) : ‖Q x‖ ≤ relativeChebyshevRadius C := by
  by_contra! h
  obtain ⟨r, hr, hx⟩ := exists_between h
  apply hx.not_ge
  apply norm_le_of_weakTendsto (D.limit x)
  filter_upwards [(hL.profile 1 D.ω D.mem x x.property).eventually (gt_mem_nhds hr)] with a ha
  have hax := D.nonexpansive a x a
  rw [D.zero, sub_zero, norm_sub_rev (x : X)] at hax
  exact hax.trans (le_of_lt ha)

/-- Podnosimy parametr ω do składowej L t, zachowując ten sam zbiór K. -/
theorem comp (hL : ProfileFamily T A L) (t : S) :
    Nonempty (IncrementRepresentation L (Q ∘ onDomain T t)) := by
  have hw := D.mem
  rw [← hL.image_eq 1 t, one_mul] at hw
  obtain ⟨w, hw, heq⟩ := hw
  refine ⟨⟨w, hL.subset t 1 (by rwa [mul_one]), D.K, D.compact,
    fun a x => D.F (onDomain T t a) (onDomain T t x), fun _ _ => D.values _ _,
    ?_, fun _ => D.zero _, ?_⟩⟩
  · intro a x y
    exact (D.nonexpansive _ _ _).trans (T.nonexpansive t _ x.property _ y.property)
  · intro x
    have ht := D.limit (onDomain T t x)
    rw [← heq, WeakTendsto, liftAction, Ultrafilter.coe_map, Tendsto, Filter.map_map] at ht
    exact ht

end IncrementRepresentation

/-- Druga część (3.6) dla dowolnej przestrzeni wartości przyrostów. -/
theorem increments_action (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hL : ProfileFamily T A L) (s t : S) :
    increments E L t ∪ (fun Q => Q ∘ onDomain T t) '' increments E L s ⊆
      increments E L (s * t) := by
  rintro Q (⟨hQ, he⟩ | ⟨P, ⟨⟨D⟩, he⟩, rfl⟩)
  · exact ⟨hQ, fun ν hν => he ν (hL.subset s t hν)⟩
  refine ⟨D.comp hL t, ?_⟩
  intro ν hν z
  obtain ⟨R, hR, ht⟩ := he _ (hL.maps s t hν) z
  rw [liftAction, Ultrafilter.coe_map, Tendsto, Filter.map_map] at ht
  exact ⟨R, hR, ht⟩

/-- Różnica w przestrzeni V(B), przeskalowana przez odwrotność k. -/
def scaledDifference {B : Set Y} (k : ℝ) (x y : B) : differenceSpan B :=
  ⟨k⁻¹ • ((x : Y) - y), (differenceSpan B).smul_mem _ (sub_mem_differenceSpan x.2 y.2)⟩

/-- Jeden słabo zwarty zbiór wszystkich przeskalowanych różnic i przejście
do granicy w drugim argumencie wewnątrz V(B). -/
theorem scaledDifference_limits {B : Set Y} (hw : WeaklyCompact B) (k : ℝ)
    {ι : Type} (u : ι → B) {l : Filter ι} {p : B}
    (hu : WeakTendsto (fun i => (u i : Y)) l (p : Y)) :
    ∃ K : Set (differenceSpan B), WeaklyCompact K ∧
      (∀ x y : B, scaledDifference k x y ∈ K) ∧
      ∀ x : B, WeakTendsto (fun i => scaledDifference k x (u i)) l
        (scaledDifference k x p) := by
  -- W nosi topologię słabą. Oba argumenty różnicy zmieniają się w W.
  let W := toWeakSpace ℝ Y '' B
  let : CompactSpace W := isCompact_iff_compactSpace.mp (show IsCompact W from hw)
  let w (x : B) : W := ⟨toWeakSpace ℝ Y x, x, x.property, rfl⟩
  let g (t : W) : B := ⟨(toWeakSpace ℝ Y).symm t.val, by
    obtain ⟨b, hb, heq⟩ := t.property
    simpa only [← heq, LinearEquiv.symm_apply_apply] using hb⟩
  let f (t : W × W) := scaledDifference k (g t.1) (g t.2)
  have hc : Continuous (fun t => toWeakSpace ℝ (differenceSpan B) (f t)) := by
    apply WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ (differenceSpan B)).flip
    intro φ
    obtain ⟨ψ, hext, _⟩ := exists_extension_norm_eq (differenceSpan B) φ
    have hψ : Continuous (fun t : W => ψ (g t : Y)) :=
      (WeakBilin.eval_continuous (topDualPairing ℝ Y).flip ψ).comp continuous_subtype_val
    change Continuous (fun t => φ (f t))
    simp only [← hext]
    change Continuous (fun t : W × W => ψ (k⁻¹ • ((g t.1 : Y) - g t.2)))
    simp only [map_smul, map_sub]
    exact ((hψ.comp continuous_fst).sub (hψ.comp continuous_snd)).const_smul (k⁻¹ : ℝ)
  refine ⟨range f, ?_, fun x y => ⟨(w x, w y), rfl⟩, ?_⟩
  · unfold WeaklyCompact
    rw [← range_comp]
    exact isCompact_range hc
  · intro x
    have ht : Tendsto (fun i => w (u i)) l (𝓝 (w p)) := tendsto_subtype_rng.mpr hu
    have hx : Tendsto (fun _ : ι => w x) l (𝓝 (w x)) := tendsto_const_nhds
    exact (hc.tendsto (w x, w p)).comp (hx.prodMk_nhds ht)

theorem add_mem_closure_affineSpan {B : Set Y} {p z : Y}
    (hp : p ∈ B) (hz : z ∈ differenceSpan B) :
    p + z ∈ closure (affineSpan ℝ B : Set Y) := by
  let D := (affineSpan ℝ B : Set Y)
  have hsub : (vectorSpan ℝ B : Set Y) ⊆ (fun v => p + v) ⁻¹' closure D := by
    intro v hv
    change p + v ∈ closure D
    rw [add_comm]
    exact subset_closure (vadd_mem_affineSpan_of_mem_affineSpan_of_mem_vectorSpan
      (subset_affineSpan ℝ B hp) hv)
  have hz' : z ∈ closure (vectorSpan ℝ B : Set Y) := hz
  exact closure_minimal hsub (isClosed_closure.preimage (continuous_const.add continuous_id)) hz'

variable {d : S} {k : ℝ} {U : C → Y}

/-- Odwzorowanie U z przeciwdziedziną ograniczoną do B. -/
def inImageHull (U : C → Y) (x : C) : imageHull U :=
  ⟨U x, subset_closure (subset_convexHull ℝ _ (mem_range_self x))⟩

omit [Monoid S] in
/-- Warunek ucieczki dla każdego środka p w B. -/
theorem HasImageProfile.escapes (hU : HasImageProfile L d k U) (p : imageHull U) :
    Escapes L d (fun x => scaledDifference k (inImageHull U x) p) := by
  intro ν hν z
  let : Nonempty C := nonempty_of_neBot (ν : Filter C)
  obtain ⟨F⟩ := exists_ultrafilterDistanceFamily hU.compact.isBounded U
    (fun x => (inImageHull U x).property)
  have ht (y : Y) : Tendsto (fun b => ‖U b - y‖) (ν : Filter C) (𝓝 (F.profile ν y)) := by
    simpa only [dist_eq_norm, norm_sub_rev] using F.tendsto ν y
  let y := (p : Y) + k • (z : Y)
  have hy : y ∈ closure (affineSpan ℝ (imageHull U) : Set Y) :=
    add_mem_closure_affineSpan p.property ((differenceSpan (imageHull U)).smul_mem k z.property)
  refine ⟨k⁻¹ * F.profile ν y, ?_, ?_⟩
  · apply (le_inv_mul_iff₀ hU.pos).mpr
    exact le_on_closure_affineSpan_of_constant (convex_convexHull ℝ (range U)).closure
      ((F.convex ν).subset (subset_univ _) (affineSpan ℝ (imageHull U)).convex)
      (fun x hx => tendsto_nhds_unique (ht x) (hU.profile ν hν x hx))
      (F.lipschitz ν).continuous.continuousOn hy
  · refine ((ht y).const_mul k⁻¹).congr' (Eventually.of_forall fun b => ?_)
    change k⁻¹ * ‖U b - ((p : Y) + k • (z : Y))‖ =
      ‖k⁻¹ • (U b - (p : Y)) - (z : Y)‖
    conv_lhs =>
      rw [← sub_sub, ← Real.norm_of_nonneg (inv_nonneg.mpr hU.pos.le), ← norm_smul,
        smul_sub, inv_smul_smul₀ hU.pos.ne']

/-- Pierwsza część (3.6). -/
theorem increments_nonempty (hL : ProfileFamily T A L) (hU : HasImageProfile L d k U) :
    (increments (differenceSpan (imageHull U)) L d).Nonempty := by
  obtain ⟨ω, hω⟩ := hL.nonempty 1
  obtain ⟨p, hp, hlim⟩ := hU.compact.exists_weak_ultrafilter_limit U
    (fun x => (inImageHull U x).property) ω
  let q : imageHull U := ⟨p, hp⟩
  obtain ⟨K, hw, hm, ht⟩ := scaledDifference_limits hU.compact k (inImageHull U)
    (p := q) (l := (ω : Filter C)) hlim
  refine ⟨_, ⟨⟨ω, hω, K, hw, fun a x => scaledDifference k (inImageHull U x) (inImageHull U a),
    fun _ _ => hm _ _, ?_, ?_, fun x => ht (inImageHull U x)⟩⟩, hU.escapes q⟩
  · intro a x y
    change ‖k⁻¹ • (U x - U a) - k⁻¹ • (U y - U a)‖ ≤ ‖(x : X) - y‖
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hU.pos.le)]
    exact (mul_le_mul_of_nonneg_left (hU.lipschitz x y) (inv_nonneg.mpr hU.pos.le)).trans_eq
      (inv_mul_cancel_left₀ hU.pos.ne' _)
  · intro a
    apply Subtype.ext
    change k⁻¹ • (U a - U a) = (0 : Y)
    rw [sub_self, smul_zero]

end Publication9.Revision20261222
