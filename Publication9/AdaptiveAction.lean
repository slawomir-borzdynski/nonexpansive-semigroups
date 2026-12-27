module

public import Publication9.ActionCandidates
public import Publication9.PredictionLimits
public import Publication9.Adaptive

/-! Adaptive candidate lists on one fixed active cell. No interval subdivision
or iteration over the whole partition is performed in this module. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators
namespace Publication9

/-- Each new entry is legal for the actual complete preceding history. -/
inductive AdaptiveLegal {B : Type} (allowed : List B → B → Prop) : List B → Prop
  | nil : AdaptiveLegal allowed []
  | snoc {l : List B} {b : B} : AdaptiveLegal allowed l → allowed l b →
      AdaptiveLegal allowed (l ++ [b])

/-- Indexed access recovers each candidate's condition for its own actual prefix. -/
theorem AdaptiveLegal.prefix {B : Type} {allowed : List B → B → Prop} {l : List B}
    (hl : AdaptiveLegal allowed l) :
    ∀ i : Fin l.length, allowed (l.take i.val) (l.get i) := by
  induction hl with
  | nil => intro i; exact Fin.elim0 i
  | @snoc l b hl hb ih =>
    intro i
    by_cases hi : i.val < l.length
    · have ht : (l ++ [b]).take i.val = l.take i.val := by
        simp [List.take_append, Nat.sub_eq_zero_of_le hi.le]
      have hg : (l ++ [b]).get i = l.get ⟨i.val, hi⟩ := by
        simp only [List.get_eq_getElem, List.getElem_append_left hi]
      rw [ht, hg]
      exact ih ⟨i.val, hi⟩
    · have heq : i.val = l.length := by
        have hip := i.isLt
        simp only [List.length_append, List.length_singleton] at hip
        omega
      simpa only [List.get_eq_getElem, heq, List.take_left, List.getElem_append,
        Nat.lt_irrefl, dite_false, Nat.sub_self, List.getElem_cons_zero] using hb

variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

/-- A fixed weak-return ultrafilter and eventual extensions imply the exact
weak-closure hypothesis of adaptive_finite_averaging. -/
theorem adaptive_averaging_of_eventual_allowed (hw : WeaklyCompact K) (x : K)
    (z : S → X) (hz : ∀ r, z r ∈ K) (η : Ultrafilter S)
    (hreturn : WeakTendsto z (η : Filter S) x.val)
    (allowed : List S → S → Prop)
    (hnext : ∀ l, AdaptiveLegal allowed l → ∀ᶠ r in (η : Filter S), allowed l r)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ l, AdaptiveLegal allowed l ∧ ∃ w : Fin l.length → ℝ,
      (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
        ‖(∑ i, w i • z (l.get i)) - x.val‖ < τ := by
  refine adaptive_finite_averaging K hw x.val x.property z hz
    {l | AdaptiveLegal allowed l} AdaptiveLegal.nil ?_ τ hτ
  intro l hl
  change toWeakSpace ℝ X x.val ∈ closure
    (toWeakSpace ℝ X '' {y | ∃ b, AdaptiveLegal allowed (l ++ [b]) ∧ z b = y})
  apply isClosed_closure.mem_of_tendsto hreturn
  filter_upwards [hnext l hl] with r hr
  exact subset_closure ⟨z r, ⟨r, AdaptiveLegal.snoc hl hr, rfl⟩, rfl⟩

variable [Semigroup S] {T : NonexpansiveAction S K}

/-- The geometric constraints, without fixing any weak neighbourhood of x. -/
def ActionCandidateAllowed (T : NonexpansiveAction S K) (x : X) (a g : S) (ρ : ℝ)
    (Q : List S → Set X) (C : Set X) {ι : Type} (J : Finset ι)
    (h : ι → S) (m : ι → X) (error : ℕ → ℝ) (l : List S) (r : S) : Prop :=
  ρ - error l.length < Metric.infDist (T.map (g * r) x) (Q l) ∧
    (∀ p ∈ C, ‖T.map (g * r) x - p‖ < ρ + error l.length) ∧
    (∀ j ∈ J, ‖m j - T.map (h j * r) x‖ < ρ + error l.length) ∧
    (∀ s ∈ l, ‖T.map (a * s) x - T.map (a * r) x‖ < ρ + error l.length)

/-- History-dependent compact sets may be supplied by the prediction construction. -/
theorem exists_adaptive_action_mean {L : Set (Ultrafilter S)} (x : K)
    (hw : WeaklyCompact K) (hsurj : ∀ s, LeftTranslate s '' L = L)
    {ρ : ℝ} (hflat : FlatProfiles T L x.val ρ) {ω : Ultrafilter S} (hω : ω ∈ L)
    (a g : S) (hreturn : WeakTendsto (fun r => T.map r x.val) (ω : Filter S) x.val)
    (Q : List S → Set X) (hQ : ∀ l, IsCompact (Q l))
    (hQne : ∀ l, (Q l).Nonempty) (hQK : ∀ l, Q l ⊆ K)
    {C : Set X} (hC : IsCompact C) (hCK : C ⊆ K)
    {ι : Type} (J : Finset ι) (h : ι → S) (m : ι → X) (hm : ∀ j ∈ J, m j ∈ K)
    (error : ℕ → ℝ) (herror : ∀ n, 0 < error n) {τ : ℝ} (hτ : 0 < τ) :
    ∃ l, AdaptiveLegal (ActionCandidateAllowed T x.val a g ρ Q C J h m error) l ∧
      ∃ w : Fin l.length → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
        ‖(∑ i, w i • T.map (a * l.get i) x.val) - x.val‖ < τ := by
  classical
  have hpre : ω ∈ LeftTranslate a '' L := (hsurj a).symm ▸ hω
  obtain ⟨η, hη, hmap⟩ := hpre
  refine adaptive_averaging_of_eventual_allowed hw x (fun r => T.map (a * r) x.val)
    (fun r => T.mapsTo (a * r) x.property) η (weakReturn_left_mul a hmap hreturn)
    (ActionCandidateAllowed T x.val a g ρ Q C J h m error) ?_ hτ
  intro l _hl
  let E := l.toFinset.image (fun s => T.map (a * s) x.val)
  have hE : ∀ p ∈ E, p ∈ K := by
    rintro p hp
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp
    exact T.mapsTo (a * s) x.property
  have hall := eventually_action_candidate hsurj hflat hη a g hmap hreturn
    (hQ l) (hQne l) (hQK l) hC hCK J h m hm E hE
    (show (Set.univ : Set (WeakSpace ℝ X)) ∈ 𝓝 (toWeakSpace ℝ X x.val) from univ_mem)
    (herror l.length)
  filter_upwards [hall] with r hr
  refine ⟨hr.2.1, hr.2.2.1, hr.2.2.2.1, ?_⟩
  intro s hs
  have hp : T.map (a * s) x.val ∈ E :=
    Finset.mem_image.mpr ⟨s, List.mem_toFinset.mpr hs, rfl⟩
  simpa only [norm_sub_rev] using hr.2.2.2.2 _ hp

/-- Instantiate the prediction references and previous colours by actual orbits. -/
def actionPredictionData (T : NonexpansiveAction S K) (x : K)
    (P : ColourPartition) (active : Fin P.size) (past : Finset (Fin P.size))
    (m : Fin P.size → X) (hm : ∀ i ∈ past, m i ∈ K)
    (h : Fin P.size → S) (l : List S) : PredictionData K l.length S where
  partition := P
  active := active
  past := past
  mean := m
  mean_mem := hm
  prior := fun i => T.map (h active * l.get i) x.val
  prior_mem := fun i => T.mapsTo (h active * l.get i) x.property
  reference := fun ξ i => T.map (h i * ξ) x.val
  reference_mem := fun ξ i => T.mapsTo (h i * ξ) x.property

/-- The prediction compact is genuinely built for every possible preceding list,
then all candidate conditions are retained by a positive finite average. -/
theorem exists_predicted_adaptive_action_mean {L : Set (Ultrafilter S)} (x : K)
    (hw : WeaklyCompact K) (hc : Convex ℝ K) (hd : Metric.diam K = 1)
    (hsurj : ∀ s, LeftTranslate s '' L = L) {ρ : ℝ} (hflat : FlatProfiles T L x.val ρ)
    {ω : Ultrafilter S} (hω : ω ∈ L)
    (hreturn : WeakTendsto (fun r => T.map r x.val) (ω : Filter S) x.val)
    (A : ColourResponse K) (P : ColourPartition) (active : Fin P.size)
    (past : Finset (Fin P.size)) (m : Fin P.size → X) (hm : ∀ i ∈ past, m i ∈ K)
    (h : Fin P.size → S) (g : S) (γ : Icc (0 : ℝ) 1 → X)
    (hγ : Continuous γ) (hγK : ∀ t, γ t ∈ K)
    (error : ℕ → ℝ) (herror : ∀ n, 0 < error n) {τ : ℝ} (hτ : 0 < τ) :
    ∃ q : (l : List S) → PredictionWeights l.length → X,
      (∀ l θ, q l θ ∈ K) ∧
      (∀ l θ, WeakTendsto (fun ξ => (A.toFun
        ((actionPredictionData T x P active past m hm h l).colouring hc θ ξ)).val)
        (ω : Filter S) (q l θ)) ∧
      (∀ l θ θ', ‖q l θ - q l θ'‖ ≤ colouringMeasure.real (P.cell active) *
        ∑ j, |θ.val j - θ'.val j|) ∧
      ∃ l, AdaptiveLegal (ActionCandidateAllowed T x.val (h active) g ρ
        (fun history => predictionTestSet (q history) γ) (range γ) past h m error) l ∧
        ∃ w : Fin l.length → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
          ‖(∑ i, w i • T.map (h active * l.get i) x.val) - x.val‖ < τ := by
  let D := fun l => actionPredictionData T x P active past m hm h l
  choose q hq hlim hb hlip hQ hQne hQK using
    fun l => exists_prediction_compact (D l) hc hw hd A ω γ hγ hγK
  let : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hav := exists_adaptive_action_mean x hw hsurj hflat hω (h active) g hreturn
    (fun l => predictionTestSet (q l) γ) hQ hQne hQK (isCompact_range hγ)
    (by rintro _ ⟨t, rfl⟩; exact hγK t) past h m hm error herror hτ
  exact ⟨q, hq, hlim, hb, hav⟩

end Publication9
