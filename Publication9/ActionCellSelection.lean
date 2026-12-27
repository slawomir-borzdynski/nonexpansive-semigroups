module
public import Publication9.AdaptiveCellChoice
public import Publication9.AdaptiveAction

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators
namespace Publication9

/-- Raw data for one coarse cell; positivity ensures its mean is K-valued independently of legality. -/
structure ActionCellData (S X : Type) where
  factors : List S
  weights : Fin factors.length → ℝ
  pos : ∀ j, 0 < weights j
  sum : ∑ j, weights j = 1
  prediction : (history : List S) → PredictionWeights history.length → X

variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X} [Semigroup S]
namespace ActionCellData

def mean (d : ActionCellData S X) (T : NonexpansiveAction S K) (x : K) (a : S) : X :=
  ∑ j, d.weights j • T.map (a * d.factors.get j) x.val

theorem mean_mem (d : ActionCellData S X) (T : NonexpansiveAction S K) (hc : Convex ℝ K)
    (x : K) (a : S) : d.mean T x a ∈ K :=
  hc.sum_mem (fun j _ => (d.pos j).le) d.sum (fun j _ => T.mapsTo (a * d.factors.get j) x.property)
end ActionCellData

def cellPast {N : ℕ} (i : Fin N) : Finset (Fin N) := Finset.univ.filter (fun j => j.val < i.val)

def actionPrefixMeans {N : ℕ} (T : NonexpansiveAction S K) (x : K) (h : Fin N → S)
    (i : Fin N) (p : Fin i.val → ActionCellData S X) (j : Fin N) : X :=
  if hj : j.val < i.val then (p ⟨j.val, hj⟩).mean T x (h j) else x.val

theorem actionPrefixMeans_mem {N : ℕ} (T : NonexpansiveAction S K) (hc : Convex ℝ K)
    (x : K) (h : Fin N → S) (i : Fin N) (p : Fin i.val → ActionCellData S X) (j : Fin N) :
    actionPrefixMeans T x h i p j ∈ K := by
  unfold actionPrefixMeans
  split_ifs
  · exact ActionCellData.mean_mem _ T hc x _
  · exact x.property

/-- Every local property retained from the adaptive one-cell construction. -/
def ActionCellGood (T : NonexpansiveAction S K) (hc : Convex ℝ K) (x : K)
    (A : ColourResponse K) (P : ColourPartition) (h : Fin P.size → S) (g : S)
    (γ : Icc (0 : ℝ) 1 → X) (ω : Ultrafilter S) (ρ : ℝ)
    (error : Fin P.size → ℕ → ℝ) (τ : ℝ) (i : Fin P.size)
    (p : Fin i.val → ActionCellData S X) (d : ActionCellData S X) : Prop :=
  let m := actionPrefixMeans T x h i p
  let hm := fun j (_ : j ∈ cellPast i) => actionPrefixMeans_mem T hc x h i p j
  (∀ l θ, d.prediction l θ ∈ K) ∧
  (∀ l θ, WeakTendsto (fun ξ => (A.toFun
    ((actionPredictionData T x P i (cellPast i) m hm h l).colouring hc θ ξ)).val)
    (ω : Filter S) (d.prediction l θ)) ∧
  (∀ l θ θ', ‖d.prediction l θ - d.prediction l θ'‖ ≤ colouringMeasure.real (P.cell i) *
    ∑ j, |θ.val j - θ'.val j|) ∧
  AdaptiveLegal (ActionCandidateAllowed T x.val (h i) g ρ
    (fun history => predictionTestSet (d.prediction history) γ) (range γ) (cellPast i) h m (error i)) d.factors ∧
  ‖d.mean T x (h i) - x.val‖ < τ

theorem exists_good_action_cell {L : Set (Ultrafilter S)} (T : NonexpansiveAction S K)
    (x : K) (hw : WeaklyCompact K) (hc : Convex ℝ K) (hd : Metric.diam K = 1)
    (hsurj : ∀ s, LeftTranslate s '' L = L) {ρ : ℝ} (hflat : FlatProfiles T L x.val ρ)
    {ω : Ultrafilter S} (hω : ω ∈ L)
    (hreturn : WeakTendsto (fun r => T.map r x.val) (ω : Filter S) x.val)
    (A : ColourResponse K) (P : ColourPartition) (h : Fin P.size → S) (g : S)
    (γ : Icc (0 : ℝ) 1 → X) (hγ : Continuous γ) (hγK : ∀ t, γ t ∈ K)
    (error : Fin P.size → ℕ → ℝ) (he : ∀ i n, 0 < error i n) {τ : ℝ} (hτ : 0 < τ)
    (i : Fin P.size) (p : Fin i.val → ActionCellData S X) :
    ∃ d, ActionCellGood T hc x A P h g γ ω ρ error τ i p d := by
  let m := actionPrefixMeans T x h i p
  have hm : ∀ j ∈ cellPast i, m j ∈ K := fun j _ => actionPrefixMeans_mem T hc x h i p j
  obtain ⟨q, hqK, hqlim, hqlip, l, hlegal, w, hwpos, hwsum, hclose⟩ :=
    exists_predicted_adaptive_action_mean x hw hc hd hsurj hflat hω hreturn
      A P i (cellPast i) m hm h g γ hγ hγK (error i) (he i) hτ
  exact ⟨⟨l, w, hwpos, hwsum, q⟩, hqK, hqlim, hqlip, hlegal, hclose⟩

/-- The locally adaptive constructions can be performed on all ordered coarse cells. -/
theorem exists_all_good_action_cells {L : Set (Ultrafilter S)} (T : NonexpansiveAction S K)
    (x : K) (hw : WeaklyCompact K) (hc : Convex ℝ K) (hd : Metric.diam K = 1)
    (hsurj : ∀ s, LeftTranslate s '' L = L) {ρ : ℝ} (hflat : FlatProfiles T L x.val ρ)
    {ω : Ultrafilter S} (hω : ω ∈ L)
    (hreturn : WeakTendsto (fun r => T.map r x.val) (ω : Filter S) x.val)
    (A : ColourResponse K) (P : ColourPartition) (h : Fin P.size → S) (g : S)
    (γ : Icc (0 : ℝ) 1 → X) (hγ : Continuous γ) (hγK : ∀ t, γ t ∈ K)
    (error : Fin P.size → ℕ → ℝ) (he : ∀ i n, 0 < error i n) {τ : ℝ} (hτ : 0 < τ) :
    ∃ d : Fin P.size → ActionCellData S X, ∀ i,
      ActionCellGood T hc x A P h g γ ω ρ error τ i
        (fun j => d ⟨j.val, j.isLt.trans i.isLt⟩) (d i) := by
  apply exists_adaptive_cell_choices (fun _ => ActionCellData S X)
    (fun i p d => ActionCellGood T hc x A P h g γ ω ρ error τ i p d)
  intro i p
  exact exists_good_action_cell T x hw hc hd hsurj hflat hω hreturn
    A P h g γ hγ hγK error he hτ i p

end Publication9
