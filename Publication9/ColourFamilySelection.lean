module

public import Publication9.AdaptiveAction
public import Publication9.AdaptiveCellChoice
public import Publication9.SimultaneousAverages

/-! Adaptive selection for the arbitrary indexed family in
Main-2026-12-11.tex `lem:curve-deformation`. There is no semigroup action
and no identification of the reference family with its weak limit. -/
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators
namespace Publication9
variable {X A : Type} [NormedAddCommGroup X] {K : Set X} {P : ColourPartition}

/-- The finite tuples f^a, before any choice of candidate indices. -/
structure ColourFamily (K : Set X) (P : ColourPartition) (A : Type) where
  values : A → Fin P.size → X
  mem : ∀ a i, values a i ∈ K

namespace ColourFamily

def colouring (F : ColourFamily K P A) (a : A) : Colouring K :=
  Colouring.ofIndex P (F.values a) (F.mem a)

/-- Flatness includes both aggregate values and every coordinate (the two
requirements in eq:local-distance-profile). -/
def FlatAlong (F : ColourFamily K P A) (R : ColourResponse K) (ω : Ultrafilter A)
    (r : ℝ) : Prop :=
  (∀ p ∈ K, Tendsto (fun a => ‖(R.toFun (F.colouring a)).val - p‖)
    (ω : Filter A) (𝓝 r)) ∧
  ∀ i, ∀ p ∈ K, Tendsto (fun a => ‖F.values a i - p‖) (ω : Filter A) (𝓝 r)

/-- The next index is constrained by its own prefix, rather than only by
its value in the active coordinate. -/
def CandidateAllowed (F : ColourFamily K P A) (R : ColourResponse K) (r : ℝ)
    (Q : List A → Set X) (error : ℕ → ℝ) (history : List A) (a : A) : Prop :=
  (∀ p ∈ Q history, |‖(R.toFun (F.colouring a)).val - p‖ - r| < error history.length) ∧
  ∀ i, ∀ p ∈ Q history, |‖F.values a i - p‖ - r| < error history.length

/-- One compactness event controls the aggregate and all coordinates. -/
theorem eventually_candidate (F : ColourFamily K P A) (R : ColourResponse K)
    (ω : Ultrafilter A) (r : ℝ) (hflat : F.FlatAlong R ω r)
    (Q : List A → Set X) (hQ : ∀ l, IsCompact (Q l)) (hQK : ∀ l, Q l ⊆ K)
    (error : ℕ → ℝ) (he : ∀ n, 0 < error n) (l : List A) :
    ∀ᶠ a in (ω : Filter A), F.CandidateAllowed R r Q error l a := by
  have hout := eventually_uniform_norm_profile
    (fun a => (R.toFun (F.colouring a)).val) (ω : Filter A)
    (hQ l) r (fun p hp => hflat.1 p (hQK l hp)) (he l.length)
  have hcoords : ∀ᶠ a in (ω : Filter A), ∀ i, ∀ p ∈ Q l,
      |‖F.values a i - p‖ - r| < error l.length := by
    apply Filter.eventually_all.mpr
    intro i
    exact eventually_uniform_norm_profile (fun a => F.values a i) (ω : Filter A)
      (hQ l) r (fun p hp => hflat.2 i p (hQK l hp)) (he l.length)
  exact hout.and hcoords

variable [NormedSpace ℝ X]

/-- Adaptive Mazur averaging for a family coordinate with a prescribed weak
limit, retaining every compact comparison for its actual preceding history. -/
theorem exists_adaptive_mean (F : ColourFamily K P A) (R : ColourResponse K)
    (hw : WeaklyCompact K) (x : K) (i : Fin P.size)
    (η : Ultrafilter A) (r : ℝ) (hflat : F.FlatAlong R η r)
    (hweak : WeakTendsto (fun a => F.values a i) (η : Filter A) x.val)
    (Q : List A → Set X) (hQ : ∀ l, IsCompact (Q l)) (hQK : ∀ l, Q l ⊆ K)
    (error : ℕ → ℝ) (he : ∀ n, 0 < error n) {τ : ℝ} (hτ : 0 < τ) :
    ∃ l, AdaptiveLegal (F.CandidateAllowed R r Q error) l ∧
      ∃ w : Fin l.length → ℝ, (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧
        ‖(∑ j, w j • F.values (l.get j) i) - x.val‖ < τ := by
  apply adaptive_averaging_of_eventual_allowed hw x (fun a => F.values a i)
    (fun a => F.mem a i) η hweak (F.CandidateAllowed R r Q error)
  · intro l _
    exact F.eventually_candidate R η r hflat Q hQ hQK error he l
  · exact hτ

end ColourFamily

/-- Data selected on a single cell, retaining the witnessing indices. -/
structure ColourCellData (A X : Type) where
  indices : List A
  weights : Fin indices.length → ℝ
  pos : ∀ j, 0 < weights j
  sum : ∑ j, weights j = 1

namespace ColourCellData
variable [NormedSpace ℝ X]
def mean (d : ColourCellData A X) (F : ColourFamily K P A) (i : Fin P.size) : X :=
  ∑ j, d.weights j • F.values (d.indices.get j) i

theorem mean_mem (d : ColourCellData A X) (F : ColourFamily K P A) (hc : Convex ℝ K)
    (i : Fin P.size) : d.mean F i ∈ K :=
  hc.sum_mem (fun j _ => (d.pos j).le) d.sum (fun _ _ => F.mem _ _)
end ColourCellData

namespace ColourFamily
variable [NormedSpace ℝ X]

/-- Choices on all cells may depend on all data from earlier cells and on
the current within-cell prefix. This is the ordered-tree selection in the
new deformation lemma, before constructing the prediction test sets. -/
theorem exists_cell_data (F : ColourFamily K P A) (R : ColourResponse K)
    (hw : WeaklyCompact K) (x : K) (η : Fin P.size → Ultrafilter A)
    (r : ℝ) (hflat : ∀ i, F.FlatAlong R (η i) r)
    (hweak : ∀ i, WeakTendsto (fun a => F.values a i) (η i : Filter A) x.val)
    (Q : (i : Fin P.size) → CellPrefix (fun _ => ColourCellData A X) i → List A → Set X)
    (hQ : ∀ i p l, IsCompact (Q i p l)) (hQK : ∀ i p l, Q i p l ⊆ K)
    (error : Fin P.size → ℕ → ℝ) (he : ∀ i n, 0 < error i n)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ d : Fin P.size → ColourCellData A X, ∀ i,
      AdaptiveLegal (F.CandidateAllowed R r
        (Q i (fun j => d ⟨j.val, j.isLt.trans i.isLt⟩)) (error i)) (d i).indices ∧
      ‖(d i).mean F i - x.val‖ < τ := by
  apply exists_adaptive_cell_choices (fun _ => ColourCellData A X)
    (fun i p d => AdaptiveLegal (F.CandidateAllowed R r (Q i p) (error i)) d.indices ∧
      ‖d.mean F i - x.val‖ < τ)
  intro i p
  obtain ⟨l, hl, w, hwpos, hwsum, hclose⟩ :=
    F.exists_adaptive_mean R hw x i (η i) r (hflat i) (hweak i)
      (Q i p) (hQ i p) (hQK i p) (error i) (he i) hτ
  exact ⟨⟨l, w, hwpos, hwsum⟩, hl, hclose⟩

end ColourFamily
end Publication9
