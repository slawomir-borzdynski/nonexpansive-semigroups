module

public import Publication9.FamilySubdivision
public import Publication9.FamilyResponseSurface

/-! Prefix-dependent compact comparison sets, fixed before each candidate
in Main-2026-12-11.tex `lem:curve-deformation`. -/
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped BigOperators Pointwise
namespace Publication9
variable {X A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} {P : ColourPartition}

namespace ColourFamily

/-- Indices already chosen in earlier cells, followed by the current prefix. -/
def historyIndices (i : Fin P.size) (p : CellPrefix (fun _ => ColourCellData A X) i)
    (l : List A) : List A := (List.ofFn (fun j : Fin i.val => (p j).indices)).flatten ++ l

/-- A finite hull containing x and all coordinates of all previous indices.
Including unused coordinates only enlarges the manuscript's compact D_n. -/
def historyHull (F : ColourFamily K P A) (x : K) (i : Fin P.size)
    (p : CellPrefix (fun _ => ColourCellData A X) i) (l : List A) : Set X :=
  convexHull ℝ (insert x.val (range (fun z : Fin (historyIndices i p l).length × Fin P.size =>
    F.values ((historyIndices i p l).get z.1) z.2)))

theorem historyHull_isCompact (F : ColourFamily K P A) (x : K) (i : Fin P.size)
    (p : CellPrefix (fun _ => ColourCellData A X) i) (l : List A) :
    IsCompact (F.historyHull x i p l) := by
  unfold historyHull
  exact ((Set.finite_range _).insert x.val).isCompact_convexHull ℝ

theorem historyHull_subset (F : ColourFamily K P A) (x : K) (hc : Convex ℝ K)
    (i : Fin P.size) (p : CellPrefix (fun _ => ColourCellData A X) i) (l : List A) :
    F.historyHull x i p l ⊆ K := by
  apply convexHull_min _ hc
  rintro z (rfl | ⟨j, rfl⟩)
  · exact x.property
  · exact F.mem _ _

/-- All surface values with time in [0,1] and target coordinates in D. -/
def surfaceImage (Φ : Icc (0 : ℝ) 1 × (Fin P.size → K) → X)
    (D : Set X) (hDK : D ⊆ K) : Set X :=
  range (fun z : Icc (0 : ℝ) 1 × (Fin P.size → D) =>
    Φ (z.1, fun i => ⟨(z.2 i).val, hDK (z.2 i).property⟩))

theorem surfaceImage_isCompact (Φ : Icc (0 : ℝ) 1 × (Fin P.size → K) → X)
    (hΦ : Continuous Φ) (D : Set X) (hDK : D ⊆ K) (hD : IsCompact D) :
    IsCompact (surfaceImage Φ D hDK) := by
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  apply isCompact_range
  apply hΦ.comp
  fun_prop

/-- The compact set K_n = D_n ∪ (Q_n+Q_n)/2. -/
def historyTests (F : ColourFamily K P A) (x : K) (hc : Convex ℝ K)
    (Φ : Icc (0 : ℝ) 1 × (Fin P.size → K) → X) (i : Fin P.size)
    (p : CellPrefix (fun _ => ColourCellData A X) i) (l : List A) : Set X :=
  let D := F.historyHull x i p l
  let Q := surfaceImage Φ D (F.historyHull_subset x hc i p l)
  D ∪ (1 / 2 : ℝ) • (Q + Q)

theorem historyTests_isCompact (F : ColourFamily K P A) (x : K) (hc : Convex ℝ K)
    (Φ : Icc (0 : ℝ) 1 × (Fin P.size → K) → X) (hΦ : Continuous Φ)
    (i : Fin P.size) (p : CellPrefix (fun _ => ColourCellData A X) i) (l : List A) :
    IsCompact (F.historyTests x hc Φ i p l) := by
  have hD := F.historyHull_isCompact x i p l
  have hQ := surfaceImage_isCompact Φ hΦ _ (F.historyHull_subset x hc i p l) hD
  exact hD.union ((hQ.add hQ).smul (1 / 2 : ℝ))

theorem historyTests_subset (F : ColourFamily K P A) (x : K) (hc : Convex ℝ K)
    (Φ : Icc (0 : ℝ) 1 × (Fin P.size → K) → X) (hΦK : ∀ z, Φ z ∈ K)
    (i : Fin P.size) (p : CellPrefix (fun _ => ColourCellData A X) i) (l : List A) :
    F.historyTests x hc Φ i p l ⊆ K := by
  intro z hz
  rcases hz with hz | hz
  · exact F.historyHull_subset x hc i p l hz
  · obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hw
    obtain ⟨za, rfl⟩ := ha
    obtain ⟨zb, rfl⟩ := hb
    have h := hc
      (hΦK (za.1, fun j => ⟨(za.2 j).val, F.historyHull_subset x hc i p l (za.2 j).property⟩))
      (hΦK (zb.1, fun j => ⟨(zb.2 j).val, F.historyHull_subset x hc i p l (zb.2 j).property⟩)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simpa only [smul_add] using h

variable [CompleteSpace X]

/-- Concrete ordered adaptive data with the actual compact test sets from
the deformation proof; every selected index is retained in the refinement. -/
theorem exists_surface_test_subdivision (O : OrderedColourPartition)
    (F : ColourFamily K O.partition A) (R : ColourResponse K)
    (hw : WeaklyCompact K) (hc : Convex ℝ K) (hd : Metric.diam K = 1)
    (x : K) (ω : Ultrafilter A) (η : Fin O.partition.size → Ultrafilter A)
    (r : ℝ) (hr : 0 < r) (hflat : ∀ i, F.FlatAlong R (η i) r)
    (hweak : ∀ i, WeakTendsto (fun a => F.values a i) (η i : Filter A) x.val)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ Φ : Icc (0 : ℝ) 1 × (Fin O.partition.size → K) → X,
      (∀ z, Φ z ∈ K) ∧
      (∀ z, WeakTendsto (fun a => (R.coarsen O.partition hc).curve
        (Colouring.ofIndex O.partition (fun i => (z.2 i).val) (fun i => (z.2 i).property))
        (F.colouring a) z.1) (ω : Filter A) (Φ z)) ∧ LipschitzWith 2 Φ ∧
      ∃ d : Fin O.partition.size → ColourCellData A X,
        (∀ i, AdaptiveLegal (F.CandidateAllowed R r
          (F.historyTests x hc Φ i (fun j => d ⟨j.val, j.isLt.trans i.isLt⟩))
          (O.partition.childError (r / 2) i)) (d i).indices) ∧
        (∀ i, ‖(O.familySubdivision d).means (O.familyValues F d) i - x.val‖ < τ) ∧
        (∑ b : (O.familySubdivision d).Label,
          O.partition.childError (r / 2) b.1 b.2.val) ≤ r / 16 := by
  obtain ⟨Φ, hΦK, hΦweak, hΦlip⟩ := F.exists_response_surface R hw hc hd ω
  refine ⟨Φ, hΦK, hΦweak, hΦlip, ?_⟩
  exact O.exists_familySubdivision F R hw x η r hr hflat hweak
    (F.historyTests x hc Φ) (F.historyTests_isCompact x hc Φ hΦlip.continuous)
    (F.historyTests_subset x hc Φ hΦK) hτ

end ColourFamily
end Publication9
