module

public import Publication9.FamilyDeformation
public import Publication9.ActionResponseLift

/-! The arbitrary-family deformation specialized to the action in
Main-2026-12-11.tex `lem:switching-obstruction`. The orbit starts at y,
while x is its weak limit; no return of y to itself is assumed. -/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Semigroup S] {K : Set X}

namespace NonexpansiveAction

def colourFamily (T : NonexpansiveAction S K) (P : ColourPartition)
    (labels : Fin P.size → S) (y : K) : ColourFamily K P S where
  values a i := T.map (labels i * a) y.val
  mem a i := T.mapsTo (labels i * a) y.property

/-- Coarse tuples agree with the labelled reference used by OrbitResponse. -/
theorem colourFamily_colouring (T : NonexpansiveAction S K) (P : ColourPartition)
    (labels : Fin P.size → S) (y : K) (a : S) :
    (T.colourFamily P labels y).colouring a =
      orbitColouring T ((P.index.map labels).map (fun s => s * a))
        ((P.step.map labels).map _) y := by
  apply Subtype.ext
  change simpleColourL1 _ = simpleColourL1 _
  congr 1

/-- Flatness of the entire response family follows from the orbit equation. -/
theorem colourFamily_flatAlong (T : NonexpansiveAction S K) (P : ColourPartition)
    (labels : Fin P.size → S) (y : K) (R : ColourResponse K) (g : S)
    (hR : OrbitResponse T R (P.index.map labels) (P.step.map labels) g)
    (L : Set (Ultrafilter S)) (hsurj : ∀ s, LeftTranslate s '' L = L)
    {r : ℝ} (hflat : FlatProfiles T L y.val r) (ω : Ultrafilter S) (hω : ω ∈ L) :
    (T.colourFamily P labels y).FlatAlong R ω r := by
  constructor
  · intro p hp
    have he (a : S) : (R.toFun ((T.colourFamily P labels y).colouring a)).val =
        T.map (g * a) y.val := by
      rw [T.colourFamily_colouring]
      exact hR.eval_rightTranslate a y
    simpa only [he] using hflat.tendsto_left_mul hsurj hω g hp
  · intro i p hp
    exact hflat.tendsto_left_mul hsurj hω (labels i) hp

/-- A translated ultrafilter transfers a weak limit from y to x. -/
theorem weakTendsto_left_mul (T : NonexpansiveAction S K) (y x : K)
    (ω₀ η : Ultrafilter S) (s : S) (hη : LeftTranslate s η = ω₀)
    (hweak : WeakTendsto (fun a => T.map a y.val) (ω₀ : Filter S) x.val) :
    WeakTendsto (fun a => T.map (s * a) y.val) (η : Filter S) x.val := by
  unfold WeakTendsto at *
  apply (tendsto_leftTranslate_iff (fun a => toWeakSpace ℝ X (T.map a y.val)) s η
    (𝓝 (toWeakSpace ℝ X x.val))).mp
  rw [hη]
  exact hweak

/-- Simultaneous flat local ultrafilters with coordinate weak limit x. -/
theorem exists_local_family_limits (T : NonexpansiveAction S K) (P : ColourPartition)
    (labels : Fin P.size → S) (y x : K) (R : ColourResponse K) (g : S)
    (hR : OrbitResponse T R (P.index.map labels) (P.step.map labels) g)
    (L : Set (Ultrafilter S)) (hsurj : ∀ s, LeftTranslate s '' L = L)
    {r : ℝ} (hflat : FlatProfiles T L y.val r)
    (ω₀ : Ultrafilter S) (hω₀ : ω₀ ∈ L)
    (hweak : WeakTendsto (fun a => T.map a y.val) (ω₀ : Filter S) x.val) :
    ∃ η : Fin P.size → Ultrafilter S, (∀ i, η i ∈ L) ∧
      (∀ i, (T.colourFamily P labels y).FlatAlong R (η i) r) ∧
      ∀ i, WeakTendsto (fun a => (T.colourFamily P labels y).values a i)
        (η i : Filter S) x.val := by
  have hex (i : Fin P.size) : ∃ η ∈ L, LeftTranslate (labels i) η = ω₀ := by
    have hm : ω₀ ∈ LeftTranslate (labels i) '' L := (hsurj (labels i)).symm ▸ hω₀
    exact hm
  choose η hη hmap using hex
  refine ⟨η, hη, fun i => T.colourFamily_flatAlong P labels y R g hR L hsurj hflat (η i) (hη i), ?_⟩
  intro i
  exact T.weakTendsto_left_mul y x ω₀ (η i) (labels i) (hmap i) hweak

/-- The action satisfies all premises of the generic deformation lemma,
with the starting point y kept separate from the target x. -/
theorem exists_action_curve_deformation (T : NonexpansiveAction S K) (O : OrderedColourPartition)
    (labels : Fin O.partition.size → S) (y x : K) (R : ColourResponse K) (g : S)
    (hR : OrbitResponse T R (O.partition.index.map labels) (O.partition.step.map labels) g)
    (hw : WeaklyCompact K) (hc : Convex ℝ K) (hd : Metric.diam K = 1)
    (L : Set (Ultrafilter S)) (hsurj : ∀ s, LeftTranslate s '' L = L)
    (r : ℝ) (hr : 0 < r) (hflat : FlatProfiles T L y.val r)
    (ω₀ : Ultrafilter S) (hω₀ : ω₀ ∈ L)
    (hweak : WeakTendsto (fun a => T.map a y.val) (ω₀ : Filter S) x.val)
    (ω : Ultrafilter S) (hω : ω ∈ L) {τ : ℝ} (hτ : 0 < τ) (δ : ℝ)
    (hmesh : ∀ i : Fin O.partition.size, O.cut (i.val + 1) - O.cut i.val ≤ δ) :
    ∃ B : FamilyDeformationData (T.colourFamily O.partition labels y) R hc x ω r (τ / 2),
      (∀ t ∈ Icc (0 : ℝ) 1, ‖B.gamma t - B.gammaX t‖ ≤ δ + τ / 2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖B.gamma t - B.gammaX t‖ < τ + δ) ∧
      (3 * r / 4 ≤ ∑ b : B.Label,
        ‖(B.gamma (B.right b) - B.gammaX (B.right b)) -
          (B.gamma (B.left b) - B.gammaX (B.left b))‖) ∧
      ENNReal.ofReal (3 * r / 4) ≤
        eVariationOn (fun t => B.gamma t - B.gammaX t) (Icc (0 : ℝ) 1) := by
  obtain ⟨η, _, hηflat, hηweak⟩ :=
    T.exists_local_family_limits O.partition labels y x R g hR L hsurj hflat ω₀ hω₀ hweak
  exact (T.colourFamily O.partition labels y).exists_curve_deformation R hw hc hd x ω η r hr
    (T.colourFamily_flatAlong O.partition labels y R g hR L hsurj hflat ω hω)
    hηflat hηweak hτ δ hmesh

end NonexpansiveAction
end Publication9
