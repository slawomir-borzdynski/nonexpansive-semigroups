module

public import Publication9.Switching
public import Publication9.FlatProfiles
public import Publication9.FiniteSwitchingComplete

/-! Switching targets for Main-2026-12-11.tex.
R28.1 checks their interfaces; R28.2 and R28.4 supply their proofs.
The compatible-diagonal lemma includes the closedness of the ambient set
used when applying minimality to the norm closure of an orbit. -/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Main-2026-12-11.tex, proof of `lem:switching-obstruction`, first paragraph:
diagonals of compatible response operators form a convex family whose orbits
are norm-dense in a minimal invariant set. A compatible response operator is
`P` together with labels `h`, `g` satisfying `OrbitResponse` (eq:orbit-response).
Convexity: concatenate partitions with weights λ_i and replace the output
labels by a common right multiple (left reversibility). -/
theorem compatible_diagonal_dense [Semigroup S] [Nonempty S]
    (hLR : LeftReversible S) (K : Set X) (hclosed : IsClosed K) (hc : Convex ℝ K)
    (T : NonexpansiveAction S K) (hmin : MinimalInvariant T)
    (x y : K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (P : ColourResponse K) (h : MeasureTheory.SimpleFunc ℝ S)
      (hh : IntervalStep h) (g : S),
      OrbitResponse T P h hh g ∧
        ‖(P.toFun (Colouring.const x)).val - y.val‖ < δ := by
  let ω : Ultrafilter S := pure (Classical.choice inferInstance)
  obtain ⟨D, hD⟩ := finite_diagonal_dense T Set.univ hclosed hc hmin hLR ω (Set.mem_univ _) x y δ hδ
  refine ⟨D.response.toColourResponse hc, D.partition.index.map D.labels,
    D.partition.step.map D.labels, D.element, D.orbit.toColourResponse hc, ?_⟩
  have he : (D.response.toColourResponse hc).toFun (Colouring.const x) =
      D.response.toFun (fun _ => x) := by
    rw [← Colouring.ofIndex_const D.partition x]
    exact D.response.toColourResponse_ofIndex hc (fun _ => x)
  simpa only [he] using hD

/-- Main-2026-12-11.tex `lem:switching-obstruction`. Left reversibility of S
follows from `hsurj` and `hL` (UltrafilterLeftReversibility.lean). -/
theorem switching_obstruction [Semigroup S] [Nonempty S] (hRNP : HasRNP X)
    (K : Set X) (hne : K.Nonempty) (hw : WeaklyCompact K)
    (hc : Convex ℝ K) (hd : Metric.diam K = 1)
    (T : NonexpansiveAction S K) (hmin : MinimalInvariant T)
    (L : Set (Ultrafilter S)) (hL : L.Nonempty)
    (hsurj : ∀ s, LeftTranslate s '' L = L)
    (y : X) (hy : y ∈ K) (ρ : ℝ) (hρ : 0 < ρ)
    (hflat : FlatProfiles T L y ρ) : False := by
  exact switching_obstruction_finite hRNP K hw hc hd T hmin L hL hsurj ⟨y, hy⟩ ρ hρ hflat

end Publication9
