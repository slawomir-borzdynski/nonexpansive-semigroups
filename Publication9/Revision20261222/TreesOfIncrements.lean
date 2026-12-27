module

public import Publication9.Revision20261222.IncrementSelection

/-! Lemat 3.5 z Main-2026-12-22.tex, wiersze 285–343. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {S X Y : Type} [Monoid S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {C : Set X}
    {T : NonexpansiveAction S C} {A : S → Set X} {L : S → Set (Ultrafilter C)}

/-- Granica ν z wiersza 333 należy do tej samej składowej co punkty nośnika. -/
theorem ClosedConvexFamily.exists_limit (hA : ClosedConvexFamily T A) (hw : WeaklyCompact C)
    {s : S} {ν : Ultrafilter C} (ha : (Subtype.val ⁻¹' A s : Set C) ∈ ν) :
    ∃ x : C, (x : X) ∈ A s ∧ WeakTendsto (fun y : C => (y : X)) (ν : Filter C) (x : X) := by
  obtain ⟨x, hx, ht⟩ := hw.exists_weak_ultrafilter_limit
    (fun y : C => (y : X)) (fun y => y.property) ν
  refine ⟨⟨x, hx⟩, ?_, ht⟩
  have hclosed := OAI.ReflexiveFixedPoints.isClosed_toWeakSpace_image_of_closed_convex
    (hA.closed s) (hA.convex s)
  have he : Filter.Eventually (fun y : C => (y : X) ∈ A s) (ν : Filter C) := ha
  obtain ⟨z, hz, heq⟩ := hclosed.mem_of_tendsto ht
    (he.mono fun y hy => mem_image_of_mem (toWeakSpace ℝ X) hy)
  exact (toWeakSpace ℝ X).injective heq ▸ hz

omit [NormedSpace ℝ X] in
theorem ProfileFamily.radius_le_diam (hL : ProfileFamily T A L)
    (hne : C.Nonempty) (hb : Bornology.IsBounded C) :
    relativeChebyshevRadius C ≤ Metric.diam C := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ν, hν⟩ := hL.nonempty 1
  apply le_of_tendsto (hL.profile 1 ν hν x hx)
  exact Eventually.of_forall fun y => by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hb y.property hx

/-- Sprzeczność z (*) w dowolnej przestrzeni, w której istnieje przyrost.
Rodzina profili ma zawierać wszystkie rodziny minimalne z nośnikiem w βA. -/
theorem not_hasStar_of_increment {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hA : Minimal (ClosedConvexFamily T) A) (hL : ProfileFamily T A L)
    (hs : minimalProfileUnion T A ≤ L) {d : S} (hi : (increments E L d).Nonempty)
    (hr : 0 < relativeChebyshevRadius C) : ¬ HasStar E := by
  intro h
  have hn := (hA.1.nonempty d).mono (hA.1.inside d)
  have hd := hr.trans_le (hL.radius_le_diam hn hw.isBounded)
  obtain ⟨g, n, s, ht, hhigh⟩ :=
    h.exists_high_increment hw.isClosed hc hA hL hi hd hr
  obtain ⟨ν, _, ha, hall⟩ := ht.exists_common_ultrafilter hc hw.isBounded hd hr hA.1 hs s
  obtain ⟨x, hx, hwx⟩ := hA.1.exists_limit hw ha
  obtain ⟨Q, ⟨⟨D⟩, he⟩, hgt⟩ := hhigh x hx
  exact hgt.not_ge (D.score_le_at_limit hc hw hL he hall hwx)

/-- Lemat 3.5. Dla B będącego domkniętą otoczką wypukłą obrazu U
dodatni promień minimalnego C wyklucza (*) w V(B). -/
theorem trees_of_increments (hLR : LeftReversible S)
    (hne : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hmin : MinimalInvariant T) (h1 : ∀ x ∈ C, T.map 1 x = x)
    (hA : Minimal (ClosedConvexFamily T) A)
    {U : C → Y} {k : ℝ} {d : S} (hU : HasImageProfile (minimalProfileUnion T A) d k U)
    (hr : 0 < relativeChebyshevRadius C) :
    ¬ HasStar (differenceSpan (imageHull U)) := by
  have hL := minimalProfileUnion_profiles hLR hne hw hc hmin h1 hA.1
  exact not_hasStar_of_increment hw hc hA hL le_rfl (increments_nonempty hL hU) hr

end Publication9.Revision20261222
