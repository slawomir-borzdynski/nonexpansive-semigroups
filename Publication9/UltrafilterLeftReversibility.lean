module

public import Publication9.ActionResponseLift

/-! Translation-surjectivity on a nonempty family of ultrafilters forces
left reversibility; no identity or cancellation is needed. -/

@[expose] public section
noncomputable section
open Set Filter

namespace Publication9
variable {S : Type} [Semigroup S]

/-- The principal right ideal aS belongs to every ultrafilter in aL. -/
theorem principal_right_ideal_mem_of_preimage (a : S) (η ω : Ultrafilter S)
    (hmap : Ultrafilter.map (fun s => a * s) η = ω) :
    Set.range (fun s => a * s) ∈ (ω : Filter S) := by
  rw [← hmap, Ultrafilter.coe_map]
  exact Filter.range_mem_map

/-- A nonempty family with sL=L forces the right ideals aS and bS to intersect. -/
theorem leftReversible_of_ultrafilter_surjective (L : Set (Ultrafilter S))
    (hne : L.Nonempty) (hsurj : ∀ s, Ultrafilter.map (fun ξ => s * ξ) '' L = L) :
    LeftReversible S := by
  obtain ⟨ω, hω⟩ := hne
  intro a b
  obtain ⟨ηa, _, ha⟩ := exists_left_ultrafilter_preimage L a (hsurj a) ω hω
  obtain ⟨ηb, _, hb⟩ := exists_left_ultrafilter_preimage L b (hsurj b) ω hω
  have haS := principal_right_ideal_mem_of_preimage a ηa ω ha
  have hbS := principal_right_ideal_mem_of_preimage b ηb ω hb
  obtain ⟨z, ⟨p, hp⟩, ⟨q, hq⟩⟩ := Filter.nonempty_of_mem (inter_mem haS hbS)
  exact ⟨p, q, hp.trans hq.symm⟩

/-- The common-multiple construction under the original assumptions on L. -/
theorem exists_common_right_multiple_of_ultrafilter_surjective [Nonempty S]
    (L : Set (Ultrafilter S)) (hne : L.Nonempty)
    (hsurj : ∀ s, Ultrafilter.map (fun ξ => s * ξ) '' L = L)
    {ι : Type} [Fintype ι] (r : ι → S) :
    ∃ v : S, ∃ ℓ : ι → S, ∀ b, r b * ℓ b = v :=
  (leftReversible_of_ultrafilter_surjective L hne hsurj).exists_common_right_multiple r

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {K : Set X}

/-- No additional LR hypothesis is needed to update the action-response data. -/
theorem exists_updated_actionResponseData_of_ultrafilter_surjective [Nonempty S]
    {T : NonexpansiveAction S K} (L : Set (Ultrafilter S))
    (hsurj : ∀ s, Ultrafilter.map (fun ξ => s * ξ) '' L = L)
    (A : ColourResponse K) (hc : Convex ℝ K) (P Q : ColourPartition)
    (R : ColourPartition.Refinement Q P) (a : Fin P.size → S) (r : Fin Q.size → S)
    (g : S) (hA : OrbitResponse T A (P.index.map a) (P.step.map a) g)
    (ω : Ultrafilter S) (hω : ω ∈ L) :
    ∃ (v : S) (ℓ : Fin Q.size → S) (D : ActionResponseData T L),
      (∀ b, r b * ℓ b = v) ∧
      Ultrafilter.map (fun ξ => v * ξ) D.ultrafilter = ω ∧
      D.response = A.update P Q hc (fun b => T.map (a (R.parent b) * r b))
        (fun b => T.mapsTo (a (R.parent b) * r b))
        (fun b => T.nonexpansive (a (R.parent b) * r b)) ∧
      D.labels = Q.index.map ℓ ∧ D.element = g * v := by
  exact exists_updated_actionResponseData L
    (leftReversible_of_ultrafilter_surjective L ⟨ω, hω⟩ hsurj)
    hsurj A hc P Q R a r g hA ω hω

end Publication9
