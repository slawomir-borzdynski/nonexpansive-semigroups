module

public import Publication9.OrbitResponseUpdate

/-! Finite common right multiples and lifting the response ultrafilter.
The curve reparametrisation and geometric deformation are separate steps. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory

namespace Publication9
variable {S : Type} [Semigroup S]

/-- Finite intersections of principal right ideals are nonempty, without an identity. -/
theorem LeftReversible.exists_common_right_multiple_finset [Nonempty S]
    (hLR : LeftReversible S) {ι : Type} (s : Finset ι) (r : ι → S) :
    ∃ v : S, ∀ b ∈ s, ∃ ℓ : S, r b * ℓ = v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.choice inferInstance, by simp⟩
  | @insert b s hbs ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨p, q, hpq⟩ := hLR v (r b)
    refine ⟨v * p, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact ⟨q, hpq.symm⟩
    · obtain ⟨ℓ, hℓ⟩ := hv i his
      exact ⟨ℓ * p, by rw [← mul_assoc, hℓ]⟩

/-- A finite family admits factors r_bℓ_b=v, including the empty-family case. -/
theorem LeftReversible.exists_common_right_multiple [Nonempty S]
    (hLR : LeftReversible S) {ι : Type} [Fintype ι] (r : ι → S) :
    ∃ v : S, ∃ ℓ : ι → S, ∀ b, r b * ℓ b = v := by
  obtain ⟨v, hv⟩ := hLR.exists_common_right_multiple_finset Finset.univ r
  choose ℓ hℓ using fun b => hv b (Finset.mem_univ b)
  exact ⟨v, ℓ, hℓ⟩

/-- vL=L supplies a preimage ultrafilter in L; no continuity is required. -/
theorem exists_left_ultrafilter_preimage (L : Set (Ultrafilter S)) (v : S)
    (hL : Ultrafilter.map (fun ξ => v * ξ) '' L = L)
    (ω : Ultrafilter S) (hω : ω ∈ L) :
    ∃ ω' ∈ L, Ultrafilter.map (fun ξ => v * ξ) ω' = ω := by
  have hmem : ω ∈ Ultrafilter.map (fun ξ => v * ξ) '' L := hL.symm ▸ hω
  exact hmem

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {K : Set X}

/-- Package the new response, labels, element and ultrafilter from supplied factors. -/
def ActionResponseData.updated {T : NonexpansiveAction S K} {L : Set (Ultrafilter S)}
    (A : ColourResponse K) (hc : Convex ℝ K) (P Q : ColourPartition)
    (R : ColourPartition.Refinement Q P) (a : Fin P.size → S)
    (r ℓ : Fin Q.size → S) (g v : S) (hfactor : ∀ b, r b * ℓ b = v)
    (hA : OrbitResponse T A (P.index.map a) (P.step.map a) g)
    (ω' : Ultrafilter S) (hω' : ω' ∈ L) : ActionResponseData T L where
  response := A.update P Q hc (fun b => T.map (a (R.parent b) * r b))
    (fun b => T.mapsTo (a (R.parent b) * r b))
    (fun b => T.nonexpansive (a (R.parent b) * r b))
  labels := Q.index.map ℓ
  labels_step := Q.step.map ℓ
  element := g * v
  orbit := hA.update_refinement hc P Q R a r ℓ g v hfactor
  ultrafilter := ω'
  ultrafilter_mem := hω'

/-- LR and translation-surjectivity fill all algebraic and ultrafilter data
needed by the conditional orbit-update lemma. -/
theorem exists_updated_actionResponseData [Nonempty S]
    {T : NonexpansiveAction S K} (L : Set (Ultrafilter S)) (hLR : LeftReversible S)
    (hL : ∀ v, Ultrafilter.map (fun ξ => v * ξ) '' L = L)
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
  obtain ⟨v, ℓ, hfactor⟩ := hLR.exists_common_right_multiple r
  obtain ⟨ω', hω', hmap⟩ := exists_left_ultrafilter_preimage L v (hL v) ω hω
  let D := ActionResponseData.updated A hc P Q R a r ℓ g v hfactor hA ω' hω'
  exact ⟨v, ℓ, D, hfactor, hmap, rfl, rfl, rfl⟩

end Publication9
