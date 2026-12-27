module

public import Publication9.Basic
public import Publication9.Vendor.OpenAI.WeakCompactness

/-! Adapters between the vocabulary of Publication 9 and the imported lemmas.
Theorems here must not use `sorry` or introduce new axioms.
-/

@[expose] public section

namespace Publication9

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem openAI_reflexive_of_banachReflexive (h : BanachReflexive X) :
    OAI.ReflexiveFixedPoints.CanonicallyReflexive X := by
  intro F
  obtain ⟨x, hx⟩ := h F
  refine ⟨x, ?_⟩
  ext f
  exact (hx f).symm

end Publication9
