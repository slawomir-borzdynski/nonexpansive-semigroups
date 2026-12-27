module

public import Publication9.AveragingResponse

/-! Main.tex eq:orbit-response and its initial averaging witness.
The labels are interval step functions; actions need not be unital. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
local infixr:25 " →ₛ " => MeasureTheory.SimpleFunc

namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [Semigroup S] {K : Set X}

/-- The colouring s ↦ U_{h(s)} y occurring in the orbit-response equation. -/
def orbitColouring (T : NonexpansiveAction S K) (h : ℝ →ₛ S)
    (hh : IntervalStep h) (y : K) : Colouring K :=
  Colouring.ofSimple (h.map (fun s => T.map s y.val)) (hh.map _)
    (fun t => T.mapsTo (h t) y.property)

/-- The colouring depends only on the almost-everywhere label class. -/
theorem orbitColouring_congr (T : NonexpansiveAction S K) (h k : ℝ →ₛ S)
    (hh : IntervalStep h) (hk : IntervalStep k) (heq : h =ᵐ[colouringMeasure] k) (y : K) :
    orbitColouring T h hh y = orbitColouring T k hk y := by
  apply Subtype.ext
  apply (Integrable.toL1_eq_toL1_iff _ _
    (h.map (fun s => T.map s y.val)).integrable_of_isFiniteMeasure
    (k.map (fun s => T.map s y.val)).integrable_of_isFiniteMeasure).mpr
  exact heq.mono (fun t ht => congrArg (fun s => T.map s y.val) ht)

@[simp] theorem orbitColouring_const (T : NonexpansiveAction S K) (g : S) (y : K) :
    orbitColouring T (SimpleFunc.const ℝ g) (.const g) y =
      Colouring.const ⟨T.map g y.val, T.mapsTo g y.property⟩ := by
  apply Subtype.ext
  change simpleColourL1 ((SimpleFunc.const ℝ g).map (fun s => T.map s y.val)) =
    simpleColourL1 (SimpleFunc.const ℝ (T.map g y.val))
  rw [SimpleFunc.map_const]

/-- Right translation of the labels equals applying the translated orbit point. -/
theorem orbitColouring_mul (T : NonexpansiveAction S K) (h : ℝ →ₛ S)
    (hh : IntervalStep h) (ξ : S) (y : K) :
    orbitColouring T (h.map (fun s => s * ξ)) (hh.map _) y =
      orbitColouring T h hh ⟨T.map ξ y.val, T.mapsTo ξ y.property⟩ := by
  apply Subtype.ext
  change simpleColourL1 _ = simpleColourL1 _
  congr 1
  ext t
  exact T.mul_apply (h t) ξ y.val y.property

/-- Exactly Main.tex eq:orbit-response, before choosing an ultrafilter. -/
def OrbitResponse (T : NonexpansiveAction S K) (P : ColourResponse K)
    (h : ℝ →ₛ S) (hh : IntervalStep h) (g : S) : Prop :=
  ∀ y : K, (P.toFun (orbitColouring T h hh y)).val = T.map g y.val

/-- On c^ξ the orbit equation gives U_{gξ}x, without commuting the action maps. -/
theorem OrbitResponse.eval_rightTranslate {T : NonexpansiveAction S K}
    {P : ColourResponse K} {h : ℝ →ₛ S} {hh : IntervalStep h} {g : S}
    (hP : OrbitResponse T P h hh g) (ξ : S) (y : K) :
    (P.toFun (orbitColouring T (h.map (fun s => s * ξ)) (hh.map _) y)).val =
      T.map (g * ξ) y.val := by
  rw [orbitColouring_mul]
  exact (hP ⟨T.map ξ y.val, T.mapsTo ξ y.property⟩).trans
    (T.mul_apply g ξ y.val y.property).symm

variable [NormedSpace ℝ X] [CompleteSpace X]

/-- The initial averaging response satisfies the orbit equation for h≡g. -/
theorem averaging_orbitResponse (hK : Convex ℝ K) (T : NonexpansiveAction S K) (g : S) :
    OrbitResponse T (ColourResponse.averaging hK) (SimpleFunc.const ℝ g) (.const g) g := by
  intro y
  rw [orbitColouring_const, ColourResponse.averaging_const]

/-- Initial witnesses exist for each semigroup element, without an identity element. -/
theorem exists_initial_orbitResponse (hK : Convex ℝ K) (T : NonexpansiveAction S K) (g : S) :
    ∃ P : ColourResponse K, ∃ h : ℝ →ₛ S, ∃ hh : IntervalStep h, OrbitResponse T P h hh g := by
  exact ⟨ColourResponse.averaging hK, SimpleFunc.const ℝ g, .const g, averaging_orbitResponse hK T g⟩

end Publication9
