module

public import Publication9.ActionResponseLift

/-! Main.tex eq:deformed-response in the action branch.
The change of parameter occurs after evaluation of the nonlinear response. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
local infixr:25 " →ₛ " => MeasureTheory.SimpleFunc

namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] {K : Set X}

namespace Colouring

/-- The selected representative agrees with any simple representative of its L¹ class. -/
theorem rep_ae_of_eq (F : Colouring K) (f : ℝ →ₛ X) (hf : simpleColourL1 f = F.val) :
    rep F =ᵐ[colouringMeasure] f :=
  (Integrable.toL1_eq_toL1_iff _ _ (rep F).integrable_of_isFiniteMeasure
    f.integrable_of_isFiniteMeasure).mp ((rep_L1 F).trans hf.symm)

/-- Pointwise local maps commute with switching in the L¹ quotient. -/
theorem localMap_switch (Q : ColourPartition) (U : Fin Q.size → X → X)
    (hm : ∀ b, MapsTo (U b) K K) (t : ℝ) (F G : Colouring K) :
    localMap Q U hm (switch t F G) = switch t (localMap Q U hm F) (localMap Q U hm G) := by
  have hFG := rep_ae_of_eq (switch t F G) (switchSimple t (rep F) (rep G)) rfl
  have hF := rep_ae_of_eq (localMap Q U hm F) (combineSimple U Q.index (rep F)) rfl
  have hG := rep_ae_of_eq (localMap Q U hm G) (combineSimple U Q.index (rep G)) rfl
  apply Subtype.ext
  apply simpleColourL1_congr
  filter_upwards [hFG, hF, hG] with s hFGs hFs hGs
  change U (Q.index s) (rep (switch t F G) s) =
    switchSimple t (rep (localMap Q U hm F)) (rep (localMap Q U hm G)) s
  rw [hFGs]
  by_cases hs : s ∈ Ioc 0 t
  · simp [switchSimple, SimpleFunc.piecewise_apply, hs, hFs]
  · simp [switchSimple, SimpleFunc.piecewise_apply, hs, hGs]

end Colouring

variable [Semigroup S]

/-- The updated references satisfy Mc⁺ξ=c^{vξ}. -/
theorem localMap_updated_reference (T : NonexpansiveAction S K) (P Q : ColourPartition)
    (R : ColourPartition.Refinement Q P) (a : Fin P.size → S)
    (r ℓ : Fin Q.size → S) (v : S) (hfactor : ∀ b, r b * ℓ b = v) (x : K) (ξ : S) :
    Colouring.localMap Q (fun b => T.map (a (R.parent b) * r b))
      (fun b => T.mapsTo (a (R.parent b) * r b))
      (orbitColouring T ((Q.index.map ℓ).map (fun s => s * ξ)) ((Q.step.map ℓ).map _) x) =
      orbitColouring T ((P.index.map a).map (fun s => s * (v * ξ))) ((P.step.map a).map _) x := by
  rw [orbitColouring_mul T (Q.index.map ℓ) (Q.step.map ℓ) ξ x,
    localMap_orbit_refinement T P Q R a r ℓ v hfactor
      ⟨T.map ξ x.val, T.mapsTo ξ x.property⟩,
    orbitColouring_mul T (P.index.map a) (P.step.map a) v
      ⟨T.map ξ x.val, T.mapsTo ξ x.property⟩,
    orbitColouring_mul T (P.index.map a) (P.step.map a) (v * ξ) x]
  apply congrArg (fun y : K => orbitColouring T (P.index.map a) (P.step.map a) y)
  apply Subtype.ext
  exact (T.mul_apply v ξ x.val x.property).symm

variable [NormedSpace ℝ X]

/-- Ultrafilter reparametrisation needs no continuity of f. -/
theorem weakTendsto_ultrafilter_map_iff {ι κ : Type} (f : κ → X) (k : ι → κ)
    (ω : Ultrafilter ι) (x : X) :
    WeakTendsto f (Ultrafilter.map k ω : Filter κ) x ↔
      WeakTendsto (fun i => f (k i)) (ω : Filter ι) x := by
  unfold WeakTendsto Filter.Tendsto
  rw [Ultrafilter.coe_map, Filter.map_map]
  rfl

variable [CompleteSpace X]

/-- Approximation in the old parameter after applying P EΠ. -/
def deformedApproximation (A : ColourResponse K) (P : ColourPartition) (hc : Convex ℝ K)
    (w : Colouring K) (c : S → Colouring K) (ξ : S) (t : ℝ) : X :=
  (A.toFun (Colouring.average P hc (Colouring.switch t w (c ξ)))).val

theorem ColourResponse.update_curve (A : ColourResponse K) (P Q : ColourPartition)
    (hc : Convex ℝ K) (U : Fin Q.size → X → X)
    (hm : ∀ b, MapsTo (U b) K K) (hn : ∀ b, IsNonexpansiveOn K (U b))
    (F G : Colouring K) (t : ℝ) :
    (A.update P Q hc U hm hn).curve F G t =
      (A.toFun (Colouring.average P hc
        (Colouring.switch t (Colouring.localMap Q U hm F) (Colouring.localMap Q U hm G)))).val := by
  change (A.toFun (Colouring.average P hc (Colouring.localMap Q U hm (Colouring.switch t F G)))).val = _
  rw [Colouring.localMap_switch]

/-- The weak response curve of the updated data is exactly the deformed-response
formula in the old ultrafilter. No weak continuity of P or EΠ is used. -/
theorem updated_isCurve_iff {T : NonexpansiveAction S K} {L : Set (Ultrafilter S)}
    (A : ColourResponse K) (hc : Convex ℝ K) (P Q : ColourPartition)
    (R : ColourPartition.Refinement Q P) (a : Fin P.size → S)
    (r ℓ : Fin Q.size → S) (g v : S) (hfactor : ∀ b, r b * ℓ b = v)
    (hA : OrbitResponse T A (P.index.map a) (P.step.map a) g)
    (ω' : Ultrafilter S) (hω' : ω' ∈ L) (ω : Ultrafilter S)
    (hmap : Ultrafilter.map (fun ξ => v * ξ) ω' = ω) (x : K) (Γ : ℝ → X) :
    (ActionResponseData.updated A hc P Q R a r ℓ g v hfactor hA ω' hω').IsCurve x Γ ↔
      ∀ t ∈ Icc (0 : ℝ) 1, WeakTendsto
        (fun ξ => deformedApproximation A P hc
          (Colouring.localMap Q (fun b => T.map (a (R.parent b) * r b))
            (fun b => T.mapsTo (a (R.parent b) * r b)) (Colouring.const x))
          (fun ξ => orbitColouring T ((P.index.map a).map (fun s => s * ξ))
            ((P.step.map a).map _) x) ξ t)
        (ω : Filter S) (Γ t) := by
  let D := ActionResponseData.updated A hc P Q R a r ℓ g v hfactor hA ω' hω'
  let U := fun b => T.map (a (R.parent b) * r b)
  let hm := fun b => T.mapsTo (a (R.parent b) * r b)
  let c := fun ξ => orbitColouring T ((P.index.map a).map (fun s => s * ξ))
    ((P.step.map a).map _) x
  let F := fun t ξ => deformedApproximation A P hc (Colouring.localMap Q U hm (Colouring.const x)) c ξ t
  have hpoint (t : ℝ) : (fun ξ => D.approximation x ξ t) = (fun ξ => F t (v * ξ)) := by
    funext ξ
    change (A.update P Q hc U hm (fun b => T.nonexpansive (a (R.parent b) * r b))).curve (Colouring.const x)
      (orbitColouring T ((Q.index.map ℓ).map (fun s => s * ξ)) ((Q.step.map ℓ).map _) x) t = _
    rw [ColourResponse.update_curve]
    change (A.toFun (Colouring.average P hc (Colouring.switch t _ _))).val =
      (A.toFun (Colouring.average P hc (Colouring.switch t _ _))).val
    rw [localMap_updated_reference T P Q R a r ℓ v hfactor x ξ]
  have hfilter (t : ℝ) : WeakTendsto (F t) (ω : Filter S) (Γ t) ↔
      WeakTendsto (fun ξ => F t (v * ξ)) (ω' : Filter S) (Γ t) := by
    rw [← hmap]
    exact weakTendsto_ultrafilter_map_iff (F t) (fun ξ => v * ξ) ω' (Γ t)
  constructor
  · intro hΓ t ht
    apply (hfilter t).mpr
    have h := hΓ t ht
    change WeakTendsto (fun ξ => D.approximation x ξ t) (ω' : Filter S) (Γ t) at h
    rw [hpoint t] at h
    exact h
  · intro hΓ t ht
    change WeakTendsto (fun ξ => D.approximation x ξ t) (ω' : Filter S) (Γ t)
    rw [hpoint t]
    exact (hfilter t).mp (hΓ t ht)

/-- The updated member of the response family has the deformed weak-limit formula. -/
theorem exists_deformed_response_curve {T : NonexpansiveAction S K} {L : Set (Ultrafilter S)}
    (hw : WeaklyCompact K) (hd : Metric.diam K = 1)
    (A : ColourResponse K) (hc : Convex ℝ K) (P Q : ColourPartition)
    (R : ColourPartition.Refinement Q P) (a : Fin P.size → S)
    (r ℓ : Fin Q.size → S) (g v : S) (hfactor : ∀ b, r b * ℓ b = v)
    (hA : OrbitResponse T A (P.index.map a) (P.step.map a) g)
    (ω' : Ultrafilter S) (hω' : ω' ∈ L) (ω : Ultrafilter S)
    (hmap : Ultrafilter.map (fun ξ => v * ξ) ω' = ω) (x : K) :
    ∃ Γ ∈ ActionResponseCurves T L x,
      MapsTo Γ (Icc (0 : ℝ) 1) K ∧ LipschitzOnWith 1 Γ (Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, WeakTendsto
        (fun ξ => deformedApproximation A P hc
          (Colouring.localMap Q (fun b => T.map (a (R.parent b) * r b))
            (fun b => T.mapsTo (a (R.parent b) * r b)) (Colouring.const x))
          (fun ξ => orbitColouring T ((P.index.map a).map (fun s => s * ξ))
            ((P.step.map a).map _) x) ξ t)
        (ω : Filter S) (Γ t) := by
  let D := ActionResponseData.updated A hc P Q R a r ℓ g v hfactor hA ω' hω'
  obtain ⟨Γ, hK, hΓ, hlip⟩ := D.exists_curve hw hd x
  refine ⟨Γ, ⟨D, hΓ⟩, hK, hlip, ?_⟩
  exact (updated_isCurve_iff A hc P Q R a r ℓ g v hfactor hA ω' hω' ω hmap x Γ).mp hΓ

end Publication9
