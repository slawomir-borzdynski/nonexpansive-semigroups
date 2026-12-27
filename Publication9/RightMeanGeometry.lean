module

public import Publication9.MeanBarycenterExistence
public import Publication9.RightMeanIdentities
public import Publication9.RightMeanOrbitBounds
public import Publication9.Vendor.OpenAI.WeakCompactness

/-! Geometric properties of weak orbit barycenters. -/
@[expose] public section
noncomputable section
open Set
namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Semigroup S]

theorem exists_rightMean_map (m : LeftInvariantMean (MulOpposite S))
    {C : Set X} (hne : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (T : NonexpansiveAction S C) :
    ∃ U : X → X, MapsTo U C C ∧ RightMeanRepresents m T U := by
  classical
  have hex (x : C) : ∃ z ∈ C, ∀ φ : StrongDual ℝ X,
      φ z = m.eval (fun t => φ (T.map t.unop x)) :=
    exists_mean_barycenter m hw hc (fun t => T.map t.unop x)
      (fun t => T.mapsTo t.unop x.property)
      (fun φ => weaklyCompact_scalar_orbit_bounded hw T x.property φ)
  choose z hz hrep using hex
  let U (x : X) := if hx : x ∈ C then z ⟨x, hx⟩ else hne.choose
  refine ⟨U, ?_, ?_⟩
  · intro x hx
    simpa only [U, dite_eq_left hx] using hz ⟨x, hx⟩
  · intro x hx φ
    simpa only [U, dite_eq_left hx] using hrep ⟨x, hx⟩ φ

theorem RightMeanRepresents.nonexpansive {C : Set X}
    {m : LeftInvariantMean (MulOpposite S)} {T : NonexpansiveAction S C} {U : X → X}
    (hrep : RightMeanRepresents m T U) (hw : WeaklyCompact C) :
    IsNonexpansiveOn C U := by
  intro x hx y hy
  obtain ⟨φ, hφ, hval⟩ := exists_dual_vector'' ℝ (U x - U y)
  have hb₁ := weaklyCompact_scalar_orbit_bounded hw T hx φ
  have hb₂ := weaklyCompact_scalar_orbit_bounded hw T hy φ
  have hle (t : MulOpposite S) :
      φ (T.map t.unop x) - φ (T.map t.unop y) ≤ ‖x - y‖ := by
    rw [← map_sub]
    calc
      φ (T.map t.unop x - T.map t.unop y)
          ≤ ‖φ (T.map t.unop x - T.map t.unop y)‖ := le_abs_self _
      _ ≤ ‖φ‖ * ‖T.map t.unop x - T.map t.unop y‖ := φ.le_opNorm _
      _ ≤ ‖T.map t.unop x - T.map t.unop y‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hφ
      _ ≤ ‖x - y‖ := T.nonexpansive t.unop x hx y hy
  have hm := m.eval_mono (hb₁.sub hb₂) (BoundedFunction.const ‖x - y‖) hle
  rw [m.eval_sub hb₁ hb₂, m.eval_const, ← hrep x hx φ, ← hrep y hy φ,
    ← map_sub, hval] at hm
  exact hm

theorem RightMeanRepresents.preserves {C : Set X}
    {m : LeftInvariantMean (MulOpposite S)} {T : NonexpansiveAction S C} {U : X → X}
    (hrep : RightMeanRepresents m T U) (hw : WeaklyCompact C) :
    ∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant T V → MapsTo U V V := by
  intro V hVC hv hc hTV x hx
  have hvweak := OAI.ReflexiveFixedPoints.isClosed_toWeakSpace_image_of_closed_convex hv hc
  have hcompact : WeaklyCompact V :=
    hw.of_isClosed_subset hvweak (Set.image_mono hVC)
  obtain ⟨z, hz, heq⟩ := exists_mean_barycenter m hcompact hc
    (fun t => T.map t.unop x) (fun t => hTV t.unop hx)
    (fun φ => weaklyCompact_scalar_orbit_bounded hw T (hVC hx) φ)
  have hUz : U x = z := (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    (fun φ => (hrep x (hVC hx) φ).trans (heq φ).symm)
  exact hUz.symm ▸ hz

end Publication9
