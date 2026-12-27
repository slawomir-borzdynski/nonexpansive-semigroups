module

public import Publication9.Basic

/-! The canonical right-cancellative congruence of a left reversible semigroup.
This leaf is independent of Algebra, so the existing wrappers can be connected last. -/
@[expose] public section
noncomputable section
namespace Publication9
variable {S : Type} [Semigroup S] [Nonempty S]
namespace RcTools

def Collapse (a b : S) : Prop := ∃ u : S, a * u = b * u

theorem collapse_refl (a : S) : Collapse a a := by
  exact ⟨Classical.choice inferInstance, rfl⟩

theorem collapse_symm {a b : S} (h : Collapse a b) : Collapse b a := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u, hu.symm⟩

theorem collapse_trans (hLR : LeftReversible S) {a b c : S}
    (hab : Collapse a b) (hbc : Collapse b c) : Collapse a c := by
  obtain ⟨u, hu⟩ := hab
  obtain ⟨v, hv⟩ := hbc
  obtain ⟨p, q, hpq⟩ := hLR u v
  refine ⟨u * p, ?_⟩
  calc
    a * (u * p) = (a * u) * p := (mul_assoc _ _ _).symm
    _ = (b * u) * p := congrArg (fun z => z * p) hu
    _ = b * (v * q) := by rw [mul_assoc, hpq]
    _ = (c * v) * q := by rw [← mul_assoc, hv]
    _ = c * (u * p) := by rw [mul_assoc, ← hpq]

theorem collapse_mul (hLR : LeftReversible S) {a b c d : S}
    (hab : Collapse a b) (hcd : Collapse c d) : Collapse (a * c) (b * d) := by
  obtain ⟨u, hu⟩ := hab
  obtain ⟨v, hv⟩ := hcd
  obtain ⟨p, q, hpq⟩ := hLR c u
  have hright : Collapse (a * c) (b * c) := by
    refine ⟨p, ?_⟩
    calc
      (a * c) * p = a * (u * q) := by rw [mul_assoc, hpq]
      _ = (a * u) * q := (mul_assoc _ _ _).symm
      _ = (b * u) * q := congrArg (fun z => z * q) hu
      _ = (b * c) * p := by rw [mul_assoc, mul_assoc, hpq]
  have hleft : Collapse (b * c) (b * d) :=
    ⟨v, by simpa only [mul_assoc] using congrArg (fun z => b * z) hv⟩
  exact collapse_trans hLR hright hleft

def collapseCon (hLR : LeftReversible S) : Con S where
  r := Collapse
  iseqv := ⟨collapse_refl, collapse_symm, collapse_trans hLR⟩
  mul' := collapse_mul hLR

theorem conGen_iff (hLR : LeftReversible S) (a b : S) :
    conGen (Collapse (S := S)) a b ↔ Collapse a b := by
  constructor
  · intro hab
    exact (Con.conGen_le.mpr (show Collapse ≤ (collapseCon hLR : S → S → Prop) from
      fun _ _ h => h)) hab
  · exact Con.le_conGen a b

theorem quotient_right_cancel (c : Con S)
    (hc : ∀ a b, c a b ↔ Collapse a b) :
    ∀ a b u : c.Quotient, a * u = b * u → a = b := by
  intro a
  refine c.induction_on a fun a => ?_
  intro b
  refine c.induction_on b fun b => ?_
  intro u
  refine c.induction_on u fun u => ?_
  intro h
  change (↑(a * u) : c.Quotient) = ↑(b * u) at h
  obtain ⟨v, hv⟩ := (hc (a * u) (b * u)).mp (c.eq.mp h)
  exact c.eq.mpr ((hc a b).mpr ⟨u * v, by simpa only [mul_assoc] using hv⟩)

theorem quotient_right_reversible_iff (c : Con S)
    (hc : ∀ a b, c a b ↔ Collapse a b) :
    RightReversible c.Quotient ↔ RightReversibleModuloRc S := by
  have hsurj : Function.Surjective (fun a : S => (a : c.Quotient)) :=
    Quotient.mk''_surjective
  constructor
  · intro h a b
    obtain ⟨p, q, hpq⟩ := h (a : c.Quotient) (b : c.Quotient)
    obtain ⟨p, rfl⟩ := hsurj p
    obtain ⟨q, rfl⟩ := hsurj q
    change (↑(p * a) : c.Quotient) = ↑(q * b) at hpq
    obtain ⟨u, hu⟩ := (hc (p * a) (q * b)).mp (c.eq.mp hpq)
    exact ⟨p, q, u, hu⟩
  · intro h a b
    obtain ⟨a, rfl⟩ := hsurj a
    obtain ⟨b, rfl⟩ := hsurj b
    obtain ⟨p, q, u, hu⟩ := h a b
    exact ⟨(p : c.Quotient), (q : c.Quotient), c.eq.mpr ((hc _ _).mpr ⟨u, hu⟩)⟩

end RcTools
end Publication9
