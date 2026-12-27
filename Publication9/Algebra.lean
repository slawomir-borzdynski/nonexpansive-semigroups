module

public import Publication9.Basic
public import Publication9.RcCongruenceTools
public import Publication9.SemigroupGroupTools
public import Publication9.AmenableMeanTools

/-! Semigroup classes from Main.tex, including the canonical rc quotient.
The rc congruence, cancellation, quotient reversibility and the regular and
periodic group cases have complete proofs. The amenable implication reuses
the proved mean argument.
-/

@[expose] public section

noncomputable section

namespace Publication9

variable {S : Type} [Semigroup S] [Nonempty S]

def RcCongruence (S : Type) [Semigroup S] : Con S :=
  conGen (fun a b : S => ∃ u : S, a * u = b * u)

abbrev RcQuotient (S : Type) [Semigroup S] := (RcCongruence S).Quotient

instance rcQuotient_nonempty : Nonempty (RcQuotient S) :=
  ⟨(RcCongruence S).toQuotient (Classical.choice ‹Nonempty S›)⟩

/-- A group law for the existing semigroup multiplication. -/
def HasGroupLaw (R : Type) [Semigroup R] : Prop :=
  ∃ e : R, (∀ a, e * a = a ∧ a * e = a) ∧
    ∀ a, ∃ b, a * b = e ∧ b * a = e

theorem rc_congruence_iff (hLR : LeftReversible S) (a b : S) :
    RcCongruence S a b ↔ ∃ u : S, a * u = b * u := by
  exact RcTools.conGen_iff hLR a b

theorem rc_right_cancel (hLR : LeftReversible S) :
    ∀ a b u : RcQuotient S, a * u = b * u → a = b := by
  exact RcTools.quotient_right_cancel (RcCongruence S) (rc_congruence_iff hLR)

theorem rc_right_reversible_iff (hLR : LeftReversible S) :
    RightReversible (RcQuotient S) ↔ RightReversibleModuloRc S := by
  exact RcTools.quotient_right_reversible_iff (RcCongruence S) (rc_congruence_iff hLR)

/-- Main.tex `lem:semigroup-classes`, regular case. -/
theorem regular_rc_group (hLR : LeftReversible S) (hreg : Regular S) :
    HasGroupLaw (RcQuotient S) := by
  exact RcTools.regular_group (RcTools.quotient_leftReversible (RcCongruence S) hLR)
    (rc_right_cancel hLR) (RcTools.quotient_regular (RcCongruence S) hreg)

/-- Main.tex `lem:semigroup-classes`, periodic case. -/
theorem periodic_rc_group (hLR : LeftReversible S) (hper : Periodic S) :
    HasGroupLaw (RcQuotient S) := by
  exact RcTools.periodic_group (RcTools.quotient_leftReversible (RcCongruence S) hLR)
    (rc_right_cancel hLR) (RcTools.quotient_periodic (RcCongruence S) hper)

theorem leftAmenable_leftReversible (h : LeftAmenable S) : LeftReversible S := by
  exact leftAmenable_leftReversible_of_mean h

omit [Nonempty S] in
theorem leftAmenable_inAR (h : LeftAmenable S) : InAR S :=
  Or.inl h

theorem two_sided_inAR (hL : LeftReversible S) (hR : RightReversible S) :
    InAR S := by
  refine Or.inr ⟨hL, ?_⟩
  intro a b
  obtain ⟨p, q, hpq⟩ := hR a b
  obtain ⟨u⟩ := ‹Nonempty S›
  exact ⟨p, q, u, congrArg (fun v => v * u) hpq⟩

theorem regular_inAR (hLR : LeftReversible S) (hreg : Regular S) : InAR S := by
  exact Or.inr ⟨hLR, (rc_right_reversible_iff hLR).mp
    (RcTools.groupLaw_rightReversible (regular_rc_group hLR hreg))⟩

theorem periodic_inAR (hLR : LeftReversible S) (hper : Periodic S) : InAR S := by
  exact Or.inr ⟨hLR, (rc_right_reversible_iff hLR).mp
    (RcTools.groupLaw_rightReversible (periodic_rc_group hLR hper))⟩

theorem group_inAR (G : Type) [Group G] : InAR G := by
  apply two_sided_inAR
  · intro a b
    exact ⟨a⁻¹, b⁻¹, by simp⟩
  · intro a b
    exact ⟨a⁻¹, b⁻¹, by simp⟩

end Publication9
