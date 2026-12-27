module

public import Publication9.Basic

/-! Left reversible, right cancellative semigroups: regular and periodic cases. -/
@[expose] public section
noncomputable section
namespace Publication9
variable {S : Type} [Semigroup S] [Nonempty S]
namespace RcTools

theorem regular_group (hLR : LeftReversible S)
    (hcancel : ∀ a b u : S, a * u = b * u → a = b) (hreg : Regular S) :
    ∃ e : S, (∀ a, e * a = a ∧ a * e = a) ∧
      ∀ a, ∃ b, a * b = e ∧ b * a = e := by
  have hidem (e f : S) (he : e * e = e) (hf : f * f = f) : e = f := by
    obtain ⟨u, v, huv⟩ := hLR e f
    have hew : e * (e * u) = e * u := by rw [← mul_assoc, he]
    have hfw : f * (e * u) = e * u := by rw [huv, ← mul_assoc, hf]
    exact hcancel e f (e * u) (hew.trans hfw.symm)
  let a₀ : S := Classical.choice inferInstance
  obtain ⟨b₀, hb₀⟩ := hreg a₀
  let e := a₀ * b₀
  have he : e * e = e := by
    simpa only [e, mul_assoc] using congrArg (fun z => z * b₀) hb₀
  have hdata (a : S) : ∃ b, a * b = e ∧ b * a = e ∧ a * b * a = a := by
    obtain ⟨b, hb⟩ := hreg a
    have hab : (a * b) * (a * b) = a * b := by
      simpa only [mul_assoc] using congrArg (fun z => z * b) hb
    have hba : (b * a) * (b * a) = b * a := by
      simpa only [mul_assoc] using congrArg (fun z => b * z) hb
    exact ⟨b, hidem _ e hab he, hidem _ e hba he, hb⟩
  refine ⟨e, ?_, ?_⟩
  · intro a
    obtain ⟨b, hab, hba, hb⟩ := hdata a
    constructor
    · rw [← hab]; exact hb
    · rw [← hba, ← mul_assoc]; exact hb
  · intro a
    obtain ⟨b, hab, hba, _⟩ := hdata a
    exact ⟨b, hab, hba⟩

theorem positivePower_mul (a : S) (m n : ℕ) :
    PositivePower a m * PositivePower a n = PositivePower a (m + n + 1) := by
  induction n with
  | zero => simp [PositivePower]
  | succ n ih =>
    change PositivePower a m * (PositivePower a n * a) = PositivePower a (m + (n + 1) + 1)
    rw [← mul_assoc, ih]
    change PositivePower a (m + n + 1 + 1) = PositivePower a (m + (n + 1) + 1)
    congr 1

theorem periodic_regular
    (hcancel : ∀ a b u : S, a * u = b * u → a = b) (hper : Periodic S) : Regular S := by
  intro a
  have hrepeat : ∃ i j : ℕ, i < j ∧ PositivePower a i = PositivePower a j := by
    by_contra h
    have hi : Function.Injective (PositivePower a) := by
      intro i j hij
      by_contra hne
      obtain hlt | hgt := lt_or_gt_of_ne hne
      · exact h ⟨i, j, hlt, hij⟩
      · exact h ⟨j, i, hgt, hij.symm⟩
    exact (Set.infinite_range_of_injective hi) (hper a)
  obtain ⟨i, j, hij, heq⟩ := hrepeat
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
  have hji : j = d + i + 1 := by omega
  have hrep : PositivePower a d * PositivePower a i = PositivePower a i := by
    rw [positivePower_mul, ← hji]
    exact heq.symm
  have hshort : a * PositivePower a d = a := by
    apply hcancel _ _ (PositivePower a i)
    rw [mul_assoc, hrep]
  cases d with
  | zero =>
    change a * a = a at hshort
    exact ⟨a, by rw [hshort, hshort]⟩
  | succ d =>
    exact ⟨PositivePower a d, by simpa only [PositivePower, mul_assoc] using hshort⟩

theorem periodic_group (hLR : LeftReversible S)
    (hcancel : ∀ a b u : S, a * u = b * u → a = b) (hper : Periodic S) :
    ∃ e : S, (∀ a, e * a = a ∧ a * e = a) ∧
      ∀ a, ∃ b, a * b = e ∧ b * a = e := by
  exact regular_group hLR hcancel (periodic_regular hcancel hper)

theorem quotient_leftReversible (c : Con S) (hLR : LeftReversible S) :
    LeftReversible c.Quotient := by
  intro a b
  refine c.induction_on₂ a b fun a b => ?_
  obtain ⟨p, q, hpq⟩ := hLR a b
  exact ⟨(p : c.Quotient), (q : c.Quotient), congrArg (fun x : S => (x : c.Quotient)) hpq⟩

theorem quotient_regular (c : Con S) (hreg : Regular S) : Regular c.Quotient := by
  intro a
  refine c.induction_on a fun a => ?_
  obtain ⟨b, hb⟩ := hreg a
  exact ⟨(b : c.Quotient), congrArg (fun x : S => (x : c.Quotient)) hb⟩

theorem quotient_positivePower (c : Con S) (a : S) (n : ℕ) :
    (↑(PositivePower a n) : c.Quotient) = PositivePower (a : c.Quotient) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [PositivePower, c.coe_mul, ih]

theorem quotient_periodic (c : Con S) (hper : Periodic S) : Periodic c.Quotient := by
  intro a
  refine c.induction_on a fun a => ?_
  have hfin := (hper a).image (fun x : S => (x : c.Quotient))
  have heq : Set.range (PositivePower (a : c.Quotient)) =
      (fun x : S => (x : c.Quotient)) '' Set.range (PositivePower a) := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨PositivePower a n, ⟨n, rfl⟩, quotient_positivePower c a n⟩
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (quotient_positivePower c a n).symm⟩
  exact heq ▸ hfin

theorem groupLaw_rightReversible
    (hgroup : ∃ e : S, (∀ a, e * a = a ∧ a * e = a) ∧
      ∀ a, ∃ b, a * b = e ∧ b * a = e) : RightReversible S := by
  obtain ⟨e, _, hinv⟩ := hgroup
  intro a b
  obtain ⟨p, _, hp⟩ := hinv a
  obtain ⟨q, _, hq⟩ := hinv b
  exact ⟨p, q, hp.trans hq.symm⟩

end RcTools
end Publication9
