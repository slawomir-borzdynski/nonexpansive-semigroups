module

public import Publication9.CompactActionProfiles

/-! Constancy of compact profile families under right reversibility modulo rc. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9
variable {S X Y : Type} [Semigroup S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace Y] [T2Space Y]
  {K : Set X} {T : NonexpansiveAction S K} {A : S → Y → Y} {L : Set Y} {D : ℝ}
namespace CompactActionProfiles
variable (F : CompactActionProfiles T A L D)

def maxProfile (p : X) : ℝ := sSup ((fun ω => F.profile ω p) '' L)

omit [T2Space Y] in
theorem maxProfile_spec (hL : MinimalCompactAction A L) (p : X) :
    ∃ ω ∈ L, F.profile ω p = F.maxProfile p ∧
      ∀ η ∈ L, F.profile η p ≤ F.maxProfile p := by
  obtain ⟨ω, hω, hmax⟩ := hL.2.1.exists_isMaxOn hL.1 (F.continuous p).continuousOn
  have hb := (hL.2.1.image (F.continuous p)).bddAbove
  have heq : F.profile ω p = F.maxProfile p := by
    apply le_antisymm (le_csSup hb ⟨ω, hω, rfl⟩)
    exact csSup_le (hL.1.image _) (by rintro _ ⟨η, hη, rfl⟩; exact hmax hη)
  exact ⟨ω, hω, heq, fun η hη => le_csSup hb ⟨η, hη, rfl⟩⟩

omit [T2Space Y] in
theorem le_maxProfile (hL : MinimalCompactAction A L) {ω : Y} (hω : ω ∈ L) (p : X) :
    F.profile ω p ≤ F.maxProfile p := by
  obtain ⟨_, _, _, h⟩ := F.maxProfile_spec hL p
  exact h ω hω

omit [T2Space Y] in
theorem maxProfile_lipschitz (hL : MinimalCompactAction A L) :
    LipschitzWith 1 F.maxProfile := by
  have hle (p q : X) : F.maxProfile p - F.maxProfile q ≤ dist p q := by
    obtain ⟨ω, hω, heq, _⟩ := F.maxProfile_spec hL p
    have hu := F.le_maxProfile hL hω q
    have hd := (F.lipschitz ω).dist_le_mul p q
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hd
    rw [heq] at hd
    have h := (abs_le.mp hd).2
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  have hqp := hle q p
  rw [dist_comm q p] at hqp
  exact abs_le.mpr ⟨by linarith, hle p q⟩

omit [T2Space Y] in
theorem maxProfile_convex (hL : MinimalCompactAction A L) :
    ConvexOn ℝ K F.maxProfile := by
  obtain ⟨ω₀, hω₀⟩ := hL.1
  refine ⟨(F.convex ω₀ hω₀).1, ?_⟩
  intro p hp q hq a b ha hb hab
  obtain ⟨ω, hω, heq, _⟩ := F.maxProfile_spec hL (a • p + b • q)
  rw [← heq]
  have h := (F.convex ω hω).2 hp hq ha hb hab
  simp only [smul_eq_mul] at h ⊢
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (F.le_maxProfile hL hω p) ha)
    (mul_le_mul_of_nonneg_left (F.le_maxProfile hL hω q) hb))

omit [T2Space Y] in
theorem maxProfile_nonincreasing (hL : MinimalCompactAction A L)
    (hsurj : ∀ s, A s '' L = L) (s : S) (p : X) (hp : p ∈ K) :
    F.maxProfile (T.map s p) ≤ F.maxProfile p := by
  obtain ⟨ω, hω, heq, _⟩ := F.maxProfile_spec hL (T.map s p)
  rw [← hsurj s] at hω
  obtain ⟨η, hη, heqη⟩ := hω
  rw [← heq, ← heqη]
  exact (F.shift s η hη p hp).trans (F.le_maxProfile hL hη p)

omit [T2Space Y] in
theorem exists_common_maximizer (hL : MinimalCompactAction A L)
    (hne : K.Nonempty) (r : ℝ) (hr : ∀ p ∈ K, F.maxProfile p = r) :
    {ω | ω ∈ L ∧ ∀ p ∈ K, F.profile ω p = r}.Nonempty := by
  classical
  obtain ⟨p₀, hp₀⟩ := hne
  have hu (ω : Y) (hω : ω ∈ L) (p : X) (hp : p ∈ K) : F.profile ω p ≤ r :=
    (F.le_maxProfile hL hω p).trans_eq (hr p hp)
  have hwitness (B : Finset K) : ∃ z ∈ K, ∀ ω ∈ L, F.profile ω z = r →
      ∀ p ∈ B, F.profile ω p = r := by
    induction B using Finset.induction_on with
    | empty =>
      refine ⟨p₀, hp₀, ?_⟩
      intro ω hω hval p hp
      simp at hp
    | @insert p B hpB ih =>
      obtain ⟨z, hz, hzprop⟩ := ih
      let mid := (1 / 2 : ℝ) • (p : X) + (1 / 2 : ℝ) • z
      have hm := (F.convex (Classical.choose hL.1) (Classical.choose_spec hL.1)).1
        p.property hz (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
      refine ⟨mid, hm, ?_⟩
      intro ω hω hmid q hq
      have hpu := hu ω hω p p.property
      have hzu := hu ω hω z hz
      have hcv := (F.convex ω hω).2 p.property hz
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
      change F.profile ω mid ≤ (1 / 2 : ℝ) * F.profile ω p + (1 / 2 : ℝ) * F.profile ω z at hcv
      rw [hmid] at hcv
      have hpval : F.profile ω p = r := by linarith
      have hzval : F.profile ω z = r := by linarith
      obtain rfl | hq := Finset.mem_insert.mp hq
      · exact hpval
      · exact hzprop ω hω hzval q hq
  have hn := hL.2.1.inter_iInter_nonempty (fun p : K => {ω | F.profile ω p = r})
    (fun p => isClosed_eq (F.continuous p) continuous_const) (fun B => by
      obtain ⟨z, hz, hzprop⟩ := hwitness B
      obtain ⟨ω, hω, heq, _⟩ := F.maxProfile_spec hL z
      refine ⟨ω, hω, mem_iInter.mpr fun p => mem_iInter.mpr fun hp => ?_⟩
      exact hzprop ω hω (heq.trans (hr z hz)) p hp)
  simpa only [Set.nonempty_def, mem_inter_iff, mem_iInter, mem_ofPred_eq, Subtype.forall] using hn

/-- The compact maxima and inverse-image argument for the second AR alternative. -/
theorem constant_of_rightReversibleModuloRc [Nonempty S]
    (hL : MinimalCompactAction A L) (hcont : ∀ s, Continuous (A s))
    (hmul : ∀ s t y, A (s * t) y = A s (A t y))
    (hsurj : ∀ s, A s '' L = L) (hRC : RightReversibleModuloRc S)
    (hne : K.Nonempty) (hk : IsClosed K) (hmin : MinimalInvariant T) :
    ∃ r : ℝ, ∀ ω ∈ L, ∀ p ∈ K, F.profile ω p = r := by
  classical
  obtain ⟨p₀, hp₀⟩ := hne
  let r := F.maxProfile p₀
  have hconst := hmin.convex_function_constant hk F.maxProfile
    (F.maxProfile_lipschitz hL).continuous.continuousOn (F.maxProfile_convex hL)
    (F.maxProfile_nonincreasing hL hsurj)
  have hr : ∀ p ∈ K, F.maxProfile p = r := fun p hp => hconst p hp p₀ hp₀
  let L₀ := {ω | ω ∈ L ∧ ∀ p ∈ K, F.profile ω p = r}
  have hL₀n : L₀.Nonempty := F.exists_common_maximizer hL ⟨p₀, hp₀⟩ r hr
  have hL₀c : IsClosed L₀ := by
    have heq : L₀ = L ∩ ⋂ p ∈ K, {ω | F.profile ω p = r} := by ext; simp [L₀]
    rw [heq]
    exact hL.2.1.isClosed.inter (isClosed_biInter fun p _ =>
      isClosed_eq (F.continuous p) continuous_const)
  have hback (s : S) (ω : Y) (hω : ω ∈ L) (hs : A s ω ∈ L₀) : ω ∈ L₀ := by
    refine ⟨hω, fun p hp => ?_⟩
    apply le_antisymm ((F.le_maxProfile hL hω p).trans_eq (hr p hp))
    have h := F.shift s ω hω p hp
    rw [hs.2 _ (T.mapsTo s hp)] at h
    exact h
  have heqrc (a b u : S) (hab : a * u = b * u) (ω : Y) (hω : ω ∈ L) :
      A a ω = A b ω := by
    rw [← hsurj u] at hω
    obtain ⟨η, _, rfl⟩ := hω
    rw [← hmul, hab, hmul]
  let B : S → Set Y := fun s => L ∩ (A s) ⁻¹' L₀
  have hBc (s : S) : IsClosed (B s) := hL.2.1.isClosed.inter (hL₀c.preimage (hcont s))
  have hBk (s : S) : IsCompact (B s) := hL.2.1.of_isClosed_subset (hBc s) inter_subset_left
  have hBn (s : S) : (B s).Nonempty := by
    obtain ⟨ω, hω⟩ := hL₀n
    have hωL := hω.1
    rw [← hsurj s] at hωL
    obtain ⟨η, hη, heq⟩ := hωL
    refine ⟨η, hη, ?_⟩
    change A s η ∈ L₀
    rwa [heq]
  have hdir : Directed (· ⊇ ·) B := by
    intro s t
    obtain ⟨a, b, u, hab⟩ := hRC s t
    refine ⟨a * s, ?_, ?_⟩
    · intro ω hω
      refine ⟨hω.1, hback a (A s ω) (hL.2.2.1 s hω.1) ?_⟩
      have hh : A (a * s) ω ∈ L₀ := hω.2
      simpa only [hmul] using hh
    · intro ω hω
      refine ⟨hω.1, hback b (A t ω) (hL.2.2.1 t hω.1) ?_⟩
      have heq := heqrc (a * s) (b * t) u hab ω hω.1
      rw [← hmul, ← heq]
      exact hω.2
  let N := ⋂ s, B s
  have hNn : N.Nonempty :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed B hdir hBn hBk hBc
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hNsub : N ⊆ L := fun ω hω => (mem_iInter.mp hω s₀).1
  have hNk : IsCompact N := hL.2.1.of_isClosed_subset (isClosed_iInter hBc) hNsub
  have hNi : ∀ h, MapsTo (A h) N N := by
    intro h ω hω
    apply mem_iInter.mpr
    intro s
    refine ⟨hL.2.2.1 h (hNsub hω), ?_⟩
    have hh : A (s * h) ω ∈ L₀ := (mem_iInter.mp hω (s * h)).2
    change A s (A h ω) ∈ L₀
    simpa only [hmul] using hh
  have hNeq : N = L := hL.2.2.2 N hNsub hNn hNk hNi
  refine ⟨r, fun ω hω p hp => ?_⟩
  have hN : ω ∈ N := hNeq.symm ▸ hω
  exact (hback s₀ ω hω (mem_iInter.mp hN s₀).2).2 p hp

end CompactActionProfiles
end Publication9
