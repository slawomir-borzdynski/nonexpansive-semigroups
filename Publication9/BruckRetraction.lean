module

public import Publication9.ActionReduction

/-! Bruck's retraction argument for hereditary common fixed points.
The topology on maps is pointwise weak; no map is assumed weakly continuous. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9
variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Semigroup S] {C : Set X}

namespace Bruck

abbrev Map (C : Set X) := C → WeakSpace ℝ X

def value (f : Map C) (x : C) : X := (toWeakSpace ℝ X).symm (f x)

def Family (T : NonexpansiveAction S C) : Set (Map C) :=
  {f | (∀ x, value f x ∈ C) ∧
    (∀ x y, ‖value f x - value f y‖ ≤ ‖(x : X) - y‖) ∧
    (∀ x : C, (x : X) ∈ CommonFixed T → value f x = x) ∧
    ∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant T V →
      ∀ x : C, (x : X) ∈ V → value f x ∈ V}

def Below (f g : Map C) : Prop :=
  ∀ x y, ‖value f x - value f y‖ ≤ ‖value g x - value g y‖

theorem weak_mem_image (V : Set X) (w : WeakSpace ℝ X) :
    w ∈ toWeakSpace ℝ X '' V ↔ (toWeakSpace ℝ X).symm w ∈ V := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hw
    exact ⟨_, hw, (toWeakSpace ℝ X).apply_symm_apply w⟩

theorem isClosed_value_mem (x : C) {V : Set X} (hv : IsClosed V) (hc : Convex ℝ V) :
    IsClosed {f : Map C | value f x ∈ V} := by
  have hw := OAI.ReflexiveFixedPoints.isClosed_toWeakSpace_image_of_closed_convex hv hc
  convert hw.preimage (show Continuous (fun f : Map C => f x) from continuous_apply x) using 1
  ext f
  simp only [mem_ofPred_eq, mem_preimage, weak_mem_image, value]

theorem isClosed_norm_sub_le (x y : C) (r : ℝ) :
    IsClosed {f : Map C | ‖value f x - value f y‖ ≤ r} := by
  have hw := OAI.ReflexiveFixedPoints.weaklyClosed_closedBall (0 : X) r
  change IsClosed (toWeakSpace ℝ X '' Metric.closedBall (0 : X) r) at hw
  convert hw.preimage ((show Continuous (fun f : Map C => f x) from continuous_apply x).sub
    (show Continuous (fun f : Map C => f y) from continuous_apply y)) using 1
  ext f
  simp only [mem_ofPred_eq, mem_preimage, weak_mem_image, Metric.mem_closedBall,
    dist_eq_norm, sub_zero, Pi.sub_apply, map_sub, value]

theorem family_closed (T : NonexpansiveAction S C) (hw : WeaklyCompact C) :
    IsClosed (Family T) := by
  have hrange : IsClosed {f : Map C | ∀ x, value f x ∈ C} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun x => ?_
    have hclosed := (show IsCompact (toWeakSpace ℝ X '' C) from hw).isClosed
    convert hclosed.preimage (show Continuous (fun f : Map C => f x) from continuous_apply x) using 1
    ext f
    simp only [mem_ofPred_eq, mem_preimage, weak_mem_image, value]
  have hnonexp : IsClosed {f : Map C | ∀ x y,
      ‖value f x - value f y‖ ≤ ‖(x : X) - y‖} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_norm_sub_le x y _
  have hfixed : IsClosed {f : Map C | ∀ x : C,
      (x : X) ∈ CommonFixed T → value f x = x} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun _ => ?_
    have heq : {f : Map C | value f x = x} =
        {f : Map C | f x = toWeakSpace ℝ X x} := by
      ext f
      exact (toWeakSpace ℝ X).symm.injective.eq_iff
    rw [heq]
    exact isClosed_eq (continuous_apply x) continuous_const
  have hpres : IsClosed {f : Map C | ∀ V ⊆ C, IsClosed V → Convex ℝ V →
      Invariant T V → ∀ x : C, (x : X) ∈ V → value f x ∈ V} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun V => isClosed_iInter fun _ => isClosed_iInter fun hv =>
      isClosed_iInter fun hc => isClosed_iInter fun _ => isClosed_iInter fun x =>
        isClosed_iInter fun _ => isClosed_value_mem x hv hc
  exact hrange.inter (hnonexp.inter (hfixed.inter hpres))

theorem family_compact (T : NonexpansiveAction S C) (hw : WeaklyCompact C) :
    IsCompact (Family T) := by
  have hprod : IsCompact (Set.pi univ (fun _ : C => toWeakSpace ℝ X '' C)) :=
    isCompact_univ_pi fun _ => hw
  apply hprod.of_isClosed_subset (family_closed T hw)
  intro f hf x _
  exact ⟨value f x, hf.1 x, (toWeakSpace ℝ X).apply_symm_apply _⟩

theorem family_convex (T : NonexpansiveAction S C) (hc : Convex ℝ C) :
    Convex ℝ (Family T) := by
  intro f hf g hg a b ha hb hab
  have hv (x : C) : value (a • f + b • g) x = a • value f x + b • value g x := by
    simp [value]
  refine ⟨fun x => hv x ▸ hc (hf.1 x) (hg.1 x) ha hb hab, ?_, ?_, ?_⟩
  · intro x y
    rw [hv, hv]
    calc
      ‖a • value f x + b • value g x - (a • value f y + b • value g y)‖ =
          ‖a • (value f x - value f y) + b • (value g x - value g y)‖ := by
            congr 1; simp only [smul_sub]; abel
      _ ≤ ‖a • (value f x - value f y)‖ + ‖b • (value g x - value g y)‖ := norm_add_le _ _
      _ = a * ‖value f x - value f y‖ + b * ‖value g x - value g y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * ‖(x : X) - y‖ + b * ‖(x : X) - y‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (hf.2.1 x y) ha)
          (mul_le_mul_of_nonneg_left (hg.2.1 x y) hb)
      _ = ‖(x : X) - y‖ := by rw [← add_mul, hab, one_mul]
  · intro x hx
    rw [hv, hf.2.2.1 x hx, hg.2.2.1 x hx, ← add_smul, hab, one_smul]
  · intro V hVC hvclosed hvc hi x hx
    rw [hv]
    exact hvc (hf.2.2.2 V hVC hvclosed hvc hi x hx)
      (hg.2.2.2 V hVC hvclosed hvc hi x hx) ha hb hab

theorem compact_minimal {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (A : Set Y) (hne : A.Nonempty) (hcompact : IsCompact A)
    (r : Y → Y → Prop) (hclosed : ∀ g, IsClosed {f | r f g})
    (hrefl : ∀ f, r f f) (htrans : ∀ {f g h}, r f g → r g h → r f h) :
    ∃ p ∈ A, ∀ q ∈ A, r q p → r p q := by
  classical
  let rel (f g : A) := r g.val f.val
  let : Std.Refl rel := ⟨fun _ => hrefl _⟩
  have hbound (c : Set A) (hchain : IsChain rel c) : ∃ ub : A, ∀ a ∈ c, rel a ub := by
    obtain rfl | hcn := c.eq_empty_or_nonempty
    · obtain ⟨p, hp⟩ := hne
      exact ⟨⟨p, hp⟩, fun _ h => False.elim h⟩
    let : Nonempty c := hcn.to_subtype
    let D (q : c) : Set Y := A ∩ {f | r f q.val.val}
    have hdir : Directed (· ⊇ ·) D := by
      intro q v
      obtain hqv | hvq := hchain.total q.property v.property
      · exact ⟨v, fun f hf => ⟨hf.1, htrans hf.2 hqv⟩, Subset.rfl⟩
      · exact ⟨q, Subset.rfl, fun f hf => ⟨hf.1, htrans hf.2 hvq⟩⟩
    obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      D hdir (fun q => ⟨q.val.val, q.val.property, hrefl _⟩)
      (fun q => hcompact.inter_right (hclosed _))
      (fun q => hcompact.isClosed.inter (hclosed _))
    obtain ⟨q, hq⟩ := hcn
    have hpA := (mem_iInter.mp hp ⟨q, hq⟩).1
    exact ⟨⟨p, hpA⟩, fun q hq => (mem_iInter.mp hp ⟨q, hq⟩).2⟩
  obtain ⟨p, hp⟩ := exists_maximal_of_chains_bounded hbound
    (fun hfg hgh => htrans hgh hfg)
  exact ⟨p.val, p.property, fun q hq hqp => hp ⟨q, hq⟩ hqp⟩

theorem id_mem (T : NonexpansiveAction S C) :
    (fun x : C => toWeakSpace ℝ X x) ∈ Family T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x; simpa only [value, LinearEquiv.symm_apply_apply] using x.property
  · intro x y; simp [value]
  · intro x _; simp [value]
  · intro V _ _ _ _ x hx; simpa [value] using hx

theorem exists_minimal (T : NonexpansiveAction S C) (hw : WeaklyCompact C) :
    ∃ P ∈ Family T, ∀ Q ∈ Family T, Below Q P → Below P Q := by
  apply compact_minimal (Family T) ⟨_, id_mem T⟩ (family_compact T hw) Below
  · intro g
    simp only [Below, ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_norm_sub_le x y _
  · exact fun _ _ _ => le_rfl
  · exact fun hfg hgh x y => (hfg x y).trans (hgh x y)

def comp {T : NonexpansiveAction S C} (f g : Map C) (hg : g ∈ Family T) : Map C :=
  fun x => f ⟨value g x, hg.1 x⟩

theorem comp_mem {T : NonexpansiveAction S C} {f g : Map C}
    (hf : f ∈ Family T) (hg : g ∈ Family T) : comp f g hg ∈ Family T := by
  refine ⟨fun x => hf.1 ⟨value g x, hg.1 x⟩, ?_, ?_, ?_⟩
  · intro x y
    exact (hf.2.1 ⟨value g x, hg.1 x⟩ ⟨value g y, hg.1 y⟩).trans (hg.2.1 x y)
  · intro x hx
    change value f ⟨value g x, hg.1 x⟩ = x
    have heq : (⟨value g x, hg.1 x⟩ : C) = x := Subtype.ext (hg.2.2.1 x hx)
    rw [heq]
    exact hf.2.2.1 x hx
  · intro V hVC hv hc hi x hx
    exact hf.2.2.2 V hVC hv hc hi _ (hg.2.2.2 V hVC hv hc hi x hx)

theorem comp_below {T : NonexpansiveAction S C} {f g : Map C}
    (hf : f ∈ Family T) (hg : g ∈ Family T) : Below (comp f g hg) g := by
  intro x y
  exact hf.2.1 ⟨value g x, hg.1 x⟩ ⟨value g y, hg.1 y⟩

def actionMap (T : NonexpansiveAction S C) (s : S) : Map C :=
  fun x => toWeakSpace ℝ X (T.map s x)

theorem actionMap_mem (T : NonexpansiveAction S C) (s : S) :
    actionMap T s ∈ Family T := by
  have hv (x : C) : value (actionMap T s) x = T.map s x := by simp [value, actionMap]
  refine ⟨fun x => (hv x).symm ▸ T.mapsTo s x.property, ?_, ?_, ?_⟩
  · intro x y
    rw [hv, hv]
    exact T.nonexpansive s x x.property y y.property
  · intro x hx
    rw [hv]
    exact hx.2 s
  · intro V _ _ _ hi x hx
    rw [hv]
    exact hi s hx

def orbit (T : NonexpansiveAction S C) (z : C) : Set X :=
  (fun f : Map C => value f z) '' Family T

theorem orbit_weaklyCompact (T : NonexpansiveAction S C) (hw : WeaklyCompact C) (z : C) :
    WeaklyCompact (orbit T z) := by
  unfold WeaklyCompact orbit
  rw [image_image]
  convert (family_compact T hw).image (show Continuous (fun f : Map C => f z) from
    continuous_apply z) using 1
  simp only [value, LinearEquiv.apply_symm_apply]

theorem orbit_convex (T : NonexpansiveAction S C) (hc : Convex ℝ C) (z : C) :
    Convex ℝ (orbit T z) := by
  let ev : Map C →ₗ[ℝ] X := {
    toFun := fun f => value f z
    map_add' := by intro f g; simp [value]
    map_smul' := by intro a f; simp [value] }
  exact (family_convex T hc).linear_image ev

theorem orbit_invariant (T : NonexpansiveAction S C) (z : C) :
    Invariant T (orbit T z) := by
  rintro s w ⟨Q, hQ, rfl⟩
  refine ⟨comp (actionMap T s) Q hQ, comp_mem (actionMap_mem T s) hQ, ?_⟩
  simp [comp, actionMap, value]

theorem retraction (hne : C.Nonempty) (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (T : NonexpansiveAction S C)
    (hhered : ∀ V ⊆ C, V.Nonempty → IsClosed V → Convex ℝ V → Invariant T V →
      ∃ x ∈ V, ∀ s, T.map s x = x) :
    ∃ R : X → X, IsRetraction C (CommonFixed T) R ∧
      ∀ V ⊆ C, IsClosed V → Convex ℝ V → Invariant T V → MapsTo R V V := by
  classical
  obtain ⟨P, hP, hminimal⟩ := exists_minimal T hw
  have hfixed (z : C) : value P z ∈ CommonFixed T := by
    let p : C := ⟨value P z, hP.1 z⟩
    have hsub : orbit T p ⊆ C := by
      rintro _ ⟨Q, hQ, rfl⟩
      exact hQ.1 p
    have hwO := orbit_weaklyCompact T hw p
    have hnO : (orbit T p).Nonempty := ⟨value P p, P, hP, rfl⟩
    obtain ⟨a, haO, hafix⟩ := hhered (orbit T p) hsub hnO hwO.isClosed
      (orbit_convex T hc p) (orbit_invariant T p)
    have haC := hsub haO
    have haF : a ∈ CommonFixed T := ⟨haC, hafix⟩
    obtain ⟨H, hH, hHa⟩ := haO
    have hPa : value P ⟨a, haC⟩ = a := hP.2.2.1 _ haF
    have hHPa : value (comp H P hP) ⟨a, haC⟩ = a := by
      change value H ⟨value P ⟨a, haC⟩, _⟩ = a
      convert hH.2.2.1 ⟨a, haC⟩ haF using 1
      congr 1
      exact Subtype.ext hPa
    have hd := hminimal (comp H P hP) (comp_mem hH hP) (comp_below hH hP) z ⟨a, haC⟩
    have hHPz : value (comp H P hP) z = a := hHa
    rw [hPa, hHPa, hHPz, sub_self, norm_zero] at hd
    have heq : value P z = a := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hd (norm_nonneg _)))
    exact heq.symm ▸ haF
  obtain ⟨x₀, hx₀⟩ := hne
  let R : X → X := fun x => if hx : x ∈ C then value P ⟨x, hx⟩ else x₀
  have hR (x : C) : R x = value P x := by simp [R]
  refine ⟨R, ⟨fun _ hx => hx.1, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    rw [hR ⟨x, hx⟩]
    exact hfixed ⟨x, hx⟩
  · intro x hx
    rw [hR ⟨x, hx.1⟩]
    exact hP.2.2.1 _ hx
  · intro x hx y hy
    rw [hR ⟨x, hx⟩, hR ⟨y, hy⟩]
    exact hP.2.1 _ _
  · intro V hVC hv hvc hi x hx
    rw [hR ⟨x, hVC hx⟩]
    exact hP.2.2.2 V hVC hv hvc hi _ hx

end Bruck
end Publication9
