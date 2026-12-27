module

public import Publication9.Revision20261222.ProductFactors
public import Publication9.Revision20261222.SumNormalStructure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-! Proposition 4.9 for two summands in the form used
in Example 4.10. We represent E ⊕₂ F by WithLp 2 (E
× F) and the sum with the maximum norm by E × F. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Pointwise
namespace Publication9.Revision20261222

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A pair of spaces indexed by Bool. -/
def PairFamily (E F : Type) : Bool → Type
  | false => E
  | true => F

instance : ∀ b, NormedAddCommGroup (PairFamily E F b)
  | false => inferInstanceAs (NormedAddCommGroup E)
  | true => inferInstanceAs (NormedAddCommGroup F)

instance : ∀ b, NormedSpace ℝ (PairFamily E F b)
  | false => inferInstanceAs (NormedSpace ℝ E)
  | true => inferInstanceAs (NormedSpace ℝ F)

instance [CompleteSpace E] [CompleteSpace F] : ∀ b, CompleteSpace (PairFamily E F b)
  | false => inferInstanceAs (CompleteSpace E)
  | true => inferInstanceAs (CompleteSpace F)

/-- The injection of the first summand into E ⊕₂ F. -/
def pairInl (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : E →L[ℝ] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ E F)

/-- The injection of the second summand into E ⊕₂ F. -/
def pairInr (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : F →L[ℝ] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ E F)

theorem pairInl_add_pairInr (x : WithLp 2 (E × F)) :
    pairInl E F x.fst + pairInr E F x.snd = x :=
  DFunLike.congr_fun (WithLp.idemFst_add_idemSnd (p := 2) (α := E) (β := F)) x

theorem norm_pairInl (x : E) : ‖pairInl E F x‖ = ‖x‖ := WithLp.norm_toLp_fst 2 E F x

theorem norm_pairInr (x : F) : ‖pairInr E F x‖ = ‖x‖ := WithLp.norm_toLp_snd 2 E F x

/-- Decomposition of E ⊕₂ F into its two summands. -/
def pairCoordinates (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    SumCoordinates (WithLp 2 (E × F)) (PairFamily E F) where
  coord
    | false => WithLp.fstL 2 ℝ E F
    | true => WithLp.sndL 2 ℝ E F
  put
    | false => pairInl E F
    | true => pairInr E F
  norm_put
    | false, x => norm_pairInl x
    | true, x => norm_pairInr x
  same
    | false, _ => rfl
    | true, _ => rfl
  other
    | false, true, _, _ => rfl
    | true, false, _, _ => rfl
    | false, false, h, _ => absurd rfl h
    | true, true, h, _ => absurd rfl h
  expansion x := by
    have h := hasSum_fintype (fun b : Bool => (match b with
      | false => pairInl E F x.fst
      | true => pairInr E F x.snd : WithLp 2 (E × F)))
    rw [Fintype.sum_bool, add_comm, pairInl_add_pairInr] at h
    refine h.congr_fun fun b => ?_
    cases b <;> rfl

/-- The Euclidean plane as the scalar space G. -/
def planeCoordinates : SumCoordinates (EuclideanSpace ℝ Bool) (fun _ : Bool => ℝ) where
  coord i := EuclideanSpace.proj i
  put i := ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i 1)
  norm_put i x := by simp [norm_smul]
  same i x := by simp
  other i j h x := by simp [h]
  expansion x := by
    have h := hasSum_fintype fun i : Bool =>
      ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ)) (x i)
    have he : ∑ i : Bool, ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single i (1 : ℝ)) (x i) = x := by
      ext i
      cases i <;> simp
    rwa [he] at h

/-- The vector of the two component norms. -/
def pairNorms (x : WithLp 2 (E × F)) : EuclideanSpace ℝ Bool :=
  WithLp.toLp 2 fun b => ‖(pairCoordinates E F).coord b x‖

theorem pair_absoluteSum : AbsoluteSum (pairCoordinates E F) planeCoordinates pairNorms where
  absolute x y h := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (h i))
  coord _ _ := rfl
  norm x := by
    rw [EuclideanSpace.norm_eq, WithLp.prod_norm_eq_of_L2, Fintype.sum_bool, add_comm]
    change √(‖‖x.fst‖‖ ^ 2 + ‖‖x.snd‖‖ ^ 2) = _
    rw [norm_norm, norm_norm]

/-- The sum of two weakly compact sets. -/
theorem weaklyCompact_add {A B : Set E} (hA : WeaklyCompact A) (hB : WeaklyCompact B) :
    WeaklyCompact (A + B) := by
  unfold WeaklyCompact at *
  rw [Set.image_add]
  exact IsCompact.add hA hB

/-- The product A × B in the sum E ⊕₂ F. -/
def pairSet (A : Set E) (B : Set F) : Set (WithLp 2 (E × F)) :=
  {x | x.fst ∈ A ∧ x.snd ∈ B}

theorem weaklyCompact_pairSet {A : Set E} {B : Set F} (hA : WeaklyCompact A)
    (hB : WeaklyCompact B) : WeaklyCompact (pairSet A B) := by
  have h : pairSet A B = pairInl E F '' A + pairInr E F '' B := by
    ext x
    constructor
    · exact fun hx => ⟨_, mem_image_of_mem (pairInl E F) hx.1, _, mem_image_of_mem (pairInr E F) hx.2,
        pairInl_add_pairInr x⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      constructor
      · change a + 0 ∈ A
        rwa [add_zero]
      · change 0 + b ∈ B
        rwa [zero_add]
  rw [h]
  exact weaklyCompact_add (weaklyCompact_linear_image hA (pairInl E F))
    (weaklyCompact_linear_image hB (pairInr E F))

theorem convex_pairSet {A : Set E} {B : Set F} (hA : Convex ℝ A) (hB : Convex ℝ B) :
    Convex ℝ (pairSet A B) := fun _ hx _ hy _ _ hs ht hst =>
  ⟨hA hx.1 hy.1 hs ht hst, hB hx.2 hy.2 hs ht hst⟩

theorem weaklyCompact_prod {A : Set E} {B : Set F} (hA : WeaklyCompact A)
    (hB : WeaklyCompact B) : WeaklyCompact (A ×ˢ B) := by
  have h : A ×ˢ B = WithLp.prodContinuousLinearEquiv 2 ℝ E F '' pairSet A B := by
    ext x
    exact ⟨fun hx => ⟨WithLp.toLp 2 x, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
  rw [h]
  exact weaklyCompact_linear_image (weaklyCompact_pairSet hA hB)
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).toContinuousLinearMap

variable [CompleteSpace E] [CompleteSpace F]

/-- Proposition 4.9 for subsets of E ⊕₂ F. -/
theorem normalStructureStar_pair {A : Set (WithLp 2 (E × F))} (hw : WeaklyCompact A)
    (hc : Convex ℝ A) (hE : HasStar E ∨ HasWeakNormalStructure E)
    (hF : HasStar F ∨ HasWeakNormalStructure F) : HasNormalStructureStar A :=
  pair_absoluteSum.normalStructureStar_of_factors hw hc fun b => match b with
    | false => hE
    | true => hF

/-- The final assertion of Proposition 4.9 for E × F with the maximum norm. -/
theorem rf0InvLR_prod {K : Set (E × F)} (hn : K.Nonempty) (hw : WeaklyCompact K)
    (hc : Convex ℝ K) (hE : HasStar E ∨ HasWeakNormalStructure E)
    (hF : HasStar F ∨ HasWeakNormalStructure F) : HasRF0InvLR K := by
  intro S _ hne hLR T
  obtain ⟨d⟩ := hne
  let P : ∀ b, (E × F) →L[ℝ] PairFamily E F b
    | false => ContinuousLinearMap.fst ℝ E F
    | true => ContinuousLinearMap.snd ℝ E F
  have hs : ∀ b, HasStar (PairFamily E F b) ∨ HasWeakNormalStructure (PairFamily E F b)
    | false => hE
    | true => hF
  have hwP (b) := weaklyCompact_linear_image hw (P b)
  have hcP (b) := hc.linear_image (P b).toLinearMap
  refine (product_factor_retraction (ι := Unit) (κ := fun _ => Bool)
    (Y := fun _ => PairFamily E F) (B := fun _ b => P b '' K) T hLR hn hw hc
    (fun _ => hwP) (fun _ => hcP)
    (fun _ b => normalStructureStar_of_star_or_weakNormal (hwP b) (hcP b) (hs b))
    (fun _ => K) (iUnion_const K).symm fun _ => ?_).2
  refine ⟨d, fun x b => P b (T.map d x), fun y => (y false, y true), ?_, ?_, ?_,
    fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have h := T.nonexpansive d _ hx _ hy
    rw [NNReal.coe_one, one_mul, dist_eq_norm x y]
    refine ((dist_pi_le_iff (norm_nonneg _)).mpr fun b => ?_).trans le_rfl
    rw [dist_eq_norm, ← map_sub]
    refine le_trans ?_ h
    cases b
    · exact norm_fst_le (T.map d x - T.map d y)
    · exact norm_snd_le (T.map d x - T.map d y)
  · exact fun x hx b _ => mem_image_of_mem (P b) (T.mapsTo d hx)
  · refine (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith
    rw [NNReal.coe_one, one_mul, Prod.dist_eq]
    exact max_le (dist_le_pi_dist x y false) (dist_le_pi_dist x y true)

end Publication9.Revision20261222
