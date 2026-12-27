module

public import Publication9.Revision20261222.SumNormalStructure
public import Publication9.Revision20261222.ExampleNoFiniteCover

/-! Absolute norms on ℝᵐ and finite sums (⊕ᵢ Eᵢ)_N. The forward implication of
Proposition 4.12 states that every strictly convex absolute norm preserves NS_*. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Pointwise
namespace Publication9.Revision20261222

variable {m : ℕ}

/-- An absolute norm on ℝᵐ depends only on the absolute values of the coordinates. -/
structure AbsNorm (m : ℕ) extends Seminorm ℝ (Fin m → ℝ) where
  eq_zero : ∀ x, toFun x = 0 → x = 0
  absolute : ∀ x y, (∀ i, |x i| = |y i|) → toFun x = toFun y

namespace AbsNorm

instance : CoeFun (AbsNorm m) fun _ => (Fin m → ℝ) → ℝ := ⟨fun N => N.toSeminorm⟩

variable (N : AbsNorm m)

theorem nonneg (x : Fin m → ℝ) : 0 ≤ N x := apply_nonneg N.toSeminorm x

theorem add_le (x y : Fin m → ℝ) : N (x + y) ≤ N x + N y := map_add_le_add N.toSeminorm x y

theorem smul (c : ℝ) (x : Fin m → ℝ) : N (c • x) = |c| * N x := map_smul_eq_mul N.toSeminorm c x

theorem congr_abs {x y : Fin m → ℝ} (h : ∀ i, |x i| = |y i|) : N x = N y := N.absolute x y h

theorem update_le (y : Fin m → ℝ) (i : Fin m) {c : ℝ} (hc : |c| ≤ |y i|) :
    N (Function.update y i c) ≤ N y := by
  by_cases hy : y i = 0
  · have h0 : c = y i := by
      rw [hy, abs_zero] at hc
      rw [hy, abs_nonpos_iff.mp hc]
    rw [h0, Function.update_eq_self]
  have h1 : |c / y i| ≤ 1 := by
    rw [abs_div]
    exact div_le_one_of_le₀ hc (abs_nonneg _)
  obtain ⟨h2, h3⟩ := abs_le.mp h1
  have he : Function.update y i c =
      ((1 + c / y i) / 2) • y + ((1 - c / y i) / 2) • Function.update y i (-y i) := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    · simp only [Function.update_of_ne hk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hn : N (Function.update y i (-y i)) = N y := N.congr_abs fun k => by
    by_cases hk : k = i
    · subst hk
      rw [Function.update_self, abs_neg]
    · rw [Function.update_of_ne hk]
  rw [he]
  refine (N.add_le _ _).trans ?_
  rw [N.smul, N.smul, hn, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  linarith

/-- An absolute norm is monotone in the absolute values of the coordinates. -/
theorem mono {x y : Fin m → ℝ} (h : ∀ i, |x i| ≤ |y i|) : N x ≤ N y := by
  classical
  have hs (s : Finset (Fin m)) : N (fun i => if i ∈ s then x i else y i) ≤ N y := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      refine le_trans ?_ ih
      have he : (fun i => if i ∈ insert j s then x i else y i) =
          Function.update (fun i => if i ∈ s then x i else y i) j (x j) := by
        funext k
        by_cases hk : k = j
        · subst hk
          simp
        · simp [Finset.mem_insert, hk]
      rw [he]
      refine N.update_le _ j ?_
      simpa [hj] using h j
  simpa using hs Finset.univ

/-- The length of the i-th coordinate unit vector. -/
def axis (i : Fin m) : ℝ := N (Pi.single i 1)

theorem single (i : Fin m) (c : ℝ) : N (Pi.single i c) = |c| * N.axis i := by
  have h : (Pi.single i c : Fin m → ℝ) = c • Pi.single i 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h, N.smul]
  rfl

theorem axis_pos (i : Fin m) : 0 < N.axis i := by
  refine (N.nonneg _).lt_of_ne fun h => ?_
  have h1 := congrFun (N.eq_zero _ h.symm) i
  simp at h1

theorem abs_mul_axis_le (x : Fin m → ℝ) (i : Fin m) : |x i| * N.axis i ≤ N x := by
  rw [← N.single]
  refine N.mono fun k => ?_
  by_cases hk : k = i
  · subst hk
    rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hk, abs_zero]
    exact abs_nonneg _

theorem le_sum (x : Fin m → ℝ) : N x ≤ ∑ i, |x i| * N.axis i := by
  have h : x = ∑ i, Pi.single i (x i) := (Finset.univ_sum_single x).symm
  calc N x = N (∑ i, Pi.single i (x i)) := by rw [← h]
    _ ≤ ∑ i, N (Pi.single i (x i)) :=
        Finset.le_sum_of_subadditive N (map_zero N.toSeminorm).le N.add_le _ _
    _ = _ := Finset.sum_congr rfl fun i _ => N.single i _

end AbsNorm

/-- The sum (⊕ᵢ Eᵢ)_N with norm N(‖x₁‖, …, ‖x_m‖). -/
def NormSum (_ : AbsNorm m) (E : Fin m → Type) : Type := ∀ i, E i

namespace NormSum

variable {N : AbsNorm m} {E : Fin m → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)]

instance : AddCommGroup (NormSum N E) := inferInstanceAs (AddCommGroup (∀ i, E i))
instance : Module ℝ (NormSum N E) := inferInstanceAs (Module ℝ (∀ i, E i))
instance : Norm (NormSum N E) := ⟨fun x => N fun i => ‖x i‖⟩

omit [∀ i, NormedSpace ℝ (E i)] in
theorem norm_def (x : NormSum N E) : ‖x‖ = N fun i => ‖x i‖ := rfl

theorem core (N : AbsNorm m) (E : Fin m → Type) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] : NormedSpace.Core ℝ (NormSum N E) where
  norm_nonneg _ := N.nonneg _
  norm_smul c x := by
    refine Eq.trans ?_ (N.smul c fun i => ‖x i‖)
    refine N.congr_abs fun i => ?_
    change |‖c • x i‖| = |c * ‖x i‖|
    rw [norm_smul, abs_mul, abs_mul, abs_norm, abs_norm, Real.norm_eq_abs]
  norm_triangle x y := by
    refine le_trans (N.mono fun i => ?_) (N.add_le _ _)
    rw [abs_norm, Pi.add_apply, abs_of_nonneg (by positivity)]
    exact norm_add_le (x i) (y i)
  norm_eq_zero_iff x := by
    refine ⟨fun h => funext fun i => ?_, fun h => ?_⟩
    · exact norm_eq_zero.mp (congrFun (N.eq_zero _ h) i)
    · subst h
      rw [norm_def]
      have h0 : (fun i => ‖(0 : NormSum N E) i‖) = 0 := funext fun i => norm_zero (E := E i)
      rw [h0]
      exact map_zero N.toSeminorm

instance : NormedAddCommGroup (NormSum N E) := .ofCore (core N E)
instance : NormedSpace ℝ (NormSum N E) := .ofCore (core N E)

omit [∀ i, NormedSpace ℝ (E i)] in
theorem norm_coord_mul_le (x : NormSum N E) (i : Fin m) : ‖x i‖ * N.axis i ≤ ‖x‖ := by
  have h := N.abs_mul_axis_le (fun i => ‖x i‖) i
  rwa [abs_norm] at h

/-- The identity as an isomorphism with the product in the maximum norm. -/
def equivPi (N : AbsNorm m) (E : Fin m → Type) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] : NormSum N E ≃L[ℝ] (∀ i, E i) :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    (E := NormSum N E) (F := ∀ i, E i) (LinearEquiv.refl ℝ (∀ i, E i))
    (∑ i, (N.axis i)⁻¹) (∑ i, N.axis i)
    (fun x => by
      have h0 : 0 ≤ ∑ i, (N.axis i)⁻¹ :=
        Finset.sum_nonneg fun i _ => (inv_pos.mpr (N.axis_pos i)).le
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg h0 (norm_nonneg _))).mpr fun i => ?_
      have h1 : ‖(x : ∀ i, E i) i‖ ≤ (N.axis i)⁻¹ * ‖x‖ := by
        rw [le_inv_mul_iff₀ (N.axis_pos i), mul_comm]
        exact norm_coord_mul_le x i
      exact h1.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
        (f := fun i => (N.axis i)⁻¹) (fun i _ => (inv_pos.mpr (N.axis_pos i)).le)
        (Finset.mem_univ i)) (norm_nonneg _)))
    (fun x => by
      refine (N.le_sum _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm, abs_norm]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (N.axis_pos i).le)

@[simp] theorem equivPi_apply (x : NormSum N E) (i : Fin m) : equivPi N E x i = x i := rfl
@[simp] theorem equivPi_symm_apply (x : ∀ i, E i) (i : Fin m) :
    (equivPi N E).symm x i = x i := rfl

instance [∀ i, CompleteSpace (E i)] : CompleteSpace (NormSum N E) :=
  (completeSpace_congr (e := (equivPi N E).toEquiv) (equivPi N E).isUniformEmbedding).mpr
    inferInstance

/-- Coordinates after normalizing the axes. Multiply the i-th coordinate by the length of its unit vector. -/
def coordinates (N : AbsNorm m) (E : Fin m → Type) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] : SumCoordinates (NormSum N E) E where
  coord i := N.axis i • (ContinuousLinearMap.proj i).comp (equivPi N E).toContinuousLinearMap
  put i := (N.axis i)⁻¹ • (equivPi N E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ E i)
  norm_put i x := by
    have h : (fun k => ‖((equivPi N E).symm (Pi.single i x)) k‖) = Pi.single i ‖x‖ := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp
      · simp [Pi.single_eq_of_ne hk]
    change ‖(N.axis i)⁻¹ • (equivPi N E).symm (Pi.single i x)‖ = ‖x‖
    rw [norm_smul, norm_def, h, N.single, abs_norm, norm_inv,
      Real.norm_of_nonneg (N.axis_pos i).le, mul_comm ‖x‖,
      inv_mul_cancel_left₀ (N.axis_pos i).ne']
  same i x := by
    change N.axis i • ((N.axis i)⁻¹ • (Pi.single i x : ∀ i, E i)) i = x
    rw [Pi.smul_apply, Pi.single_eq_same, smul_inv_smul₀ (N.axis_pos i).ne']
  other i j h x := by
    change N.axis i • ((N.axis j)⁻¹ • (Pi.single j x : ∀ i, E i)) i = 0
    rw [Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero, smul_zero]
  expansion x := by
    have h := hasSum_fintype fun i => (equivPi N E).symm (Pi.single i (x i))
    rw [← map_sum, Finset.univ_sum_single (f := fun i => x i)] at h
    refine h.congr_fun fun i => ?_
    change (N.axis i)⁻¹ • (equivPi N E).symm (Pi.single i (N.axis i • x i)) = _
    rw [← map_smul, ← Pi.single_smul, inv_smul_smul₀ (N.axis_pos i).ne']

theorem coordinates_apply (x : NormSum N E) (i : Fin m) :
    (coordinates N E).coord i x = N.axis i • x i := rfl

/-- The space ℝᵐ with norm N. -/
abbrev Plane (N : AbsNorm m) : Type := NormSum N fun _ => ℝ

theorem norm_plane (x : Plane N) : ‖x‖ = N x := N.congr_abs fun _ => abs_norm _

theorem absoluteSum (N : AbsNorm m) (E : Fin m → Type) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] : AbsoluteSum (coordinates N E) (coordinates N fun _ => ℝ)
      (fun x i => ‖x i‖) where
  absolute x y h := by
    rw [norm_plane, norm_plane]
    refine N.congr_abs fun i => ?_
    have h1 := h i
    rw [coordinates_apply, coordinates_apply, norm_smul, norm_smul] at h1
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr (N.axis_pos i).ne') h1
  coord i x := by
    change N.axis i * ‖x i‖ = ‖N.axis i • x i‖
    rw [norm_smul, Real.norm_of_nonneg (N.axis_pos i).le]
  norm x := N.congr_abs fun i => by
    change |‖‖x i‖‖| = |‖x i‖|
    rw [norm_norm]

instance : FiniteDimensional ℝ (Plane N) :=
  inferInstanceAs (FiniteDimensional ℝ (Fin m → ℝ))

end NormSum

/-- Every strictly convex finite-dimensional space is uniformly convex. -/
theorem uniformConvexSpace_of_strictConvexSpace (G : Type) [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G] [StrictConvexSpace ℝ G] : UniformConvexSpace G := by
  refine ⟨fun ε hε => ?_⟩
  have : ProperSpace G := FiniteDimensional.proper_real G
  let S : Set (G × G) := (Metric.sphere 0 1 ×ˢ Metric.sphere 0 1) ∩ {p | ε ≤ ‖p.1 - p.2‖}
  have hS : IsCompact S := ((isCompact_sphere _ _).prod (isCompact_sphere _ _)).inter_right
    (isClosed_le continuous_const (by fun_prop))
  rcases S.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun x hx y hy hxy => ?_⟩
    exact (h.subset (show (x, y) ∈ S from ⟨⟨by simpa using hx, by simpa using hy⟩, hxy⟩)).elim
  obtain ⟨⟨x₀, y₀⟩, ⟨⟨hx, hy⟩, hxy⟩, hM⟩ :=
    hS.exists_isMaxOn h (f := fun p : G × G => ‖p.1 + p.2‖) (by fun_prop)
  rw [mem_sphere_zero_iff_norm] at hx hy
  have hne : x₀ ≠ y₀ := by
    rintro rfl
    change ε ≤ ‖x₀ - x₀‖ at hxy
    rw [sub_self, norm_zero] at hxy
    exact hε.not_ge hxy
  have hlt := norm_add_lt_of_not_sameRay ((not_sameRay_iff_of_norm_eq (hx.trans hy.symm)).mpr hne)
  rw [hx, hy] at hlt
  refine ⟨2 - ‖x₀ + y₀‖, by linarith, fun x hx y hy hxy => ?_⟩
  have h1 : ‖x + y‖ ≤ ‖x₀ + y₀‖ :=
    hM (show (x, y) ∈ S from ⟨⟨by simpa using hx, by simpa using hy⟩, hxy⟩)
  linarith

/-- Proposition 4.12, forward implication. A strictly convex absolute norm preserves NS_*. -/
theorem normalStructureStar_normSum {N : AbsNorm m} [StrictConvexSpace ℝ (NormSum.Plane N)]
    {E : Fin m → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)] {A : Set (NormSum N E)} (hw : WeaklyCompact A)
    (hc : Convex ℝ A)
    (hs : ∀ i, HasNormalStructureStar ((fun x : NormSum N E => x i) '' A)) :
    HasNormalStructureStar A := by
  have := uniformConvexSpace_of_strictConvexSpace (NormSum.Plane N)
  refine (NormSum.absoluteSum N E).normalStructureStar hw hc fun i => ?_
  have h := (hs i).smul (N.axis_pos i)
  rw [← image_smul, image_image] at h
  exact h

end Publication9.Revision20261222
