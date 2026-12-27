module

public import Publication9.Revision20261222.ConversePoints

/-! Zbiór A z kierunku odwrotnego propozycji 4.12 (Main-2026-12-27.tex, wiersze 631–642
i 653–664): słaba zwartość, wypukłość, diametralność wszystkich punktów i brak (*) dla V(A). -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty BoundedContinuousFunction Pointwise
namespace Publication9.Revision20261222

/-- Wspólne supremum odległości równe r oznacza, że każdy punkt jest diametralny. -/
theorem isDiametral_of_isLUB {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : Set X}
    {r : ℝ} (h : ∀ x ∈ A, IsLUB (dist x '' A) r) {x : X} (hx : x ∈ A) : IsDiametral A x := by
  have h1 (y : X) (hy : y ∈ A) (z : X) (hz : z ∈ A) : dist y z ≤ r :=
    (h y hy).1 (mem_image_of_mem _ hz)
  have h0 : 0 ≤ r := dist_self x ▸ h1 x hx x hx
  have hd : Metric.diam A = r := by
    refine le_antisymm (Metric.diam_le_of_forall_dist_le h0 h1) ((h x hx).2 ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact Metric.dist_le_diam_of_mem (Metric.isBounded_iff.mpr ⟨r, h1⟩) hx hy
  exact ⟨hx, hd ▸ h x hx⟩

namespace AbsoluteConverse

variable {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] {τ : L →L[ℝ] ℝ} {K : Set L}
    {m : ℕ} {N : AbsNorm m} {a b : Fin m → ℝ}

/-- Zbiór A: ten sam punkt w ∈ K we wszystkich współrzędnych i niezależne y₁, …, y_m ∈ H. -/
def carrier (N : AbsNorm m) (τ : L →L[ℝ] ℝ) (K : Set L) (a b : Fin m → ℝ) :
    Set (NormSum N fun _ => Factor L) :=
  {x | ∃ w ∈ K, ∃ y : Fin m → C₀(ℕ, ℝ), (∀ i, y i ∈ exampleHZero) ∧
    ∀ i, x i = point τ (a i) (b i) w (y i)}

theorem convex_carrier (hK : ConeBase τ K) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, 0 ≤ a i + b i) :
    Convex ℝ (carrier N τ K a b) := by
  rintro x ⟨w, hw, y, hy, hx⟩ x' ⟨w', hw', y', hy', hx'⟩ s t hs ht hst
  choose z hz he using fun i =>
    exists_point_combo hK (h0 i) (h1 i) hw hw' (hy i) (hy' i) hs ht hst
  refine ⟨_, hK.convex hw hw' hs ht hst, z, hz, fun i => ?_⟩
  change s • x i + t • x' i = _
  rw [hx, hx', he]

/-- Włożenie i-tego składnika. -/
def place (N : AbsNorm m) (L : Type) [NormedAddCommGroup L] [NormedSpace ℝ L] (i : Fin m) :
    Factor L →L[ℝ] NormSum N fun _ : Fin m => Factor L :=
  (NormSum.equivPi N _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin m => Factor L) i)

theorem sum_place (x : NormSum N fun _ : Fin m => Factor L) : ∑ i, place N L i (x i) = x := by
  change ∑ i, (NormSum.equivPi N _).symm (Pi.single i (x i)) = x
  rw [← map_sum, Finset.univ_sum_single (f := fun i => x i)]
  rfl

theorem point_eq (a b : ℝ) (w : L) (y : C₀(ℕ, ℝ)) :
    point τ a b w y = (b⁻ * τ w) • inl L 1 +
      (a - 2 * (b⁻ * τ w)) • (inl L).comp cZeroIncl.toContinuousLinearMap y +
      (b⁺ • inr L) w := by
  rw [point, pair_eq, level, map_add, map_smul, map_smul, map_smul]
  rfl

/-- Zbiór A jest słabo zwarty jako słabo ciągły obraz K × Hᵐ (wiersz 641). -/
theorem weaklyCompact_carrier (hK : ConeBase τ K) : WeaklyCompact (carrier N τ K a b) := by
  let V := NormSum N fun _ : Fin m => Factor L
  let τ' : WeakSpace ℝ L → ℝ := fun w => τ ((toWeakSpace ℝ L).symm w)
  have hτ : Continuous τ' := WeakBilin.eval_continuous (topDualPairing ℝ L).flip τ
  let Φ : WeakSpace ℝ L × (Fin m → WeakSpace ℝ C₀(ℕ, ℝ)) → WeakSpace ℝ V := fun p =>
    ∑ i, (((b i)⁻ * τ' p.1) • toWeakSpace ℝ V (place N L i (inl L 1)) +
      (a i - 2 * ((b i)⁻ * τ' p.1)) • WeakSpace.map ((place N L i).comp
        ((inl L).comp cZeroIncl.toContinuousLinearMap)) (p.2 i) +
      WeakSpace.map ((place N L i).comp ((b i)⁺ • inr L)) p.1)
  have hΦ : Continuous Φ := by
    refine continuous_finsetSum _ fun i _ => ?_
    have h1 : Continuous fun p : WeakSpace ℝ L × (Fin m → WeakSpace ℝ C₀(ℕ, ℝ)) =>
        (b i)⁻ * τ' p.1 := continuous_const.mul (hτ.comp continuous_fst)
    refine (Continuous.add ?_ ?_).add ((WeakSpace.map _).continuous.comp continuous_fst)
    · exact h1.smul continuous_const
    · exact (continuous_const.sub (continuous_const.mul h1)).smul
        ((WeakSpace.map _).continuous.comp ((continuous_apply i).comp continuous_snd))
  have hw : IsCompact (toWeakSpace ℝ L '' K) :=
    hK.compact.image (toWeakSpaceCLM ℝ L).continuous
  have hc : IsCompact ((toWeakSpace ℝ L '' K) ×ˢ
      (univ.pi fun _ : Fin m => toWeakSpace ℝ C₀(ℕ, ℝ) '' exampleHZero)) :=
    hw.prod (isCompact_univ_pi fun _ => weaklyCompact_exampleHZero)
  have he (w : L) (y : Fin m → C₀(ℕ, ℝ)) (x : V)
      (hx : ∀ i, x i = point τ (a i) (b i) w (y i)) :
      Φ (toWeakSpace ℝ L w, fun i => toWeakSpace ℝ _ (y i)) = toWeakSpace ℝ V x := by
    have h1 : x = ∑ i, (((b i)⁻ * τ w) • place N L i (inl L 1) +
        (a i - 2 * ((b i)⁻ * τ w)) • place N L i
          ((inl L).comp cZeroIncl.toContinuousLinearMap (y i)) +
        place N L i (((b i)⁺ • inr L) w)) := by
      conv_lhs => rw [← sum_place x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hx, point_eq, map_add, map_add, map_smul, map_smul]
    exact congrArg (toWeakSpace ℝ V) h1.symm
  have hi : toWeakSpace ℝ V '' carrier N τ K a b = Φ '' ((toWeakSpace ℝ L '' K) ×ˢ
      (univ.pi fun _ : Fin m => toWeakSpace ℝ C₀(ℕ, ℝ) '' exampleHZero)) := by
    apply Subset.antisymm
    · rintro _ ⟨x, ⟨w, hw, y, hy, hx⟩, rfl⟩
      exact ⟨_, ⟨mem_image_of_mem _ hw, fun i _ => mem_image_of_mem _ (hy i)⟩, he w y x hx⟩
    · rintro _ ⟨⟨_, y'⟩, ⟨⟨w, hw, rfl⟩, hy'⟩, rfl⟩
      choose y hy hy2 using fun i => hy' i (mem_univ i)
      let x : V := fun i => point τ (a i) (b i) w (y i)
      refine ⟨x, ⟨w, hw, y, hy, fun _ => rfl⟩, ?_⟩
      rw [← he w y x fun _ => rfl]
      exact congrArg Φ (Prod.ext rfl (funext hy2))
  unfold WeaklyCompact
  rw [hi]
  exact hc.image hΦ

/-- Każda odległość punktów A wynosi co najwyżej 1 (wiersze 653–656). -/
theorem dist_carrier_le (hK : ConeBase τ K)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, (∀ i, 0 ≤ a i + s * b i) ∧ N (fun i => a i + s * b i) = 1)
    {x x' : NormSum N fun _ => Factor L} (hx : x ∈ carrier N τ K a b)
    (hx' : x' ∈ carrier N τ K a b) : dist x x' ≤ 1 := by
  obtain ⟨w, hw, y, hy, hx⟩ := hx
  obtain ⟨w', hw', y', hy', hx'⟩ := hx'
  have ht : 0 ≤ τ w := hK.norm_eq w hw ▸ norm_nonneg w
  have ht' : 0 ≤ τ w' := hK.norm_eq w' hw' ▸ norm_nonneg w'
  have h5 := hK.le_half w hw
  have h6 := hK.le_half w' hw'
  obtain ⟨h1, h2⟩ := hs (τ w + τ w') ⟨by positivity, by linarith⟩
  rw [dist_eq_norm, ← h2, NormSum.norm_def]
  refine N.mono fun i => ?_
  rw [abs_norm, abs_of_nonneg (h1 i)]
  have h3 := norm_point_sub_le hK (by simpa using (hs 0 (by simp)).1 i)
    (by simpa using (hs 1 (by simp)).1 i) hw hw' (hy i) (hy' i)
  change ‖x i - x' i‖ ≤ _
  rw [hx, hx', mul_comm _ (b i)]
  exact h3

/-- Każdy punkt A jest diametralny, diam A = 1 (wiersze 653–659). -/
theorem isDiametral_carrier (hK : ConeBase τ K)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, (∀ i, 0 ≤ a i + s * b i) ∧ N (fun i => a i + s * b i) = 1)
    {x : NormSum N fun _ => Factor L} (hx : x ∈ carrier N τ K a b) :
    IsDiametral (carrier N τ K a b) x := by
  refine isDiametral_of_isLUB (r := 1) (fun x hx => ⟨?_, fun c hc => ?_⟩) hx
  · rintro _ ⟨x', hx', rfl⟩
    exact dist_carrier_le hK hs hx hx'
  obtain ⟨w, hw, y, hy, hx⟩ := hx
  have ht : 0 ≤ τ w := hK.norm_eq w hw ▸ norm_nonneg w
  obtain ⟨h1, h2⟩ := hs (τ w) ⟨ht, by linarith [hK.le_half w hw]⟩
  have h0 (i : Fin m) : 0 ≤ a i := by simpa using (hs 0 (by simp)).1 i
  let δ : ℕ → ℝ := fun n => ∑ i, |a i * y i n| * N.axis i
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h3 : Tendsto δ atTop (𝓝 (∑ i, |a i * 0| * N.axis i)) :=
      tendsto_finsetSum _ fun i _ => ((cZero_tendsto (y i)).const_mul (a i)).abs.mul_const _
    simpa using h3
  have h3 (n : ℕ) : 1 ≤ c + δ n := by
    let x' : NormSum N fun _ : Fin m => Factor L :=
      fun i => point τ (a i) (b i) 0 (cZeroUnit n)
    have hx' : x' ∈ carrier N τ K a b :=
      ⟨0, hK.zero_mem, fun _ => cZeroUnit n, fun _ => mem_nullSimplex_self _ n, fun _ => rfl⟩
    have h4 : ‖x - x'‖ ≤ c := by
      rw [← dist_eq_norm]
      exact hc (mem_image_of_mem _ hx')
    calc (1 : ℝ) = N (fun i => a i + τ w * b i) := h2.symm
      _ ≤ N ((fun i => ‖(x - x') i‖) + fun i => a i * y i n) := by
          refine N.mono fun i => ?_
          rw [abs_of_nonneg (h1 i)]
          refine le_trans ?_ (le_abs_self _)
          change _ ≤ ‖x i - x' i‖ + a i * y i n
          rw [hx]
          exact le_norm_point_sub hK hw (hy i) n
      _ ≤ ‖x - x'‖ + N (fun i => a i * y i n) := N.add_le _ _
      _ ≤ c + δ n := add_le_add h4 (N.le_sum _)
  have h4 := ge_of_tendsto (tendsto_const_nhds.add hδ) (Eventually.of_forall h3)
  simpa using h4

theorem zero_mem_carrier (hK : ConeBase τ K) : 0 ∈ carrier N τ K a b := by
  refine ⟨0, hK.zero_mem, fun _ => 0, fun _ => zero_mem_nullSimplex _, fun i => ?_⟩
  change (0 : Factor L) = pair _ _
  have h : level (a i) (b i)⁻ (τ 0) 0 = 0 := by simp [level]
  rw [h, smul_zero]
  rfl

/-- Odwzorowanie w ↦ x dla y₁ = ⋯ = y_m = 0 (wiersz 661). -/
def lift (N : AbsNorm m) (τ : L →L[ℝ] ℝ) (b : Fin m → ℝ) :
    L →L[ℝ] NormSum N fun _ : Fin m => Factor L :=
  ∑ i, (place N L i).comp ((b i)⁻ • τ.smulRight (inl L 1) + (b i)⁺ • inr L)

theorem lift_apply (w : L) (i : Fin m) : lift N τ b w i = point τ (a i) (b i) w 0 := by
  let x : NormSum N fun _ : Fin m => Factor L := fun i => point τ (a i) (b i) w 0
  suffices h : lift N τ b w = x from congrFun h i
  rw [← sum_place x, lift, sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change place N L k ((b k)⁻ • τ w • inl L 1 + (b k)⁺ • inr L w) = place N L k (point _ _ _ _ _)
  rw [point_eq]
  simp [smul_smul]

/-- V(A) zawiera izomorficzną kopię L, więc nie spełnia (*) (wiersze 661–664). -/
theorem not_hasStar_differenceSpan_carrier (hK : ConeBase τ K) (hL : ¬ HasStar L) {j : Fin m}
    (hj : 0 < b j) : ¬ HasStar (differenceSpan (carrier N τ K a b)) := by
  intro h
  have hm : (differenceSpan (carrier N τ K a b)).comap (lift N τ b).toLinearMap = ⊤ := by
    refine top_le_iff.mp (hK.dense.ge.trans ?_)
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun w hw => ?_)
      ((isClosed_differenceSpan _).preimage (lift N τ b).continuous)
    have h1 : lift N τ b w ∈ carrier N τ K a b :=
      ⟨w, hw, fun _ => 0, fun _ => zero_mem_nullSimplex _, fun i => lift_apply w i⟩
    have h2 := sub_mem_differenceSpan h1 (zero_mem_carrier (N := N) (a := a) (b := b) hK)
    rwa [sub_zero] at h2
  let J : L →L[ℝ] differenceSpan (carrier N τ K a b) :=
    (lift N τ b).codRestrict _ (Submodule.eq_top_iff'.mp hm)
  have hp : 0 < b j * N.axis j := mul_pos hj (N.axis_pos j)
  refine hL (hasStar_of_bounded_below h J (c := (b j * N.axis j)⁻¹) (inv_pos.mpr hp)
    fun w => ?_)
  rw [le_inv_mul_iff₀ hp]
  change _ ≤ ‖lift N τ b w‖
  have h1 := NormSum.norm_coord_mul_le (lift N τ b w) j
  rw [lift_apply (a := a)] at h1
  refine le_trans ?_ h1
  change _ ≤ ‖pair _ _‖ * _
  rw [norm_pair, norm_smul, posPart_of_nonneg hj.le, Real.norm_of_nonneg hj.le]
  nlinarith [mul_nonneg (norm_nonneg (level (a j) (b j)⁻ (τ w) 0)) (N.axis_pos j).le]

end AbsoluteConverse

end Publication9.Revision20261222
