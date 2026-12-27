module

public import Publication9.Revision20261222.AUSTrees
public import Publication9.Revision20261222.CZeroSum
public import Publication9.Revision20261222.NullSimplex

/-! Sumy c₀ przestrzeni z własnością Schura (Main-2026-12-27.tex, wiersze 517–524).
Takie sumy spełniają (*), podobnie jak przestrzenie izomorficzne z ich podprzestrzeniami. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical ENNReal
namespace Publication9.Revision20261222

/-- Własność Schura: każdy ciąg słabo zbieżny do zera dąży do zera w normie. -/
def HasSchur (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ u : ℕ → E, WeakTendsto u atTop 0 → Tendsto u atTop (𝓝 0)

section Step
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem weakTendsto_clm {ι : Type} {l : Filter ι} {u : ι → X} {x : X} (h : WeakTendsto u l x)
    (L : X →L[ℝ] Y) : WeakTendsto (fun i => L (u i)) l (L x) :=
  weakTendsto_of_dual fun f => weakTendsto_dual h (f.comp L)

theorem hasSchur_finiteDimensional [FiniteDimensional ℝ X] : HasSchur X :=
  fun _ hu => tendsto_of_weakTendsto_finite hu

theorem HasSchur.of_bounded_below (h : HasSchur X) (J : Y →L[ℝ] X) {c : ℝ}
    (hJ : ∀ y, ‖y‖ ≤ c * ‖J y‖) : HasSchur Y := by
  intro u hu
  have h1 := h _ (by simpa only [map_zero] using weakTendsto_clm hu J)
  have h2 := h1.norm.const_mul c
  rw [norm_zero, mul_zero] at h2
  exact squeeze_zero_norm (fun k => hJ (u k)) h2

/-- Wybór gałęzi dla funkcji Φ(x) = max{1/n, ‖x‖} z wiersza 523, po przeskalowaniu przez n. -/
theorem IsTree.norm_branch {D : Set X} {n : ℕ} {v : List ℕ → X}
    (ht : IsTree D (1 / (n : ℝ)) n v) (hn : 0 < n) {η : ℝ}
    (h : ∀ (x : X) (u : ℕ → X), WeakTendsto u atTop 0 → (∀ k, ‖u k‖ ≤ 1) →
      ∃ k, ‖x + u k‖ ≤ max ‖x‖ 1 + η) (hη : 0 ≤ η) (m : ℕ) (hm : m ≤ n) :
    ∃ τ : List ℕ, τ.length = m ∧ ‖(n : ℝ) • (v τ - v [])‖ ≤ 1 + (m : ℝ) * η := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  induction m with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    simp only [sub_self, smul_zero, norm_zero, Nat.cast_zero, zero_mul, add_zero, zero_le_one]
  | succ m ih =>
    obtain ⟨τ, hτ, hbound⟩ := ih (Nat.le_of_succ_le hm)
    have hlt : τ.length < n := hτ.symm ▸ (show m < n from hm)
    let u (j : ℕ) := (n : ℝ) • (v (τ ++ [j]) - v τ)
    have hw : WeakTendsto u atTop 0 := by
      have hw' := ((ht.weak τ hlt).sub_const (toWeakSpace ℝ X (v τ))).const_smul (n : ℝ)
      unfold WeakTendsto
      simpa only [u, map_smul, map_sub, sub_self, smul_zero, map_zero] using hw'
    have hb (j : ℕ) : ‖u j‖ ≤ 1 := by
      unfold u
      rw [norm_smul, Real.norm_of_nonneg hn'.le]
      exact (mul_le_mul_of_nonneg_left (ht.step τ hlt j) hn'.le).trans_eq
        (mul_one_div_cancel hn'.ne')
    obtain ⟨j, hj⟩ := h ((n : ℝ) • (v τ - v [])) u hw hb
    refine ⟨τ ++ [j], by simp [hτ], ?_⟩
    unfold u at hj
    rw [← smul_add, show v τ - v [] + (v (τ ++ [j]) - v τ) = v (τ ++ [j]) - v [] by abel] at hj
    refine hj.trans ?_
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact add_le_add_left (max_le hbound (le_add_of_nonneg_right (by positivity))) η

/-- Jeżeli mały słabo zerowy krok powiększa max{‖x‖, 1} dowolnie mało, to zachodzi (*).
Przekrojem jest cały zbiór D. -/
theorem hasStar_of_norm_step
    (h : ∀ η : ℝ, 0 < η → ∀ (x : X) (u : ℕ → X), WeakTendsto u atTop 0 → (∀ k, ‖u k‖ ≤ 1) →
      ∃ k, ‖x + u k‖ ≤ max ‖x‖ 1 + η) : HasStar X := by
  intro D hn _ ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ε / 2))
  have hpos : 0 < (N : ℝ) := lt_trans (by positivity) hN
  have hnN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hpos.ne')
  refine ⟨D, ⟨hn, 0, -1, ?_⟩, N, hnN, ?_⟩
  · ext x
    simp
  intro n hn' v ht
  have hnn : 0 < n := hnN.trans hn'
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnn
  have hbig := (div_lt_iff₀ (half_pos hε)).mp
    (hN.trans_le (show (N : ℝ) ≤ n by exact_mod_cast hn'))
  obtain ⟨τ, hτ, hb⟩ := ht.norm_branch hnn (h (ε / 2) (half_pos hε)) (half_pos hε).le n le_rfl
  refine ⟨τ, hτ, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg hnR.le] at hb
  apply (mul_lt_mul_iff_right₀ hnR).mp
  linarith

end Step

section Sum
variable {ι : Type} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- Nierówność z wiersza 521 z dowolnie małym błędem. Poza skończonym zbiorem współrzędnych
x jest małe, a na tym zbiorze współrzędne u_k dążą do zera w normie. -/
theorem cZeroSum_eventually_norm_add_le (hs : ∀ i, HasSchur (E i)) (x : CZeroSum E)
    {u : ℕ → CZeroSum E} (hu : WeakTendsto u atTop 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ‖x + u k‖ ≤ max ‖x‖ ‖u k‖ + η := by
  have hx : Tendsto (fun i => ‖x.1 i‖) cofinite (𝓝 0) := x.2
  have hf : {i | ¬ ‖x.1 i‖ < η}.Finite := mem_cofinite.mp (hx.eventually (gt_mem_nhds hη))
  have hc : ∀ᶠ k in atTop, ∀ i ∈ {i | ¬ ‖x.1 i‖ < η}, ‖(u k).1 i‖ < η := by
    refine (eventually_all_finite hf).mpr fun i _ => ?_
    have h := hs i _ (by
      simpa only [map_zero] using weakTendsto_clm hu ((cZeroCoordinates E).coord i))
    have h' := h.norm
    rw [norm_zero] at h'
    exact h'.eventually (gt_mem_nhds hη)
  filter_upwards [hc] with k hk
  refine (cZeroSum_norm_le_iff (add_nonneg ((norm_nonneg x).trans (le_max_left _ _)) hη.le)).mpr
    fun i => ?_
  refine (norm_add_le (x.1 i) ((u k).1 i)).trans ?_
  by_cases hi : ‖x.1 i‖ < η
  · rw [add_comm]
    exact add_le_add ((cZeroSum_norm_coord_le (u k) i).trans (le_max_right _ _)) hi.le
  · exact add_le_add ((cZeroSum_norm_coord_le x i).trans (le_max_left _ _)) (hk i hi).le

/-- Nierówność z wiersza 521: limsup ‖x + u_k‖ ≤ max{‖x‖, limsup ‖u_k‖}. -/
theorem cZeroSum_limsup_norm_add_le (hs : ∀ i, HasSchur (E i)) (x : CZeroSum E)
    {u : ℕ → CZeroSum E} (hu : WeakTendsto u atTop 0) :
    limsup (fun k => ‖x + u k‖) atTop ≤ max ‖x‖ (limsup (fun k => ‖u k‖) atTop) := by
  obtain ⟨M, _, hM⟩ := exists_norm_le_of_weakNull hu
  have hb : IsBoundedUnder (· ≤ ·) atTop fun k => ‖u k‖ :=
    isBoundedUnder_of ⟨M, hM⟩
  have hc : IsCoboundedUnder (· ≤ ·) atTop fun k => ‖x + u k‖ :=
    (isBoundedUnder_of (r := (· ≥ ·)) ⟨0, fun k => norm_nonneg (x + u k)⟩).isCoboundedUnder_le
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine limsup_le_of_le hc ?_
  filter_upwards [cZeroSum_eventually_norm_add_le hs x hu (half_pos hε),
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (half_pos hε)) hb] with k h1 h2
  refine h1.trans ?_
  have h3 : max ‖x‖ ‖u k‖ ≤ max ‖x‖ (limsup (fun k => ‖u k‖) atTop) + ε / 2 :=
    max_le ((le_max_left _ _).trans (le_add_of_nonneg_right (half_pos hε).le))
      (h2.le.trans (add_le_add_left (le_max_right _ _) _))
  linarith

/-- Wiersze 517–523: c₀-suma dowolnej rodziny przestrzeni z własnością Schura spełnia (*). -/
theorem hasStar_cZeroSum_of_schur (hs : ∀ i, HasSchur (E i)) : HasStar (CZeroSum E) := by
  refine hasStar_of_norm_step fun η hη x u hu hb => ?_
  obtain ⟨k, hk⟩ := (cZeroSum_eventually_norm_add_le hs x hu hη).exists
  exact ⟨k, hk.trans (add_le_add_left (max_le_max le_rfl (hb k)) η)⟩

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Wiersz 524, pierwsza teza: przestrzeń izomorficzna z podprzestrzenią takiej sumy. -/
theorem hasStar_of_bounded_below_cZeroSum (hs : ∀ i, HasSchur (E i)) (J : Y →L[ℝ] CZeroSum E)
    {c : ℝ} (hc : 0 < c) (hJ : ∀ y, ‖y‖ ≤ c * ‖J y‖) : HasStar Y :=
  hasStar_of_bounded_below (hasStar_cZeroSum_of_schur hs) J hc hJ

/-- Wiersz 524, druga teza: retrakcja dla każdej półgrupy lewostronnie odwracalnej. -/
theorem rf0InvLR_of_bounded_below_cZeroSum [CompleteSpace Y] (hs : ∀ i, HasSchur (E i))
    (J : Y →L[ℝ] CZeroSum E) {c : ℝ} (hc : 0 < c) (hJ : ∀ y, ‖y‖ ≤ c * ‖J y‖)
    {D : Set Y} (hn : D.Nonempty) (hw : WeaklyCompact D) (hcv : Convex ℝ D) : HasRF0InvLR D :=
  rf0InvLR_of_hasStar hn hw hcv (hasStar_of_bounded_below_cZeroSum hs J hc hJ)

end Sum

end Publication9.Revision20261222
