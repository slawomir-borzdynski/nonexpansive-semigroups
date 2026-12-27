module

public import Publication9.Revision20261222.CZeroTrees
public import Publication9.Revision20261222.CZeroSum

/-! Iloczyny zbiorów w sumie c₀ (Main-2026-12-22.tex, wiersze 596–597).
Jeżeli zbiory Dᵢ są słabo zwarte, a ich promienie dążą do zera, to iloczyn ∏ Dᵢ
jest słabo zwarty w sumie c₀. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical ENNReal
namespace Publication9.Revision20261222

variable {ι : Type} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- Rodzina zdominowana przez ciąg dążący do zera, jako wektor sumy c₀. -/
def cZeroMk (x : ∀ i, E i) (r : ι → ℝ) (hr : Tendsto r cofinite (𝓝 0))
    (hx : ∀ i, ‖x i‖ ≤ r i) : CZeroSum E :=
  ⟨⟨x, by
    refine memℓp_infty_iff.mpr ?_
    have h : Tendsto (fun i => ‖x i‖) cofinite (𝓝 0) :=
      squeeze_zero (fun _ => norm_nonneg _) hx hr
    have hf : {i | ¬ ‖x i‖ < 1}.Finite := mem_cofinite.mp (h.eventually (gt_mem_nhds one_pos))
    obtain ⟨M, hM⟩ := (hf.image fun i => ‖x i‖).bddAbove
    refine ⟨max M 1, ?_⟩
    rintro _ ⟨i, rfl⟩
    by_cases hi : ‖x i‖ < 1
    · exact hi.le.trans (le_max_right _ _)
    · exact (hM (mem_image_of_mem _ hi)).trans (le_max_left _ _)⟩,
    squeeze_zero (fun _ => norm_nonneg _) hx hr⟩

/-- Iloczyn zbiorów Dᵢ w sumie c₀. -/
def cZeroBox (D : ∀ i, Set (E i)) : Set (CZeroSum E) := {x | ∀ i, x.1 i ∈ D i}

theorem convex_cZeroBox {D : ∀ i, Set (E i)} (h : ∀ i, Convex ℝ (D i)) :
    Convex ℝ (cZeroBox D) :=
  fun _ hx _ hy _ _ hs ht hst i => h i (hx i) (hy i) hs ht hst

/-- Jednostajne oszacowanie ogona z wiersza 597. -/
theorem norm_sub_cut_le (x : CZeroSum E) (s : Finset ι) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i ∉ s, ‖x.1 i‖ ≤ ε) : ‖x - (cZeroCoordinates E).cut s x‖ ≤ ε := by
  refine (cZeroSum_norm_le_iff hε).mpr fun i => ?_
  rw [← cZeroCoordinates_coord, map_sub]
  by_cases hi : i ∈ s
  · rw [(cZeroCoordinates E).coord_cut_mem hi, sub_self, norm_zero]
    exact hε
  · rw [(cZeroCoordinates E).coord_cut_notMem hi, sub_zero]
    exact h i hi

theorem weaklyCompact_cZeroBox {D : ∀ i, Set (E i)} (hD : ∀ i, WeaklyCompact (D i))
    {r : ι → ℝ} (hr : Tendsto r cofinite (𝓝 0)) (hb : ∀ i, ∀ x ∈ D i, ‖x‖ ≤ r i) :
    WeaklyCompact (cZeroBox D) := by
  let K : Set (∀ i, WeakSpace ℝ (E i)) := {z | ∀ i, z i ∈ toWeakSpace ℝ (E i) '' D i}
  have hK : IsCompact K := isCompact_pi_infinite hD
  have hz (z : K) (i : ι) : (toWeakSpace ℝ (E i)).symm (z.1 i) ∈ D i := by
    obtain ⟨x, hx, he⟩ := z.2 i
    rw [← he, LinearEquiv.symm_apply_apply]
    exact hx
  let g (z : K) : CZeroSum E := cZeroMk (fun i => (toWeakSpace ℝ (E i)).symm (z.1 i)) r hr
    fun i => hb i _ (hz z i)
  have hg : Continuous fun z => toWeakSpace ℝ (CZeroSum E) (g z) := by
    refine WeakBilin.continuous_of_continuous_eval _ fun f => ?_
    have hu : TendstoUniformly (fun (s : Finset ι) (z : K) =>
        f ((cZeroCoordinates E).cut s (g z))) (fun z => f (g z)) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      have hδ : 0 < ε / (‖f‖ + 1) := div_pos hε (by positivity)
      have hf : {i | ¬ r i < ε / (‖f‖ + 1)}.Finite :=
        mem_cofinite.mp (hr.eventually (gt_mem_nhds hδ))
      filter_upwards [eventually_ge_atTop hf.toFinset] with s hs z
      rw [dist_eq_norm, ← map_sub]
      have h1 := norm_sub_cut_le (g z) s hδ.le fun i hi => by
        have h2 : r i < ε / (‖f‖ + 1) := by
          by_contra h
          exact hi (hs (hf.mem_toFinset.mpr h))
        exact (hb i _ (hz z i)).trans h2.le
      calc _ ≤ ‖f‖ * (ε / (‖f‖ + 1)) :=
            (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg f))
        _ < (‖f‖ + 1) * (ε / (‖f‖ + 1)) := mul_lt_mul_of_pos_right (lt_add_one _) hδ
        _ = ε := mul_div_cancel₀ _ (by positivity)
    refine hu.continuous (Frequently.of_forall fun s => ?_)
    have h (z : K) : f ((cZeroCoordinates E).cut s (g z)) =
        ∑ i ∈ s, (f.comp (cZeroPut i)) ((toWeakSpace ℝ (E i)).symm (z.1 i)) := by
      change f (∑ i ∈ s, _) = _
      rw [map_sum]
      rfl
    simp only [h]
    exact continuous_finsetSum _ fun i _ =>
      (WeakBilin.eval_continuous (topDualPairing ℝ (E i)).flip (f.comp (cZeroPut i))).comp
        ((continuous_apply i).comp continuous_subtype_val)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have h := isCompact_range hg
  unfold WeaklyCompact
  convert h using 1
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨fun i => toWeakSpace ℝ (E i) (x.1 i), fun i => mem_image_of_mem _ (hx i)⟩, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨g z, fun i => hz z i, rfl⟩

end Publication9.Revision20261222
