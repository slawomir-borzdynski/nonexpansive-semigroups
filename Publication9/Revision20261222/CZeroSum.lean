module

public import Publication9.Revision20261222.SumCoordinates
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-! Suma c₀ rodziny przestrzeni unormowanych i jej ogony.
Potrzebna w przykładach 4.10 i 4.11 z Main-2026-12-22.tex. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical ENNReal
namespace Publication9.Revision20261222

variable {ι : Type} (E : ι → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- Rodziny ograniczone, których normy współrzędnych dążą do zera. -/
def cZeroSubmodule : Submodule ℝ (lp E ∞) where
  carrier := {x | Tendsto (fun i => ‖x i‖) cofinite (𝓝 0)}
  zero_mem' := by
    change Tendsto (fun i => ‖(0 : E i)‖) cofinite (𝓝 0)
    simp only [norm_zero]
    exact tendsto_const_nhds
  add_mem' {x y} hx hy := by
    have h := Tendsto.add hx hy
    rw [add_zero] at h
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => norm_add_le (x i) (y i)) h
  smul_mem' a x hx := by
    have h := Tendsto.const_mul ‖a‖ hx
    rw [mul_zero] at h
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => (norm_smul a (x i)).le) h

/-- Suma c₀ z normą supremum norm współrzędnych. -/
abbrev CZeroSum := ↥(cZeroSubmodule E)

variable {E}

theorem isClosed_cZeroSubmodule : IsClosed (cZeroSubmodule E : Set (lp E ∞)) := by
  apply isClosed_of_closure_subset
  intro x hx
  change Tendsto (fun i => ‖x i‖) cofinite (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  have hy' : Tendsto (fun i => ‖y i‖) cofinite (𝓝 0) := hy
  filter_upwards [hy'.eventually (gt_mem_nhds (half_pos hε))] with i hi
  rw [dist_zero_right, norm_norm]
  have hc : ‖x i - y i‖ ≤ ‖x - y‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) i
  rw [dist_eq_norm] at hd
  have ht := norm_le_norm_add_norm_sub' (x i) (y i)
  linarith

instance [∀ i, CompleteSpace (E i)] : CompleteSpace (CZeroSum E) :=
  isClosed_cZeroSubmodule.completeSpace_coe

theorem cZeroSum_norm_coord_le (x : CZeroSum E) (i : ι) : ‖x.1 i‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 i

theorem cZeroSum_norm_le_iff {x : CZeroSum E} {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ ∀ i, ‖x.1 i‖ ≤ r :=
  ⟨fun h i => (cZeroSum_norm_coord_le x i).trans h, lp.norm_le_of_forall_le hr⟩

def cZeroPut (i : ι) : E i →L[ℝ] CZeroSum E :=
  (lp.singleContinuousLinearMap (𝕜 := ℝ) (p := ∞) (E := E) i).codRestrict (cZeroSubmodule E) (by
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [(finite_singleton i).compl_mem_cofinite] with j hj
    exact (norm_eq_zero.mpr (lp.single_apply_ne ∞ i x hj)).symm)

theorem cZeroPut_same (i : ι) (x : E i) : (cZeroPut i x).1 i = x :=
  lp.single_apply_self ∞ i x

theorem cZeroPut_other {i j : ι} (h : j ≠ i) (x : E i) : (cZeroPut i x).1 j = 0 :=
  lp.single_apply_ne ∞ i x h

theorem norm_cZeroPut (i : ι) (x : E i) : ‖cZeroPut i x‖ = ‖x‖ :=
  lp.norm_single (p := ∞) ENNReal.zero_lt_top i x

theorem cZeroSum_expansion (x : CZeroSum E) : HasSum (fun i => cZeroPut i (x.1 i)) x := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hx : Tendsto (fun i => ‖x.1 i‖) cofinite (𝓝 0) := x.2
  have hf : {i | ¬ ‖x.1 i‖ < ε / 2}.Finite :=
    mem_cofinite.mp (hx.eventually (gt_mem_nhds (half_pos hε)))
  filter_upwards [eventually_ge_atTop hf.toFinset] with s hs
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (cZeroSum_norm_le_iff (half_pos hε).le).mpr
  intro i
  let e : CZeroSum E →L[ℝ] E i :=
    (lp.evalCLM (𝕜 := ℝ) (E := E) (p := ∞) i).comp (cZeroSubmodule E).subtypeL
  change ‖e (∑ j ∈ s, cZeroPut j (x.1 j) - x)‖ ≤ ε / 2
  rw [map_sub, map_sum]
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single_of_mem i hi fun j _ hj => cZeroPut_other hj.symm _]
    change ‖(cZeroPut i (x.1 i)).1 i - x.1 i‖ ≤ ε / 2
    rw [cZeroPut_same, sub_self, norm_zero]
    exact (half_pos hε).le
  · rw [Finset.sum_eq_zero fun j hj => cZeroPut_other (fun h : i = j => hi (h.symm ▸ hj)) _, zero_sub, norm_neg]
    by_contra h
    exact hi (hs (hf.mem_toFinset.mpr fun hlt => h hlt.le))

/-- Współrzędne, włożenia i rozwinięcie wektora z sumy c₀. -/
def cZeroCoordinates (E : ι → Type) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] : SumCoordinates (CZeroSum E) E where
  coord i := (lp.evalCLM (𝕜 := ℝ) (E := E) (p := ∞) i).comp (cZeroSubmodule E).subtypeL
  put := cZeroPut
  norm_put := norm_cZeroPut
  same := cZeroPut_same
  other _ _ h x := cZeroPut_other h x
  expansion := cZeroSum_expansion

theorem cZeroCoordinates_coord (i : ι) (x : CZeroSum E) :
    (cZeroCoordinates E).coord i x = x.1 i := rfl

theorem norm_cZero_cut_le (s : Finset ι) (x : CZeroSum E) :
    ‖(cZeroCoordinates E).cut s x‖ ≤ ‖x‖ := by
  apply (cZeroSum_norm_le_iff (norm_nonneg x)).mpr
  intro i
  rw [← cZeroCoordinates_coord]
  by_cases hi : i ∈ s
  · rw [(cZeroCoordinates E).coord_cut_mem hi]
    exact cZeroSum_norm_coord_le x i
  · rw [(cZeroCoordinates E).coord_cut_notMem hi, norm_zero]
    exact norm_nonneg x

/-- Wektory znikające na współrzędnych z J. -/
def cZeroVanish (E : ι → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (J : Set ι) : Submodule ℝ (CZeroSum E) where
  carrier := {x | ∀ i ∈ J, x.1 i = 0}
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy i hi := by
    change x.1 i + y.1 i = 0
    rw [hx i hi, hy i hi, add_zero]
  smul_mem' a x hx i hi := by
    change a • x.1 i = 0
    rw [hx i hi, smul_zero]

theorem isClosed_cZeroVanish (J : Set ι) : IsClosed (cZeroVanish E J : Set (CZeroSum E)) := by
  have h : (cZeroVanish E J : Set (CZeroSum E)) =
      ⋂ i ∈ J, {x | (cZeroCoordinates E).coord i x = 0} := by
    ext x
    simp only [mem_iInter]
    rfl
  rw [h]
  exact isClosed_biInter fun i _ =>
    isClosed_eq ((cZeroCoordinates E).coord i).continuous continuous_const

theorem cut_mem_cZeroVanish {J : Set ι} {x : CZeroSum E} (hx : x ∈ cZeroVanish E J)
    (s : Finset ι) : (cZeroCoordinates E).cut s x ∈ cZeroVanish E J := by
  intro i hi
  rw [← cZeroCoordinates_coord]
  by_cases his : i ∈ s
  · rw [(cZeroCoordinates E).coord_cut_mem his]
    exact hx i hi
  · exact (cZeroCoordinates E).coord_cut_notMem his x

theorem cZeroPut_mem_cZeroVanish {J : Set ι} {i : ι} (hi : i ∉ J) (x : E i) :
    cZeroPut i x ∈ cZeroVanish E J :=
  fun j hj => cZeroPut_other (fun h : j = i => hi (h ▸ hj)) x

/-- Wektor zerowy na współrzędnej i oraz wektor z tej współrzędnej mają rozłączne nośniki. -/
theorem cZeroSum_norm_add_put_le {x : CZeroSum E} {i : ι} (hx : x.1 i = 0) (w : E i)
    {r : ℝ} (hxr : ‖x‖ ≤ r) (hw : ‖w‖ ≤ r) : ‖x + cZeroPut i w‖ ≤ r := by
  apply (cZeroSum_norm_le_iff ((norm_nonneg x).trans hxr)).mpr
  intro j
  change ‖x.1 j + (cZeroPut i w).1 j‖ ≤ r
  by_cases hj : j = i
  · subst j
    rw [hx, zero_add, cZeroPut_same]
    exact hw
  · rw [cZeroPut_other hj, add_zero]
    exact (cZeroSum_norm_coord_le x j).trans hxr

end Publication9.Revision20261222
