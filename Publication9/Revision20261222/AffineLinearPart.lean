module

public import Publication9.Revision20261222.FactorProfile
public import Publication9.Revision20261222.StarProjection

/-! Część liniowa odwzorowania afinicznego na zbiorze wypukłym
(Main-2026-12-22.tex, wiersze 575–577 w przykładzie 4.11). -/

@[expose] public section
noncomputable section
open Set
open scoped Classical Pointwise
namespace Publication9.Revision20261222

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : Set Y} {B : Set Y} {L : Y → X}

/-- Każdy wektor z otoczki liniowej różnic zbioru wypukłego jest wielokrotnością
jednej różnicy (wiersz 576). -/
theorem exists_smul_sub_of_mem_span (hc : Convex ℝ D) (hn : D.Nonempty) {z : Y}
    (hz : z ∈ Submodule.span ℝ (D - D)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ x ∈ D, ∃ y ∈ D, z = c • (x - y) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    exact ⟨1, zero_le_one, x, hx, y, hy, (one_smul _ _).symm⟩
  | zero =>
    obtain ⟨x, hx⟩ := hn
    exact ⟨0, le_rfl, x, hx, x, hx, by simp⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨c, hc0, x, hx, y, hy, rfl⟩ := h₁
    obtain ⟨d, hd0, u, hu, v, hv, rfl⟩ := h₂
    rcases (add_nonneg hc0 hd0).eq_or_lt with h | h
    · have h1 : c = 0 := by linarith
      have h2 : d = 0 := by linarith
      exact ⟨0, le_rfl, x, hx, x, hx, by simp [h1, h2]⟩
    · have hs : c / (c + d) + d / (c + d) = 1 := by rw [← add_div, div_self h.ne']
      have ha := div_nonneg hc0 h.le
      have hb := div_nonneg hd0 h.le
      refine ⟨c + d, h.le, _, hc hx hu ha hb hs, _, hc hy hv ha hb hs, ?_⟩
      have h1 : (c + d) * (c / (c + d)) = c := by field_simp
      have h2 : (c + d) * (d / (c + d)) = d := by field_simp
      simp only [smul_sub, smul_add, smul_smul, h1, h2]
      abel
  | smul a _ _ h =>
    obtain ⟨c, hc0, x, hx, y, hy, rfl⟩ := h
    rcases le_total 0 a with ha | ha
    · exact ⟨a * c, mul_nonneg ha hc0, x, hx, y, hy, smul_smul _ _ _⟩
    · refine ⟨-a * c, mul_nonneg (neg_nonneg.mpr ha) hc0, y, hy, x, hx, ?_⟩
      rw [smul_smul, ← neg_sub x y, smul_neg, neg_mul, neg_smul, neg_neg]

/-- Część liniowa odwzorowania afinicznego i nierozszerzającego na zbiorze wypukłym D
jest określona na V(D) i ma normę co najwyżej jeden. -/
theorem exists_linearPart [CompleteSpace X] [CompleteSpace Y] (hc : Convex ℝ D)
    (hn : D.Nonempty) (hL : LipschitzOnWith 1 L D) (ha : IsAffineOn D L) :
    ∃ A : differenceSpan D →L[ℝ] X, ‖A‖ ≤ 1 ∧
      ∀ x (hx : x ∈ D) y (hy : y ∈ D), A ⟨x - y, sub_mem_differenceSpan hx hy⟩ = L x - L y := by
  let S : Set (Y × X) := (fun x => (x, L x)) '' D
  have hS : Convex ℝ S := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
    exact ⟨s • x + t • y, hc hx hy hs ht hst, Prod.ext rfl (ha x hx y hy s t hs ht hst)⟩
  let G : Submodule ℝ (Y × X) := (Submodule.span ℝ (S - S)).topologicalClosure
  have hG : ∀ z ∈ G, ‖z.2‖ ≤ ‖z.1‖ := by
    intro z hz
    refine closure_minimal (s := (Submodule.span ℝ (S - S) : Set (Y × X)))
      (t := {z | ‖z.2‖ ≤ ‖z.1‖}) (fun w hw => ?_)
      (isClosed_le continuous_snd.norm continuous_fst.norm) hz
    obtain ⟨c, _, _, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩ :=
      exists_smul_sub_of_mem_span hS (hn.image _) hw
    change ‖c • (L x - L y)‖ ≤ ‖c • (x - y)‖
    rw [norm_smul, norm_smul]
    have h := hL.dist_le_mul x hx y hy
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h
    exact mul_le_mul_of_nonneg_left h (norm_nonneg c)
  have hGc : IsClosed (G : Set (Y × X)) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace G := hGc.completeSpace_coe
  let p : G →ₗᵢ[ℝ] Y :=
    { toLinearMap := (LinearMap.fst ℝ Y X).comp G.subtype
      norm_map' := fun z => (max_eq_left (hG z z.2)).symm }
  have hm (x) (hx : x ∈ D) (y) (hy : y ∈ D) : (x - y, L x - L y) ∈ G :=
    subset_closure (Submodule.subset_span
      (Set.sub_mem_sub (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)))
  have hle : differenceSpan D ≤ LinearMap.range p.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      p.isometry.isClosedEmbedding.isClosed_range
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨⟨_, hm x hx y hy⟩, rfl⟩
  have hex (v : differenceSpan D) : ∃ w : X, ((v : Y), w) ∈ G := by
    obtain ⟨z, hz⟩ := hle v.2
    refine ⟨z.1.2, ?_⟩
    have h : ((v : Y), z.1.2) = z.1 := Prod.ext hz.symm rfl
    rw [h]
    exact z.2
  have huniq {v : Y} {w w' : X} (h : (v, w) ∈ G) (h' : (v, w') ∈ G) : w = w' := by
    have h0 := hG _ (G.sub_mem h h')
    simpa [sub_eq_zero] using h0
  choose f hf using hex
  let A : differenceSpan D →ₗ[ℝ] X :=
    { toFun := f
      map_add' := fun u v => huniq (hf (u + v)) (G.add_mem (hf u) (hf v))
      map_smul' := fun c v => huniq (hf (c • v)) (G.smul_mem c (hf v)) }
  refine ⟨A.mkContinuous 1 fun v => (hG _ (hf v)).trans_eq (one_mul _).symm,
    A.mkContinuous_norm_le zero_le_one _, fun x hx y hy => huniq (hf _) (hm x hx y hy)⟩

/-- Różnica w przestrzeni V(B)ᵐ. -/
def powerSub {ι : Type} {B : Set Y} (u v : ι → B) : ι → differenceSpan B :=
  fun i => ⟨(u i : Y) - v i, sub_mem_differenceSpan (u i).2 (v i).2⟩

/-- Część liniowa L na V(B)ᵐ z normą maksimum (wiersze 575–576). -/
theorem exists_power_linearPart {ι : Type} [Fintype ι] [CompleteSpace X] [CompleteSpace Y]
    {L : (ι → Y) → X} (hc : Convex ℝ B) (hn : B.Nonempty)
    (hL : LipschitzOnWith 1 L (univ.pi fun _ => B)) (ha : IsAffineOn (univ.pi fun _ => B) L) :
    ∃ A : (ι → differenceSpan B) →L[ℝ] X, ‖A‖ ≤ 1 ∧
      ∀ u v : ι → B, A (powerSub u v) = L (fun i => u i) - L (fun i => v i) := by
  obtain ⟨b, hb⟩ := hn
  obtain ⟨A, hA, he⟩ := exists_linearPart (convex_pi fun _ _ => hc) ⟨fun _ => b, fun _ _ => hb⟩ hL ha
  have hs (i : ι) (z : differenceSpan B) :
      Pi.single i (z : Y) ∈ differenceSpan (univ.pi fun _ : ι => B) := by
    let j : Y →L[ℝ] ι → Y := ContinuousLinearMap.single ℝ (fun _ => Y) i
    have hle : differenceSpan B ≤
        (differenceSpan (univ.pi fun _ : ι => B)).comap j.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        ((Submodule.isClosed_topologicalClosure _).preimage j.continuous)
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have h (w : Y) (hw : w ∈ B) : Function.update (fun _ : ι => b) i w ∈
          univ.pi fun _ : ι => B := by
        intro k _
        by_cases hk : k = i
        · subst hk; simpa using hw
        · simpa [hk] using hb
      have hd : j (x - y) = Function.update (fun _ : ι => b) i x -
          Function.update (fun _ : ι => b) i y := by
        ext k
        by_cases hk : k = i
        · subst hk; simp [j]
        · simp [j, hk]
      change j (x - y) ∈ differenceSpan (univ.pi fun _ : ι => B)
      rw [hd]
      exact sub_mem_differenceSpan (h x hx) (h y hy)
    exact hle z.2
  have hmem (z : ι → differenceSpan B) :
      (fun i => (z i : Y)) ∈ differenceSpan (univ.pi fun _ : ι => B) := by
    rw [← Finset.univ_sum_single fun i => (z i : Y)]
    exact Submodule.sum_mem _ fun i _ => hs i (z i)
  let J : (ι → differenceSpan B) →L[ℝ] differenceSpan (univ.pi fun _ : ι => B) :=
    (ContinuousLinearMap.pi fun i =>
      (differenceSpan B).subtypeL.comp (ContinuousLinearMap.proj i)).codRestrict _ hmem
  have hJ : ‖J‖ ≤ 1 := J.opNorm_le_bound zero_le_one fun z => by
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i => norm_le_pi_norm z i
  refine ⟨A.comp J, (A.opNorm_comp_le J).trans
    ((mul_le_mul_of_nonneg_left hJ (norm_nonneg A)).trans ((mul_one _).trans_le hA)), ?_⟩
  exact fun u v => he _ (fun i _ => (u i).2) _ (fun i _ => (v i).2)

end Publication9.Revision20261222
