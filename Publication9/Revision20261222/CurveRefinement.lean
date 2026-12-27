module

public import Publication9.Revision20261222.PiecewiseCurves
public import Publication9.Revision20261222.SlopeSet

/-! Krok 3 dowodu propozycji 5.2 (Main-2026-12-27.tex, wiersze 759–777): zagęszczenie
kawałkami afinicznej pętli zachowuje jej wartości w zadanych punktach, pozostaje w zbiorze K
i ma w pobliżu każdego punktu sieczne o nachyleniach odległych o więcej niż ε. -/

@[expose] public section
noncomputable section
open Set
open scoped ENNReal NNReal
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Przeniesienie krzywej z [0,1] na [a,b] zachowuje nachylenia. -/
theorem AffinePieces.scale {Q : Set X} {p : ℝ → X} (hp : AffinePieces Q 0 1 p) {a b : ℝ}
    (hab : a < b) (x : X) :
    AffinePieces Q a b fun u => x + (b - a) • p ((u - a) / (b - a)) := by
  classical
  obtain ⟨S, hS⟩ := hp
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨S.image fun u => a + (b - a) * u, fun s t hs hst ht hu => ?_⟩
  obtain ⟨v, hv, h⟩ := hS ((s - a) / (b - a)) ((t - a) / (b - a))
    (div_nonneg (by linarith) hba.le) (div_lt_div_of_pos_right (by linarith) hba)
    ((div_le_one hba).mpr (by linarith)) fun u huS hm => by
      have h1 := (div_lt_iff₀ hba).mp hm.1
      have h2 := (lt_div_iff₀ hba).mp hm.2
      exact hu _ (Finset.mem_image_of_mem _ huS) ⟨by linarith, by linarith⟩
  refine ⟨v, hv, fun r hr => ?_⟩
  have h1 := h ((r - a) / (b - a)) ⟨div_le_div_of_nonneg_right (by linarith [hr.1]) hba.le,
    div_le_div_of_nonneg_right (by linarith [hr.2]) hba.le⟩
  have h2 : (b - a) * ((r - a) / (b - a) - (s - a) / (b - a)) = r - s := by
    field_simp
    ring
  change x + (b - a) • p ((r - a) / (b - a)) = _
  rw [h1, smul_add, smul_smul, h2, add_assoc]

/-- Punkty podziału: każdy punkt leży w kawałku o końcach ze skończonego zbioru. -/
theorem AffinePieces.exists_nodes {Q : Set X} {η : ℝ → X} {a b : ℝ} (h : AffinePieces Q a b η)
    (hab : a < b) : ∃ N : Finset ℝ, ∀ u ∈ Icc a b, ∃ c ∈ N, ∃ d ∈ N, a ≤ c ∧ c ≤ u ∧ u ≤ d ∧
      d ≤ b ∧ c < d ∧ ∃ q ∈ Q, η d = η c + (d - c) • q := by
  classical
  obtain ⟨S, hS⟩ := h
  refine chain_finset (r := fun s t => ∃ N : Finset ℝ, ∀ u ∈ Icc s t, ∃ c ∈ N, ∃ d ∈ N,
    s ≤ c ∧ c ≤ u ∧ u ≤ d ∧ d ≤ t ∧ c < d ∧ ∃ q ∈ Q, η d = η c + (d - c) • q) S ?_ ?_
    a b le_rfl hab le_rfl
  · rintro s t w _ hst htw _ ⟨N₁, h1⟩ ⟨N₂, h2⟩
    refine ⟨N₁ ∪ N₂, fun u hu => ?_⟩
    rcases le_total u t with hut | hut
    · obtain ⟨c, hc, d, hd, h3, h4, h5, h6, h7⟩ := h1 u ⟨hu.1, hut⟩
      exact ⟨c, Finset.mem_union_left _ hc, d, Finset.mem_union_left _ hd, h3, h4, h5,
        h6.trans htw.le, h7⟩
    · obtain ⟨c, hc, d, hd, h3, h4, h5, h6, h7⟩ := h2 u ⟨hut, hu.2⟩
      exact ⟨c, Finset.mem_union_right _ hc, d, Finset.mem_union_right _ hd, hst.le.trans h3, h4,
        h5, h6, h7⟩
  · intro s t hs hst ht hu
    obtain ⟨q, hq, hl⟩ := hS s t hs hst ht hu
    exact ⟨{s, t}, fun u hu => ⟨s, by simp, t, by simp, le_rfl, hu.1, hu.2, le_rfl, hst, q, hq,
      hl t ⟨hst.le, le_rfl⟩⟩⟩

variable {K D : Set X} {ε δ : ℝ}

/-- Punkt K można przesunąć o małą wielokrotność całej krzywej o nachyleniach z D. -/
theorem SlopeData.exists_uniform_move (h : SlopeData K D ε) {Q : Set X} (hQ : Q ⊆ D) {p : ℝ → X}
    (hp : AffinePieces Q 0 1 p) {y : X} (hy : y ∈ K) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ ∈ Icc (0 : ℝ) θ₀, ∀ u ∈ Icc (0 : ℝ) 1, y + θ • (p u - p 0) ∈ K := by
  obtain ⟨S, hS⟩ := hp
  refine chain_finset (r := fun s t => ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ ∈ Icc (0 : ℝ) θ₀, ∀ u ∈ Icc s t,
    y + θ • (p u - p s) ∈ K) S ?_ ?_ 0 1 le_rfl one_pos le_rfl
  · rintro s t w _ hst htw _ ⟨θ₁, h1, hy1⟩ ⟨θ₂, h2, hy2⟩
    have h0 := lt_min h1 h2
    refine ⟨min θ₁ θ₂ / 2, half_pos h0, fun θ hθ u hu => ?_⟩
    have h3 := min_le_left θ₁ θ₂
    have h4 := min_le_right θ₁ θ₂
    rcases le_total u t with hut | hut
    · exact hy1 θ ⟨hθ.1, by linarith [hθ.2]⟩ u ⟨hu.1, hut⟩
    · have h5 := h.convex
        (hy1 (2 * θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ t ⟨hst.le, le_rfl⟩)
        (hy2 (2 * θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ u ⟨hut, hu.2⟩)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have h6 : (1 / 2 : ℝ) • (y + (2 * θ) • (p t - p s)) +
          (1 / 2 : ℝ) • (y + (2 * θ) • (p u - p t)) = y + θ • (p u - p s) := by module
      rwa [h6] at h5
  · intro s t hs hst ht hu
    obtain ⟨v, hv, hl⟩ := hS s t hs hst ht hu
    obtain ⟨θ₀, h0, hm⟩ := h.move y hy v (Submodule.subset_span (hQ hv))
    refine ⟨θ₀, h0, fun θ hθ u hu => ?_⟩
    rw [hl u hu, add_sub_cancel_left, smul_smul]
    exact hm _ ⟨mul_nonneg hθ.1 (by linarith [hu.1]),
      (mul_le_of_le_one_right hθ.1 (by linarith [hu.2])).trans hθ.2⟩

/-- Krzywa η zagęszcza krzywą γ na [s,t] w skali δ. Ma te same wartości w punktach N,
a N' zawiera końce przedziałów I ⊇ J z kroku 4. -/
structure Refines (K D : Set X) (ε δ : ℝ) (N : Finset ℝ) (γ : ℝ → X) (s t : ℝ) (η : ℝ → X)
    (N' : Finset ℝ) : Prop where
  pieces : AffinePieces D s t η
  left : η s = γ s
  right : η t = γ t
  mem : ∀ u ∈ Icc s t, η u ∈ K
  near : ∀ u ∈ Icc s t, ‖η u - γ u‖ ≤ δ
  nodes : ∀ u ∈ N, u ∈ Icc s t → η u = γ u
  osc : ∀ u ∈ Icc s t, ∃ a ∈ N', ∃ b ∈ N', ∃ c ∈ N', ∃ d ∈ N', s ≤ a ∧ a ≤ c ∧ c ≤ u ∧ u ≤ d ∧
    d ≤ b ∧ b ≤ t ∧ c < d ∧ b - a ≤ δ ∧ ε < ‖slope η a b - slope η c d‖
  variation : ENNReal.ofReal (ε * (t - s)) ≤ eVariationOn (fun u => η u - γ u) (Icc s t)

theorem slope_congr_ends {η η' : ℝ → X} {a b : ℝ} (ha : η a = η' a) (hb : η b = η' b) :
    slope η a b = slope η' a b := by
  simp only [slope, ha, hb]

theorem Refines.trans (hε : 0 ≤ ε) {N N₁ N₂ : Finset ℝ} {γ η₁ η₂ : ℝ → X} {s t w : ℝ}
    (hst : s < t) (htw : t < w) (h1 : Refines K D ε δ N γ s t η₁ N₁)
    (h2 : Refines K D ε δ N γ t w η₂ N₂) : ∃ η N', Refines K D ε δ N γ s w η N' := by
  classical
  obtain ⟨η, he1, he2⟩ := exists_glue (h1.right.trans h2.left.symm) s w
  have hcase (u : ℝ) (hu : u ∈ Icc s w) : u ∈ Icc s t ∨ u ∈ Icc t w :=
    (le_total u t).imp (fun h => ⟨hu.1, h⟩) fun h => ⟨h, hu.2⟩
  refine ⟨η, N₁ ∪ N₂, (h1.pieces.congr he1).append (h2.pieces.congr he2), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he1 ⟨le_rfl, hst.le⟩, h1.left]
  · rw [he2 ⟨htw.le, le_rfl⟩, h2.right]
  · intro u hu
    rcases hcase u hu with h | h
    · rw [he1 h]
      exact h1.mem u h
    · rw [he2 h]
      exact h2.mem u h
  · intro u hu
    rcases hcase u hu with h | h
    · rw [he1 h]
      exact h1.near u h
    · rw [he2 h]
      exact h2.near u h
  · intro u huN hu
    rcases hcase u hu with h | h
    · rw [he1 h]
      exact h1.nodes u huN h
    · rw [he2 h]
      exact h2.nodes u huN h
  · intro u hu
    rcases hcase u hu with h | h
    · obtain ⟨a, ha, b, hb, c, hc, d, hd, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h1.osc u h
      refine ⟨a, Finset.mem_union_left _ ha, b, Finset.mem_union_left _ hb,
        c, Finset.mem_union_left _ hc, d, Finset.mem_union_left _ hd,
        g1, g2, g3, g4, g5, g6.trans htw.le, g7, g8, ?_⟩
      rwa [slope_congr_ends (he1 ⟨g1, by linarith⟩) (he1 ⟨by linarith, g6⟩),
        slope_congr_ends (he1 ⟨by linarith, by linarith⟩) (he1 ⟨by linarith, by linarith⟩)]
    · obtain ⟨a, ha, b, hb, c, hc, d, hd, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h2.osc u h
      refine ⟨a, Finset.mem_union_right _ ha, b, Finset.mem_union_right _ hb,
        c, Finset.mem_union_right _ hc, d, Finset.mem_union_right _ hd,
        hst.le.trans g1, g2, g3, g4, g5, g6, g7, g8, ?_⟩
      rwa [slope_congr_ends (he2 ⟨g1, by linarith⟩) (he2 ⟨by linarith, g6⟩),
        slope_congr_ends (he2 ⟨by linarith, by linarith⟩) (he2 ⟨by linarith, by linarith⟩)]
  · have h3 := eVariationOn.Icc_add_Icc (fun u => η u - γ u) (s := univ) hst.le htw.le
      (mem_univ t)
    rw [univ_inter, univ_inter, univ_inter] at h3
    rw [← h3]
    calc _ = ENNReal.ofReal (ε * (t - s)) + ENNReal.ofReal (ε * (w - t)) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hε (by linarith)) (mul_nonneg hε (by linarith))]
          congr 1
          ring
      _ ≤ _ := by
        refine add_le_add ?_ ?_
        · rw [eVariationOn.congr (f := fun u => η u - γ u) (g := fun u => η₁ u - γ u)
            fun u hu => by simp only [he1 hu]]
          exact h1.variation
        · rw [eVariationOn.congr (f := fun u => η u - γ u) (g := fun u => η₂ u - γ u)
            fun u hu => by simp only [he2 hu]]
          exact h2.variation

/-- Zagęszczenie jednego kawałka afinicznego. -/
theorem SlopeData.exists_refines_piece (h : SlopeData K D ε) (hδ : 0 < δ) {N : Finset ℝ}
    {γ : ℝ → X} {s t : ℝ} (hst : s < t) {v : X} (hv : v ∈ D)
    (hl : ∀ r ∈ Icc s t, γ r = γ s + (r - s) • v) (hs : γ s ∈ K) (ht : γ t ∈ K)
    (hN : ∀ u ∈ N, u ∉ Ioo s t) : ∃ η N', Refines K D ε δ N γ s t η N' := by
  classical
  obtain ⟨p, hp, h0, h1⟩ := exists_affinePieces_of_mem_convexHull (h.split v hv) 0 1 one_pos 0
  rw [sub_zero, one_smul, zero_add] at h1
  have hQ : {q ∈ D | ε < ‖q - v‖} ⊆ D := fun q hq => hq.1
  obtain ⟨θ₁, hθ₁, hm1⟩ := h.exists_uniform_move hQ hp hs
  obtain ⟨θ₂, hθ₂, hm2⟩ := h.exists_uniform_move hQ hp ht
  refine chain_small (r := fun a b => ∃ η N', Refines K D ε δ N γ a b η N')
    (θ := min (min θ₁ θ₂) (δ / 2)) (lt_min (lt_min hθ₁ hθ₂) (half_pos hδ))
    (fun a b c _ hab hbc _ ⟨η₁, N₁, g1⟩ ⟨η₂, N₂, g2⟩ => g1.trans h.pos.le hab hbc g2) ?_
    s t le_rfl hst le_rfl
  intro a b ha hab hb hsmall
  have hba : 0 < b - a := sub_pos.mpr hab
  have hb1 : b - a ≤ θ₁ := hsmall.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hb2 : b - a ≤ θ₂ := hsmall.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hb3 : b - a ≤ δ / 2 := hsmall.trans (min_le_right _ _)
  let η : ℝ → X := fun u => γ a + (b - a) • p ((u - a) / (b - a))
  have hη : AffinePieces {q ∈ D | ε < ‖q - v‖} a b η := hp.scale hab (γ a)
  have hηD : AffinePieces D a b η := hη.mono hQ
  have hla (u : ℝ) (hu : u ∈ Icc a b) : γ u = γ a + (u - a) • v := by
    rw [hl u ⟨ha.trans hu.1, hu.2.trans hb⟩, hl a ⟨ha, hab.le.trans hb⟩]
    module
  have hηa : η a = γ a := by
    change γ a + (b - a) • p ((a - a) / (b - a)) = _
    rw [sub_self, zero_div, h0, smul_zero, add_zero]
  have hηb : η b = γ b := by
    change γ a + (b - a) • p ((b - a) / (b - a)) = _
    rw [div_self hba.ne', h1, hla b ⟨hab.le, le_rfl⟩]
  obtain ⟨N', hN'⟩ := hη.exists_nodes hab
  refine ⟨η, insert a (insert b N'), hηD, hηa, hηb, fun u hu => ?_, fun u hu => ?_, ?_, ?_, ?_⟩
  · have hu' : (u - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hu.1]) hba.le, (div_le_one hba).mpr (by linarith [hu.2])⟩
    have hts : 0 < t - s := sub_pos.mpr hst
    let τ := (a - s) / (t - s)
    have hτ : τ * (t - s) = a - s := div_mul_cancel₀ _ hts.ne'
    have h3 := h.convex (hm1 (b - a) ⟨hba.le, hb1⟩ _ hu') (hm2 (b - a) ⟨hba.le, hb2⟩ _ hu')
      (sub_nonneg.mpr ((div_le_one hts).mpr (by linarith)) : 0 ≤ 1 - τ)
      (div_nonneg (by linarith) hts.le : 0 ≤ τ) (sub_add_cancel 1 τ)
    have h4 : (1 - τ) • (γ s + (b - a) • (p ((u - a) / (b - a)) - p 0)) +
        τ • (γ t + (b - a) • (p ((u - a) / (b - a)) - p 0)) = η u := by
      change _ = γ a + (b - a) • p ((u - a) / (b - a))
      rw [hl t ⟨hst.le, le_rfl⟩, hl a ⟨ha, hab.le.trans hb⟩, h0, ← hτ]
      module
    rwa [h4] at h3
  · have h3 := hηD.norm_sub_le h.norm_le le_rfl hu.1 hu.2
    have h4 : ‖γ u - γ a‖ ≤ 1 * (u - a) := by
      rw [hla u hu, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu.1),
        mul_comm]
      exact mul_le_mul_of_nonneg_right (h.norm_le v hv) (sub_nonneg.mpr hu.1)
    calc ‖η u - γ u‖ = ‖(η u - η a) - (γ u - γ a)‖ := by
          rw [hηa]
          congr 1
          abel
      _ ≤ 1 * (u - a) + 1 * (u - a) := (norm_sub_le _ _).trans (add_le_add h3 h4)
      _ ≤ δ := by linarith [hu.2]
  · intro u huN hu
    have h3 := hN u huN
    rcases eq_or_lt_of_le (ha.trans hu.1) with h4 | h4
    · have h5 : u = a := le_antisymm (h4 ▸ ha) hu.1
      rw [h5, hηa]
    · have h5 : u = b := le_antisymm hu.2 (hb.trans (not_lt.mp fun h5 => h3 ⟨h4, h5⟩))
      rw [h5, hηb]
  · intro u hu
    obtain ⟨c, hc, d, hd, g1, g2, g3, g4, g5, q, ⟨-, hq⟩, g6⟩ := hN' u hu
    refine ⟨a, Finset.mem_insert_self _ _, b,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), c,
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc), d,
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd),
      le_rfl, g1, g2, g3, g4, le_rfl, g5, by linarith, ?_⟩
    have h3 : slope η a b = v := by
      rw [slope_def_module, hηa, hηb, hla b ⟨hab.le, le_rfl⟩, add_sub_cancel_left,
        inv_smul_smul₀ hba.ne']
    have h4 : slope η c d = q := by
      rw [slope_def_module, g6, add_sub_cancel_left, inv_smul_smul₀ (sub_pos.mpr g5).ne']
    rwa [h3, h4, norm_sub_rev]
  · obtain ⟨S, hS⟩ := hη
    refine le_eVariationOn_of_pieces h.pos.le S (fun c d hc hcd hd hu => ?_) hab
    obtain ⟨q, ⟨-, hq⟩, hlq⟩ := hS c d hc hcd hd hu
    have h3 : η d - γ d - (η c - γ c) = (d - c) • (q - v) := by
      rw [hlq d ⟨hcd.le, le_rfl⟩, hla d ⟨hc.trans hcd.le, hd⟩, hla c ⟨hc, hcd.le.trans hd⟩]
      module
    change _ ≤ ‖η d - γ d - (η c - γ c)‖
    rw [h3, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hcd.le), mul_comm]
    exact mul_le_mul_of_nonneg_left hq.le (sub_nonneg.mpr hcd.le)

/-- Krok 3: zagęszczenie krzywej na całym [0,1]. -/
theorem SlopeData.exists_refinement (h : SlopeData K D ε) {γ : ℝ → X}
    (hγ : AffinePieces D 0 1 γ) (hK : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K) (N : Finset ℝ)
    (hδ : 0 < δ) : ∃ η N', Refines K D ε δ N γ 0 1 η N' := by
  classical
  obtain ⟨S, hS⟩ := hγ
  refine chain_finset (r := fun s t => ∃ η N', Refines K D ε δ N γ s t η N') (S ∪ N)
    (fun s t w _ hst htw _ ⟨η₁, N₁, g1⟩ ⟨η₂, N₂, g2⟩ => g1.trans h.pos.le hst htw g2)
    (fun s t hs hst ht hu => ?_) 0 1 le_rfl one_pos le_rfl
  obtain ⟨v, hv, hl⟩ := hS s t hs hst ht fun u hm => hu u (Finset.mem_union_left _ hm)
  exact h.exists_refines_piece hδ hst hv hl (hK s ⟨hs, hst.le.trans ht⟩)
    (hK t ⟨hs.trans hst.le, ht⟩) fun u hm => hu u (Finset.mem_union_right _ hm)

end Publication9.Revision20261222
