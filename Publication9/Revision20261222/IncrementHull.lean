module

public import Publication9.Revision20261222.IncrementSlice
public import Publication9.Revision20261222.Splitting

/-! Lemat 3.5, krok 2 (Main-2026-12-22.tex, wiersze 315–323). -/

@[expose] public section
noncomputable section
open Set
namespace Publication9.Revision20261222
open IncrementRepresentation

variable {S X E : Type} [Monoid S] [NormedAddCommGroup X] {C : Set X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : NonexpansiveAction S C}
    {A : S → Set X} {L : S → Set (Ultrafilter C)} {s : S} {Q : C → E}

/-- Suma obrazów przed wzięciem domkniętej otoczki wypukłej. -/
def incrementValues (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : S → Set X) (L : S → Set (Ultrafilter C)) : Set E :=
  {z | ∃ s, ∃ Q ∈ increments E L s, ∃ x : C, (x : X) ∈ A s ∧ Q x = z}

def incrementHull (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : S → Set X) (L : S → Set (Ultrafilter C)) : Set E :=
  closure (convexHull ℝ (incrementValues E A L))

theorem mem_incrementHull (hQ : Q ∈ increments E L s) {x : C} (hx : (x : X) ∈ A s) :
    Q x ∈ incrementHull E A L := by
  exact subset_closure (subset_convexHull ℝ (incrementValues E A L) ⟨s, Q, hQ, x, hx, rfl⟩)

theorem incrementHull_subset (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hL : ProfileFamily T A L) :
    incrementHull E A L ⊆ Metric.closedBall 0 (relativeChebyshevRadius C) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  apply convexHull_min _ (convex_closedBall _ _)
  rintro _ ⟨s, Q, ⟨⟨D⟩, _⟩, x, _, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact D.norm_le hL x

/-- Rodzina G zapisana jako podzbiory X, na których można użyć minimalności A. -/
def lowFamily (A : S → Set X) (L : S → Set (Ultrafilter C)) (g : SliceScore E) (s : S) :
    Set X := Subtype.val '' {x : C | (x : X) ∈ A s ∧ ∀ Q ∈ increments E L s, g (Q x) ≤ 1/2}

theorem SliceScore.weighted (g : SliceScore E) {n : ℕ} (w : Weights n) (y : Fin n → E) :
    g (∑ i, w.val i • y i) = ∑ i, w.val i * g (y i) := by
  change g.lin _ - g.level = ∑ i, w.val i * (g.lin (y i) - g.level)
  simp only [map_sum, map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, w.property.2, one_mul]

variable [NormedSpace ℝ X] {g : SliceScore E}

theorem lowFamily.closed (hC : IsClosed C) (hA : ClosedConvexFamily T A)
    (L : S → Set (Ultrafilter C)) (g : SliceScore E) (s : S) :
    IsClosed (lowFamily A L g s) := by
  apply hC.isClosedMap_subtype_val
  change IsClosed ((Subtype.val ⁻¹' A s : Set C) ∩
    {x : C | ∀ Q ∈ increments E L s, g (Q x) ≤ 1/2})
  apply IsClosed.inter ((hA.closed s).preimage continuous_subtype_val)
  rw [show {x : C | ∀ Q ∈ increments E L s, g (Q x) ≤ 1/2} =
      ⋂ Q ∈ increments E L s, {x : C | g (Q x) ≤ 1/2} by ext; simp]
  apply isClosed_biInter
  rintro Q ⟨⟨D⟩, _⟩
  have hl : LipschitzWith 1 Q := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact D.nonexpansive_limit x y
  exact isClosed_le ((g.lin.continuous.comp hl.continuous).sub continuous_const) continuous_const

theorem lowFamily.convex (hc : Convex ℝ C) (hA : ClosedConvexFamily T A)
    (hL : ProfileFamily T A L) (g : SliceScore E) (s : S) :
    Convex ℝ (lowFamily A L g s) := by
  rintro _ ⟨x, ⟨hx, hqx⟩, rfl⟩ _ ⟨y, ⟨hy, hqy⟩, rfl⟩ a b ha hb hab
  let w : Weights 2 := ⟨![a, b], by
    constructor
    · intro i
      fin_cases i
      · exact ha
      · exact hb
    · rw [Fin.sum_univ_two]; exact hab⟩
  let p : Fin 2 → C := ![x, y]
  have he : (barycenter hc w p : X) = a • (x : X) + b • (y : X) := by
    change (∑ i, w.val i • (p i : X)) = _
    rw [Fin.sum_univ_two]
    rfl
  refine ⟨barycenter hc w p, ⟨he.symm ▸ hA.convex s hx hy ha hb hab, ?_⟩, he⟩
  rintro Q ⟨⟨D⟩, hesc⟩
  rw [D.splitting hc w p, g.weighted w (fun i => D.piece hc w p i (p i))]
  have hl (i : Fin 2) : g (D.piece hc w p i (p i)) ≤ 1/2 := by
    have hm := D.piece_mem hc w p i hL hesc
    fin_cases i
    · exact hqx _ hm
    · exact hqy _ hm
  calc
    _ ≤ ∑ i, w.val i * (1/2) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hl i) (w.property.1 i)
    _ = _ := by rw [← Finset.sum_mul, w.property.2, one_mul]

theorem lowFamily.laws (hA : ClosedConvexFamily T A) (hL : ProfileFamily T A L)
    (g : SliceScore E) : FamilyLaws T.map (lowFamily A L g) := by
  constructor
  · rintro s t _ ⟨x, ⟨hx, hq⟩, rfl⟩
    exact ⟨x, ⟨hA.subset s t hx, fun Q hQ => hq Q (increments_action E hL s t (.inl hQ))⟩, rfl⟩
  · rintro s t _ ⟨x, ⟨hx, hq⟩, rfl⟩
    refine ⟨onDomain T t x, ⟨hA.maps s t hx, ?_⟩, rfl⟩
    exact fun Q hQ => hq (Q ∘ onDomain T t) (increments_action E hL s t (.inr ⟨Q, hQ, rfl⟩))

/-- Sprzeczność z normalizacją, gdyby G miała wyłącznie niepuste składowe. -/
theorem exists_empty_lowFamily (hC : IsClosed C) (hc : Convex ℝ C)
    (hA : Minimal (ClosedConvexFamily T) A) (hL : ProfileFamily T A L)
    (hg : IsLUB (g '' incrementHull E A L) 1) :
    ∃ s, lowFamily A L g s = ∅ := by
  have hs : lowFamily A L g ≤ A := by
    rintro s _ ⟨x, hx, rfl⟩
    exact hx.1
  by_contra! hne
  have hG : ClosedConvexFamily T (lowFamily A L g) :=
    ⟨lowFamily.laws hA.1 hL g, fun s => (hs s).trans (hA.1.inside s),
      hne, lowFamily.closed hC hA.1 L g,
      lowFamily.convex hc hA.1 hL g⟩
  have ha := hA.2 hG hs
  have hsub : incrementValues E A L ⊆ {y | g.lin y ≤ 1/2 + g.level} := by
    rintro _ ⟨s, Q, hQ, x, hx, rfl⟩
    obtain ⟨z, hz, he⟩ := ha s hx
    have he' : z = x := Subtype.ext he
    subst z
    exact sub_le_iff_le_add.mp (hz.2 Q hQ)
  have hcv : Convex ℝ {y | g.lin y ≤ 1/2 + g.level} :=
    convex_halfSpace_le g.lin.toLinearMap.isLinear _
  have hcl : IsClosed {y | g.lin y ≤ 1/2 + g.level} :=
    isClosed_le g.lin.continuous continuous_const
  have hu : (1 : ℝ) ≤ 1/2 := by
    apply hg.2
    rintro _ ⟨z, hz, rfl⟩
    exact sub_le_iff_le_add.mpr (closure_minimal (convexHull_min hsub hcv) hcl hz)
  norm_num at hu

/-- Wniosek kroku 2. Wszystkie przyrosty w kroku 3 dotyczą tej samej składowej. -/
theorem HasStar.exists_high_increment (h : HasStar E)
    (hC : IsClosed C) (hc : Convex ℝ C) (hA : Minimal (ClosedConvexFamily T) A)
    (hL : ProfileFamily T A L) {d : S} (hne : (increments E L d).Nonempty)
    (hd : 0 < Metric.diam C) (hr : 0 < relativeChebyshevRadius C) :
    ∃ (g : SliceScore E) (n : ℕ) (s : S),
      TreeSlice (incrementHull E A L) (3 * Metric.diam C) (relativeChebyshevRadius C / 2) g n ∧
      ∀ x : C, (x : X) ∈ A s → ∃ Q ∈ increments E L s, 1/2 < g (Q x) := by
  obtain ⟨Q, hQ⟩ := hne
  obtain ⟨x, hx⟩ := hA.1.nonempty d
  have hn : (incrementHull E A L).Nonempty :=
    ⟨_, mem_incrementHull hQ (x := ⟨x, hA.1.inside d hx⟩) hx⟩
  have hb := Metric.isBounded_closedBall.subset (incrementHull_subset E hL)
  obtain ⟨g, n, ht⟩ := h.exists_treeSlice hn hb (show 0 < 3 * Metric.diam C by positivity)
    (half_pos hr)
  obtain ⟨s, hs⟩ := exists_empty_lowFamily hC hc hA hL ht.normalized
  refine ⟨g, n, s, ht, ?_⟩
  intro y hy
  by_contra! hlow
  have hm : (y : X) ∈ lowFamily A L g s := ⟨y, ⟨hy, hlow⟩, rfl⟩
  rw [hs] at hm
  exact hm

end Publication9.Revision20261222
