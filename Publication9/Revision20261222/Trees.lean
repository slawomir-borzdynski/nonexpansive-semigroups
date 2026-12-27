module

public import Publication9.Basic

/-! Drzewa skończonej wysokości i definicja 2.2 z Main-2026-12-22.tex.
Wierzchołek indeksuje lista kolejnych wyborów. Numerujemy dzieci od zera.
Wartości funkcji indeksującej poniżej ostatniego poziomu nie mają znaczenia. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Warunki na konkretnym drzewie. Ten sam limit kroku δ obowiązuje na każdym poziomie. -/
structure IsTree (D : Set X) (δ : ℝ) (n : ℕ) (v : List ℕ → X) : Prop where
  mem : ∀ τ, τ.length ≤ n → v τ ∈ D
  weak : ∀ τ, τ.length < n → WeakTendsto (fun k => v (τ ++ [k])) atTop (v τ)
  step : ∀ τ, τ.length < n → ∀ k, ‖v (τ ++ [k]) - v τ‖ ≤ δ

/-- Rekurencyjny warunek istnienia drzewa o korzeniu x.
D ogranicza wszystkie wierzchołki, L nakłada dodatkowy warunek tylko na liście. -/
inductive HasTree (D L : Set X) (δ : ℝ) : ℕ → X → Prop where
  | leaf {x : X} (hx : x ∈ D) (hl : x ∈ L) : HasTree D L δ 0 x
  | node {n : ℕ} {x : X} (hx : x ∈ D) (u : ℕ → X)
      (hw : WeakTendsto u atTop x) (hs : ∀ k, ‖u k - x‖ ≤ δ)
      (child : ∀ k, HasTree D L δ n (u k)) : HasTree D L δ (n + 1) x

variable {D L V : Set X} {δ : ℝ} {n : ℕ} {x : X} {v : List ℕ → X}

/-- Zgodność opisu rekurencyjnego z indeksowaniem przez ciągi skończone. -/
theorem hasTree_iff :
    HasTree D L δ n x ↔ ∃ v : List ℕ → X, v [] = x ∧ IsTree D δ n v ∧
      ∀ τ, τ.length = n → v τ ∈ L := by
  constructor
  · intro h
    induction h with
    | @leaf x hx hl =>
      exact ⟨fun _ => x, rfl, ⟨fun _ _ => hx, fun _ ht => (Nat.not_lt_zero _ ht).elim,
        fun _ ht => (Nat.not_lt_zero _ ht).elim⟩, fun _ _ => hl⟩
    | @node n x hx u hw hs _ ih =>
      choose b hb ht hl using ih
      let v : List ℕ → X
        | [] => x
        | k :: τ => b k τ
      have hu : (fun k => v [k]) = u := funext hb
      refine ⟨v, rfl, ⟨?_, ?_, ?_⟩, ?_⟩
      · rintro (_ | ⟨k, τ⟩) hτ
        · exact hx
        · exact (ht k).mem τ (Nat.succ_le_succ_iff.mp hτ)
      · rintro (_ | ⟨k, τ⟩) hτ
        · change WeakTendsto (fun k => v [k]) atTop x
          rw [hu]
          exact hw
        · exact (ht k).weak τ (Nat.succ_lt_succ_iff.mp hτ)
      · rintro (_ | ⟨k, τ⟩) hτ i
        · change ‖b i [] - x‖ ≤ δ
          rw [hb]
          exact hs i
        · exact (ht k).step τ (Nat.succ_lt_succ_iff.mp hτ) i
      · rintro (_ | ⟨k, τ⟩) hτ
        · exact (Nat.succ_ne_zero _ hτ.symm).elim
        · exact hl k τ (Nat.succ.inj hτ)
  · induction n generalizing x with
    | zero =>
      rintro ⟨w, rfl, ht, hl⟩
      exact .leaf (ht.mem [] le_rfl) (hl [] rfl)
    | succ n ih =>
      rintro ⟨w, rfl, ht, hl⟩
      refine .node (ht.mem [] (Nat.zero_le _)) (fun k => w [k])
        (ht.weak [] (Nat.zero_lt_succ _)) (ht.step [] (Nat.zero_lt_succ _)) ?_
      intro k
      exact ih ⟨fun τ => w (k :: τ), rfl,
        ⟨fun τ hτ => ht.mem (k :: τ) (Nat.succ_le_succ hτ),
         fun τ hτ => ht.weak (k :: τ) (Nat.succ_lt_succ hτ),
         fun τ hτ => ht.step (k :: τ) (Nat.succ_lt_succ hτ)⟩,
        fun τ hτ => hl (k :: τ) (congrArg Nat.succ hτ)⟩

theorem HasTree.root_mem (h : HasTree D L δ n x) : x ∈ D := by
  cases h with
  | leaf hx _ => exact hx
  | node hx _ _ _ _ => exact hx

theorem HasTree.mono {D' L' : Set X} {δ' : ℝ} (h : HasTree D L δ n x)
    (hD : D ⊆ D') (hL : L ⊆ L') (hδ : δ ≤ δ') : HasTree D' L' δ' n x := by
  induction h with
  | leaf hx hl => exact .leaf (hD hx) (hL hl)
  | node hx u hw hs _ ih => exact .node (hD hx) u hw (fun k => (hs k).trans hδ) ih

/-- Słabe domknięcie przenosi warunek z ostatniego poziomu na całe dane drzewo. -/
theorem IsTree.inter_of_leaves (h : IsTree D δ n v)
    (hc : IsClosed (toWeakSpace ℝ X '' V)) (hl : ∀ τ, τ.length = n → v τ ∈ V) :
    IsTree (D ∩ V) δ n v := by
  have level (j : ℕ) : ∀ τ : List ℕ, τ.length + j = n → v τ ∈ V := by
    induction j with
    | zero => exact hl
    | succ j ih =>
      intro τ ht
      have hw := h.weak τ (by omega)
      have hm : toWeakSpace ℝ X (v τ) ∈ toWeakSpace ℝ X '' V := by
        apply hc.mem_of_tendsto hw
        refine Eventually.of_forall fun k => mem_image_of_mem _ (ih _ ?_)
        rw [List.length_append, List.length_singleton]
        omega
      obtain ⟨z, hz, heq⟩ := hm
      exact (toWeakSpace ℝ X).injective heq ▸ hz
  exact ⟨fun τ ht => ⟨h.mem τ ht, level (n - τ.length) τ (Nat.add_sub_of_le ht)⟩,
    h.weak, h.step⟩

theorem HasTree.inter_of_leaves (h : HasTree D L δ n x)
    (hc : IsClosed (toWeakSpace ℝ X '' V)) (hl : L ⊆ V) :
    HasTree (D ∩ V) L δ n x := by
  obtain ⟨w, hw, ht, hleaf⟩ := hasTree_iff.mp h
  exact hasTree_iff.mpr ⟨w, hw, ht.inter_of_leaves hc (fun τ hτ => hl (hleaf τ hτ)), hleaf⟩

/-- W wierzchołku σ pierwotnego drzewa wybieramy dzieci o numerach φ σ k. -/
def selectPath (φ : List ℕ → ℕ → ℕ) (τ : List ℕ) : List ℕ :=
  List.reverseRecOn (motive := fun _ => List ℕ) τ [] fun _ k σ => σ ++ [φ σ k]

variable {φ : List ℕ → ℕ → ℕ}

@[simp] theorem selectPath_nil (φ : List ℕ → ℕ → ℕ) : selectPath φ [] = [] := by
  simp only [selectPath, List.reverseRecOn_nil]

theorem selectPath_snoc (φ : List ℕ → ℕ → ℕ) (τ : List ℕ) (k : ℕ) :
    selectPath φ (τ ++ [k]) = selectPath φ τ ++ [φ (selectPath φ τ) k] := by
  simp only [selectPath, List.reverseRecOn_concat]

@[simp] theorem length_selectPath (φ : List ℕ → ℕ → ℕ) (τ : List ℕ) :
    (selectPath φ τ).length = τ.length := by
  induction τ using List.reverseRecOn with
  | nil => rw [selectPath_nil]
  | append_singleton τ k ih => simp only [selectPath_snoc, List.length_append, List.length_singleton, ih]

/-- Podciągi następców zachowują wysokość, słabe granice i ograniczenie kroku. -/
theorem IsTree.subtree (h : IsTree D δ n v) (hφ : ∀ τ, StrictMono (φ τ)) :
    IsTree D δ n (v ∘ selectPath φ) := by
  refine ⟨fun τ ht => h.mem _ (by rwa [length_selectPath]), ?_, ?_⟩
  · intro τ ht
    have hw := h.weak (selectPath φ τ) (by rwa [length_selectPath])
    unfold WeakTendsto at hw ⊢
    simp only [Function.comp_apply, selectPath_snoc]
    exact hw.comp (hφ _).tendsto_atTop
  · intro τ ht k
    simp only [Function.comp_apply, selectPath_snoc]
    exact h.step _ (by rwa [length_selectPath]) _

theorem IsTree.prune (h : IsTree D δ n v) (ho : IsOpen (toWeakSpace ℝ X '' V))
    (hx : v [] ∈ V) :
    ∃ φ : List ℕ → ℕ → ℕ, (∀ τ, StrictMono (φ τ)) ∧ IsTree (D ∩ V) δ n (v ∘ selectPath φ) := by
  have tail (σ : List ℕ) : ∃ N : ℕ, σ.length < n → v σ ∈ V →
      ∀ k ≥ N, v (σ ++ [k]) ∈ V := by
    by_cases hσ : σ.length < n ∧ v σ ∈ V
    · have hw := h.weak σ hσ.1
      unfold WeakTendsto at hw
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hw.eventually (ho.mem_nhds (mem_image_of_mem _ hσ.2)))
      refine ⟨N, fun _ _ k hk => ?_⟩
      obtain ⟨z, hz, heq⟩ := hN k hk
      have he : z = v (σ ++ [k]) := (toWeakSpace ℝ X).injective heq
      exact he ▸ hz
    · exact ⟨0, fun hs hv => (hσ ⟨hs, hv⟩).elim⟩
  choose N hN using tail
  let ψ (σ : List ℕ) (k : ℕ) := N σ + k
  have hψ (σ : List ℕ) : StrictMono (ψ σ) := fun _ _ hk => Nat.add_lt_add_left hk _
  have sub := h.subtree hψ
  refine ⟨ψ, hψ, ⟨?_, sub.weak, sub.step⟩⟩
  intro τ hτ
  refine ⟨sub.mem τ hτ, ?_⟩
  change v (selectPath ψ τ) ∈ V
  induction τ using List.reverseRecOn with
  | nil => rwa [selectPath_nil]
  | append_singleton τ k ih =>
    rw [List.length_append, List.length_singleton] at hτ
    rw [selectPath_snoc]
    exact hN _ (by rw [length_selectPath]; omega) (ih (by omega)) _ (Nat.le_add_right _ _)

/-- Przycinanie zachowuje korzeń oraz każdy warunek na liście. -/
theorem HasTree.prune (h : HasTree D L δ n x) (ho : IsOpen (toWeakSpace ℝ X '' V))
    (hx : x ∈ V) : HasTree (D ∩ V) L δ n x := by
  obtain ⟨w, rfl, ht, hl⟩ := hasTree_iff.mp h
  obtain ⟨ψ, _, hpr⟩ := ht.prune ho hx
  exact hasTree_iff.mpr ⟨w ∘ selectPath ψ, by rw [Function.comp_apply, selectPath_nil],
    hpr, fun τ hτ => hl _ ((length_selectPath ψ τ).trans hτ)⟩

theorem IsTree.map (h : IsTree D δ n v) (f : X →L[ℝ] Y) :
    IsTree (f '' D) (‖f‖ * δ) n (f ∘ v) := by
  refine ⟨fun τ hτ => mem_image_of_mem f (h.mem τ hτ), ?_, ?_⟩
  · intro τ hτ
    exact (WeakSpace.map f).continuous.continuousAt.tendsto.comp (h.weak τ hτ)
  · intro τ hτ k
    simp only [Function.comp_apply, ← map_sub]
    exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h.step τ hτ k) (norm_nonneg f))

theorem HasTree.map (h : HasTree D L δ n x) (f : X →L[ℝ] Y) :
    HasTree (f '' D) (f '' L) (‖f‖ * δ) n (f x) := by
  obtain ⟨w, rfl, ht, hl⟩ := hasTree_iff.mp h
  exact hasTree_iff.mpr ⟨f ∘ w, rfl, ht.map f, fun τ hτ => mem_image_of_mem f (hl τ hτ)⟩

/-- Przekrój jest niepusty i wycięty przez otwartą półprzestrzeń. -/
def IsSlice (D A : Set X) : Prop :=
  A.Nonempty ∧ ∃ (f : StrongDual ℝ X) (a : ℝ), A = {x ∈ D | a < f x}

/-- Definicja 2.2 dla ustalonego zbioru i tolerancji. Przekrój oraz próg
wysokości są wspólne dla wszystkich późniejszych n. -/
def HasStarOn (D : Set X) (ε : ℝ) : Prop :=
  ∃ A, IsSlice D A ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    ∀ v : List ℕ → X, IsTree A (1 / (n : ℝ)) n v →
      ∃ τ : List ℕ, τ.length = n ∧ ‖v τ - v []‖ < ε

def HasStar (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ D : Set X, D.Nonempty → Bornology.IsBounded D → ∀ ε : ℝ, 0 < ε → HasStarOn D ε

/-- Równoważny zapis przydatny przy konstruowaniu drzew o odległych liściach. -/
theorem hasStarOn_iff_no_far_tree {ε : ℝ} :
    HasStarOn D ε ↔ ∃ A, IsSlice D A ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ x : X, ¬ HasTree A {y | ε ≤ ‖y - x‖} (1 / (n : ℝ)) n x := by
  constructor
  · rintro ⟨A, hs, N, hN, hnear⟩
    refine ⟨A, hs, N, hN, ?_⟩
    intro m hm z hfar
    obtain ⟨w, rfl, ht, hl⟩ := hasTree_iff.mp hfar
    obtain ⟨τ, hτ, hlt⟩ := hnear m hm w ht
    exact hlt.not_ge (hl τ hτ)
  · rintro ⟨A, hs, N, hN, hfar⟩
    refine ⟨A, hs, N, hN, ?_⟩
    intro m hm w ht
    by_contra hnone
    apply hfar m hm (w [])
    exact hasTree_iff.mpr ⟨w, rfl, ht, fun τ hτ =>
      le_of_not_gt (fun hlt => hnone ⟨τ, hτ, hlt⟩)⟩

/-- W małym przekroju wystarczy dowolny liść. -/
theorem hasStarOn_of_small_slice {A : Set X} {ε : ℝ} (hs : IsSlice D A)
    (hsmall : ∀ x ∈ A, ∀ y ∈ A, ‖y - x‖ < ε) : HasStarOn D ε := by
  refine ⟨A, hs, 1, le_rfl, ?_⟩
  intro m _ w ht
  have hl : (List.replicate m (0 : ℕ)).length = m := List.length_replicate
  exact ⟨_, hl, hsmall _ (ht.mem [] (Nat.zero_le _)) _ (ht.mem _ hl.le)⟩

end Publication9.Revision20261222
