module

public import Publication9.Revision20261222.Trees
public import Mathlib.Analysis.Normed.Module.WeakDual

/-! Skończone pochodne Szlenka dla bezpośredniego dowodu propozycji 4.7
(Main-2026-12-22.tex, wiersze 471–492). Dowód matematyczny w
codex/R97-szlenk-star-2026-12-22.md. Zbiory leżą w dualnej ze słabą*
topologią, a normę różnicy liczymy w `StrongDual ℝ X`. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K L : Set (WeakDual ℝ X)} {δ : ℝ} {f : WeakDual ℝ X}

/-- W słabo* otwartym U każde dwa punkty K są odległe w normie o co najwyżej δ. -/
def SzlenkSmall (δ : ℝ) (K U : Set (WeakDual ℝ X)) : Prop :=
  ∀ g ∈ U ∩ K, ∀ h ∈ U ∩ K,
    ‖WeakDual.toStrongDual g - WeakDual.toStrongDual h‖ ≤ δ

/-- Pochodna Szlenka: usuwamy punkty mające słabo* otwarte otoczenie,
którego ślad na K ma średnicę co najwyżej δ. -/
def szlenkDeriv (δ : ℝ) (K : Set (WeakDual ℝ X)) : Set (WeakDual ℝ X) :=
  {f ∈ K | ∀ U : Set (WeakDual ℝ X), IsOpen U → f ∈ U → ¬ SzlenkSmall δ K U}

/-- Warunek na pary punktów to dokładnie ograniczenie średnicy w normie. -/
theorem szlenkSmall_iff_ediam {U : Set (WeakDual ℝ X)} (hδ : 0 ≤ δ) :
    SzlenkSmall δ K U ↔
      Metric.ediam (WeakDual.toStrongDual '' (U ∩ K)) ≤ ENNReal.ofReal δ := by
  rw [Metric.ediam_le_iff]
  simp only [forall_mem_image, edist_dist, ENNReal.ofReal_le_ofReal_iff hδ, dist_eq_norm]
  rfl

theorem szlenkDeriv_subset : szlenkDeriv δ K ⊆ K := fun _ h => h.1

/-- Punkt usunięty przez pochodną ma otoczenie o małym śladzie na K. -/
theorem exists_small_of_notMem_szlenkDeriv (hf : f ∈ K) (hd : f ∉ szlenkDeriv δ K) :
    ∃ U : Set (WeakDual ℝ X), IsOpen U ∧ f ∈ U ∧ SzlenkSmall δ K U := by
  by_contra h
  push Not at h
  exact hd ⟨hf, h⟩

theorem szlenkDeriv_mono (h : K ⊆ L) : szlenkDeriv δ K ⊆ szlenkDeriv δ L := by
  intro f hf
  refine ⟨h hf.1, fun U hU hfU hs => hf.2 U hU hfU ?_⟩
  exact fun g hg k hk => hs g ⟨hg.1, h hg.2⟩ k ⟨hk.1, h hk.2⟩

theorem szlenkDeriv_eq_diff :
    szlenkDeriv δ K = K \ ⋃₀ {U | IsOpen U ∧ SzlenkSmall δ K U} := by
  ext f
  simp only [szlenkDeriv, mem_ofPred_eq, Set.mem_sdiff, mem_sUnion, not_exists, not_and]
  exact ⟨fun h => ⟨h.1, fun U hU hf => h.2 U hU.1 hf hU.2⟩,
    fun h => ⟨h.1, fun U hU hf hs => h.2 U ⟨hU, hs⟩ hf⟩⟩

theorem isCompact_szlenkDeriv (hK : IsCompact K) : IsCompact (szlenkDeriv δ K) := by
  rw [szlenkDeriv_eq_diff]
  exact hK.diff (isOpen_sUnion fun _ h => h.1)

/-- Skończone pochodne kuli dualnej. -/
def szlenkIter (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (δ : ℝ) :
    ℕ → Set (WeakDual ℝ X)
  | 0 => WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  | j + 1 => szlenkDeriv δ (szlenkIter X δ j)

theorem mem_szlenkIter_zero :
    f ∈ szlenkIter X δ 0 ↔ ‖WeakDual.toStrongDual f‖ ≤ 1 := by
  simp only [szlenkIter, mem_preimage, mem_closedBall_zero_iff]

theorem szlenkIter_succ (j : ℕ) :
    szlenkIter X δ (j + 1) = szlenkDeriv δ (szlenkIter X δ j) := rfl

theorem szlenkIter_antitone : Antitone (szlenkIter X δ) :=
  antitone_nat_of_succ_le fun _ => szlenkDeriv_subset

theorem isCompact_szlenkIter (j : ℕ) : IsCompact (szlenkIter X δ j) := by
  induction j with
  | zero => exact WeakDual.isCompact_closedBall 0 1
  | succ j ih => exact isCompact_szlenkDeriv ih

theorem norm_le_one_of_mem_szlenkIter {j : ℕ} (hf : f ∈ szlenkIter X δ j) :
    ‖WeakDual.toStrongDual f‖ ≤ 1 :=
  mem_szlenkIter_zero.mp (szlenkIter_antitone (Nat.zero_le j) hf)

theorem abs_apply_le_of_mem_szlenkIter {j : ℕ} (hf : f ∈ szlenkIter X δ j) (x : X) :
    |f x| ≤ ‖x‖ := by
  have h := (WeakDual.toStrongDual f).le_of_opNorm_le (norm_le_one_of_mem_szlenkIter hf) x
  rwa [one_mul] at h

theorem szlenkIter_eq_empty_of_le {r j : ℕ} (hr : szlenkIter X δ r = ∅) (hj : r ≤ j) :
    szlenkIter X δ j = ∅ :=
  subset_empty_iff.mp ((szlenkIter_antitone hj).trans_eq hr)

/-- Indeks Szlenka co najwyżej ω: przy każdej skali pewna skończona pochodna
kuli dualnej jest pusta. -/
def SzlenkLEOmega (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ r : ℕ, szlenkIter X δ r = ∅

/-- Ze zwartości: przecięcie skończonych pochodnych, czyli pochodna rzędu ω,
jest puste dokładnie wtedy, gdy pusta jest pewna skończona pochodna. -/
theorem iInter_szlenkIter_eq_empty_iff :
    ⋂ j, szlenkIter X δ j = ∅ ↔ ∃ r : ℕ, szlenkIter X δ r = ∅ := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    exact (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
      (fun j => szlenkIter_antitone (Nat.le_succ j)) hne (isCompact_szlenkIter 0)
      (fun j => (isCompact_szlenkIter j).isClosed)).ne_empty h
  · rintro ⟨r, hr⟩
    exact subset_empty_iff.mp ((iInter_subset _ r).trans_eq hr)

theorem szlenkLEOmega_iff_iInter :
    SzlenkLEOmega X ↔ ∀ δ : ℝ, 0 < δ → ⋂ j, szlenkIter X δ j = ∅ := by
  simp only [SzlenkLEOmega, iInter_szlenkIter_eq_empty_iff]

/-- Kula dualna zawiera zero, więc pusta pochodna ma dodatni numer. -/
theorem pos_of_szlenkIter_eq_empty {r : ℕ} (hr : szlenkIter X δ r = ∅) : 0 < r := by
  rcases Nat.eq_zero_or_pos r with rfl | h
  · exact absurd (mem_szlenkIter_zero.mpr (by simp)) (hr ▸ notMem_empty (0 : WeakDual ℝ X))
  · exact h

end Publication9.Revision20261222
