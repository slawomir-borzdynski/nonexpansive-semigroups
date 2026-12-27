module

public import Publication9.Revision20261222.Convex
public import Publication9.Revision20261222.SubspaceProperty
public import Publication9.UltrafilterDistanceProfiles

/-! Definicja 4.1 i początek lematu 4.2 (Main-2026-12-22.tex, wiersze 350–371).
Ograniczoność i wypukłość A podajemy osobno od warunków na jego podzbiory. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {A B : Set X}
    {P : Submodule ℝ X → Prop}

/-- Supremum odległości od punktu x nie musi być osiągane w B. -/
def IsDiametral (B : Set X) (x : X) : Prop :=
  x ∈ B ∧ IsLUB (dist x '' B) (Metric.diam B)

/-- Normalna struktura względem własności P podprzestrzeni. -/
def HasNormalStructureRel (P : Submodule ℝ X → Prop) (A : Set X) : Prop :=
  ∀ B ⊆ A, B.Nonempty → IsClosed B → Convex ℝ B →
    (∀ x ∈ B, IsDiametral B x) → P (differenceSpan B)

/-- Normalna struktura względem (*) z definicji 4.1. -/
def HasNormalStructureStar (A : Set X) : Prop :=
  HasNormalStructureRel starProperty A

/-- Płaski profil odległości. Wartość r może być mniejsza od średnicy. -/
def FlatDistanceProfile (B : Set X) (ω : Ultrafilter B) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ y ∈ B, Tendsto (fun b : B => dist y (b : X)) (ω : Filter B) (𝓝 r)

def FlatProfileCriterionRel (P : Submodule ℝ X → Prop) (A : Set X) : Prop :=
  ∀ B ⊆ A, B.Nonempty → IsClosed B → Convex ℝ B →
    ∀ (ω : Ultrafilter B) (r : ℝ), FlatDistanceProfile B ω r → P (differenceSpan B)

/-- Warunek z pierwszego zdania lematu 4.2. -/
def FlatProfileCriterion (A : Set X) : Prop :=
  FlatProfileCriterionRel starProperty A

theorem IsDiametral.exists_max_profile {x : X} (hx : IsDiametral B x)
    (hb : Bornology.IsBounded B)
    (F : UltrafilterDistanceFamily (fun b : B => (b : X))) :
    ∃ ω : Ultrafilter B, F.profile ω x = Metric.diam B := by
  let y : B := ⟨x, hx.1⟩
  obtain ⟨ω, _, hmax⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set (Ultrafilter B)).Nonempty from ⟨pure y, mem_univ _⟩)
    (F.continuous x).continuousOn
  refine ⟨ω, le_antisymm (F.le_diam hb (fun b => b.property) ω hx.1) (hx.2.2 ?_)⟩
  rintro _ ⟨p, hp, rfl⟩
  let b : B := ⟨p, hp⟩
  have he : F.profile (pure b) x = dist x p :=
    tendsto_nhds_unique (F.tendsto (pure b) x)
      (tendsto_pure_nhds (fun a : B => dist x (a : X)) b)
  rw [← he]
  exact hmax (mem_univ _)

/-- Jeden ultrafiltr osiąga średnicę jednocześnie we wszystkich punktach. -/
theorem exists_flat_profile_of_diametral (hne : B.Nonempty) (hb : Bornology.IsBounded B)
    (hc : Convex ℝ B) (hd : ∀ x ∈ B, IsDiametral B x) :
    ∃ ω : Ultrafilter B, FlatDistanceProfile B ω (Metric.diam B) := by
  let : Nonempty B := hne.to_subtype
  obtain ⟨F⟩ := exists_ultrafilterDistanceFamily hb (fun b : B => (b : X)) (fun b => b.property)
  have ha (p : X) (hp : p ∈ B) :
      ∃ ω ∈ (univ : Set (Ultrafilter B)), F.profile ω p = Metric.diam B := by
    obtain ⟨ω, hω⟩ := (hd p hp).exists_max_profile hb F
    exact ⟨ω, mem_univ _, hω⟩
  obtain ⟨ω, _, hω⟩ := exists_constant_of_compact_max hne isCompact_univ F.profile
    (Metric.diam B) (fun p _ => (F.continuous p).continuousOn)
    (fun w _ => (F.convex w).subset (subset_univ _) hc)
    (fun w _ _ hp => F.le_diam hb (fun b => b.property) w hp) ha
  refine ⟨ω, Metric.diam_nonneg, ?_⟩
  intro p hp
  exact (hω p hp) ▸ F.tendsto ω p

theorem FlatProfileCriterionRel.normalStructure (h : FlatProfileCriterionRel P A)
    (hb : Bornology.IsBounded A) : HasNormalStructureRel P A := by
  intro B hB hn hcl hc hd
  obtain ⟨ω, hω⟩ := exists_flat_profile_of_diametral hn (hb.subset hB) hc hd
  exact h B hB hn hcl hc ω _ hω

theorem FlatProfileCriterion.normalStructureStar (h : FlatProfileCriterion A)
    (hb : Bornology.IsBounded A) : HasNormalStructureStar A :=
  FlatProfileCriterionRel.normalStructure h hb

end Publication9.Revision20261222
