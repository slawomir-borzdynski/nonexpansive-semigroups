module

public import Publication9.Revision20261222.AbsoluteSum
public import Publication9.Revision20261222.StarProjection

/-! Propozycja 4.9, wiersz 527 w Main-2026-12-22.tex. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Publication9.Revision20261222

variable {ι X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

namespace SumCoordinates

variable (p : SumCoordinates X E) (V : ∀ i, Submodule ℝ (E i))

def subspaceSum : Submodule ℝ X where
  carrier := {x | ∀ i, p.coord i x ∈ V i}
  zero_mem' i := by rw [map_zero]; exact (V i).zero_mem
  add_mem' hx hy i := by rw [map_add]; exact (V i).add_mem (hx i) (hy i)
  smul_mem' a _ hx i := by rw [map_smul]; exact (V i).smul_mem _ (hx i)

theorem put_mem_subspaceSum (i : ι) (x : V i) : p.put i x ∈ p.subspaceSum V := by
  intro j
  by_cases hj : j = i
  · subst j
    rw [p.same]
    exact x.property
  · rw [p.other j i hj]
    exact (V j).zero_mem

def restrictPut (i : ι) : V i →L[ℝ] p.subspaceSum V :=
  ((p.put i).domRestrict (V i)).codRestrict (p.subspaceSum V) (p.put_mem_subspaceSum V i)

def restrictCoord (i : ι) : p.subspaceSum V →L[ℝ] V i :=
  ((p.coord i).domRestrict (p.subspaceSum V)).codRestrict (V i) fun x => x.property i

theorem restrict_expansion (x : p.subspaceSum V) :
    HasSum (fun i => p.restrictPut V i (p.restrictCoord V i x)) x := by
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun s : Finset ι => (p.subspaceSum V).subtype
    (∑ i ∈ s, p.restrictPut V i (p.restrictCoord V i x))) atTop (𝓝 (x : X))
  simp only [map_sum]
  exact p.expansion x

def restrictSum : SumCoordinates (p.subspaceSum V) (fun i => ↥(V i)) where
  coord := p.restrictCoord V
  put := p.restrictPut V
  norm_put i x := p.norm_put i x
  same i x := Subtype.ext (p.same i x)
  other i j hij x := Subtype.ext (p.other i j hij x)
  expansion := p.restrict_expansion V

end SumCoordinates

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : SumCoordinates X E} {g : SumCoordinates G (fun _ : ι => ℝ)} {v : X → G}

theorem AbsoluteSum.restrictSum (h : AbsoluteSum p g v) (V : ∀ i, Submodule ℝ (E i)) :
    AbsoluteSum (p.restrictSum V) g (fun x => v x) := by
  exact ⟨h.absolute, fun i x => h.coord i x, fun x => h.norm x⟩

theorem AbsoluteSum.hasStar_differenceSpan [UniformConvexSpace G] (h : AbsoluteSum p g v)
    {K : Set X} (hs : ∀ i, HasStar (differenceSpan (p.coord i '' K))) :
    HasStar (differenceSpan K) := by
  let V (i : ι) := differenceSpan (p.coord i '' K)
  apply ((h.restrictSum V).hasStar hs).of_submodule_le
  intro x hx i
  exact maps_differenceSpan (p.coord i) (mapsTo_image (p.coord i) K) hx

end Publication9.Revision20261222
