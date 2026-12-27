module

public import Publication9.Revision20261222.AdjoinIdentity
public import Publication9.Revision20261222.BaireHomothety
public import Publication9.Revision20261222.BasedLoops
public import Publication9.Revision20261222.NormalStructureEquivalences
public import Publication9.Revision20261222.ProjectedProfile
public import Publication9.Revision20261222.RNPStar

/-! Wniosek 5.3 (Main-2026-12-27.tex, wiersze 803–819). Dla C' = cl co T_d(W), gdzie W jest
niepustym względnie otwartym w normie podzbiorem zbioru minimalnego C o więcej niż jednym
punkcie, C' nie ma NS_*, V(C') nie ma (*), a przez każdy punkt C' przechodzi nigdzie
nieróżniczkowalna pętla 1-lipschitzowska w C'. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace Publication9.Revision20261222

variable {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X}

omit [NormedSpace ℝ X] in
/-- Obraz profilu z §3 jest płaskim profilem odległości na B = cl co U(C). -/
theorem HasImageProfile.not_normalStructureStar {Y : Type} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {L : S → Set (Ultrafilter C)} {d : S} {k : ℝ} {U : C → Y}
    (hU : HasImageProfile L d k U) (hr : 0 ≤ relativeChebyshevRadius C)
    {ν : Ultrafilter C} (hν : ν ∈ L d) {A : Set Y} (hA : Bornology.IsBounded A)
    (hs : imageHull U ⊆ A) (hf : ¬ HasStar (differenceSpan (imageHull U))) :
    ¬ HasNormalStructureStar A := by
  intro h
  have hmem (b : C) : U b ∈ imageHull U :=
    subset_closure (subset_convexHull ℝ _ (mem_range_self b))
  obtain ⟨b⟩ := nonempty_of_neBot (ν : Filter C)
  refine hf ((normalStructureStar_iff_flatProfile hA).mp h (imageHull U) hs ⟨U b, hmem b⟩
    isClosed_closure (convex_convexHull ℝ _).closure (ν.map fun b => ⟨U b, hmem b⟩)
    (k * relativeChebyshevRadius C) ⟨mul_nonneg hU.pos.le hr, fun y hy => ?_⟩)
  rw [Ultrafilter.coe_map, tendsto_map'_iff]
  refine (hU.profile ν hν y hy).congr fun b => ?_
  rw [Function.comp_apply, dist_comm, dist_eq_norm]

/-- Wniosek 5.3, gdy S ma jedynkę działającą identycznościowo. -/
theorem minimal_loops_of_one [CompleteSpace X] [Monoid S] (hLR : LeftReversible S)
    {T : NonexpansiveAction S C} (h1 : ∀ x ∈ C, T.map 1 x = x) (hw : WeaklyCompact C)
    (hc : Convex ℝ C) (hmin : MinimalInvariant T) (hnt : C.Nontrivial) (d : S) {W O : Set X}
    (hO : IsOpen O) (hWO : W = C ∩ O) (hW : W.Nonempty) :
    ¬ HasNormalStructureStar (closure (convexHull ℝ (T.map d '' W))) ∧
      ¬ HasStar (differenceSpan (closure (convexHull ℝ (T.map d '' W)))) ∧
      ∀ p ∈ closure (convexHull ℝ (T.map d '' W)), ∃ γ : C(I, X),
        UnitLoop (closure (convexHull ℝ (T.map d '' W))) p γ ∧ NowhereDifferentiable γ := by
  subst hWO
  obtain ⟨c, hcC, hcO⟩ := hW
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO c hcO
  obtain ⟨k, hk, hk1, hh⟩ := exists_homothety_in_ball hw.isBounded hc ⟨c, hcC⟩ hε
  obtain ⟨A, hA⟩ := exists_minimal_convex_family T hnt.nonempty hw hc
  have hL := minimalProfileUnion_profiles hLR hnt.nonempty hw hc hmin h1 hA.1
  have hU := (homothety_image_profile hL hw hc ⟨c, hcC⟩ hk hk1 d).2
  have hr : 0 < relativeChebyshevRadius C := by
    by_contra! hr
    exact hnt.not_subsingleton (hL.subsingleton_of_radius_nonpos hr)
  have hfail := trees_of_increments hLR hnt.nonempty hw hc hmin h1 hA hU hr
  let C' := closure (convexHull ℝ (T.map d '' (C ∩ O)))
  have hsub : imageHull (homothetyImage T d ⟨c, hcC⟩ k) ⊆ C' := by
    refine closure_mono (convexHull_mono ?_)
    rintro _ ⟨b, rfl⟩
    obtain ⟨g1, g2⟩ := hh b.property
    exact ⟨_, ⟨g1, hball g2⟩, rfl⟩
  have hC' : C' ⊆ C := by
    refine closure_minimal (convexHull_min ?_ hc) hw.isClosed
    rintro _ ⟨x, hx, rfl⟩
    exact T.mapsTo d hx.1
  have hstar : ¬ HasStar (differenceSpan C') :=
    fun h => hfail (h.of_submodule_le (differenceSpan_mono hsub))
  obtain ⟨ν, hν⟩ := hL.nonempty d
  refine ⟨hU.not_normalStructureStar hr.le hν (hw.isBounded.subset hC') hsub hfail, hstar,
    fun p hp => ?_⟩
  have : CompleteSpace (differenceSpan C') := (isClosed_differenceSpan C').completeSpace_coe
  exact (exists_loops_of_not_rnp isClosed_closure (convex_convexHull ℝ _).closure
    (fun h => hstar (hasStar_of_rnp h)) hp).1

/-- Wniosek 5.3. Reprezentacja półgrupy lewostronnie odwracalnej na minimalnym słabo zwartym
wypukłym C o więcej niż jednym punkcie, d ∈ S i niepusty względnie otwarty w normie W ⊆ C. -/
theorem minimal_loops [CompleteSpace X] [Semigroup S] (hLR : LeftReversible S)
    {T : NonexpansiveAction S C} (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hmin : MinimalInvariant T) (hnt : C.Nontrivial) (d : S) {W O : Set X} (hO : IsOpen O)
    (hWO : W = C ∩ O) (hW : W.Nonempty) :
    ¬ HasNormalStructureStar (closure (convexHull ℝ (T.map d '' W))) ∧
      ¬ HasStar (differenceSpan (closure (convexHull ℝ (T.map d '' W)))) ∧
      ∀ p ∈ closure (convexHull ℝ (T.map d '' W)), ∃ γ : C(I, X),
        UnitLoop (closure (convexHull ℝ (T.map d '' W))) p γ ∧ NowhereDifferentiable γ :=
  minimal_loops_of_one (T := adjoinIdentity T) (withOne_leftReversible hLR) (fun _ _ => rfl) hw hc
    (minimal_adjoinIdentity hmin) hnt (d : WithOne S) hO hWO hW

/-- Wiersz 819: po dołączeniu jedynki T_d = id_C i W = C, więc samo C zawiera takie pętle
oparte w każdym swoim punkcie, nie ma NS_*, a V(C) nie ma (*). -/
theorem minimal_loops_self [CompleteSpace X] [Semigroup S] (hLR : LeftReversible S)
    {T : NonexpansiveAction S C} (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (hmin : MinimalInvariant T) (hnt : C.Nontrivial) :
    ¬ HasNormalStructureStar C ∧ ¬ HasStar (differenceSpan C) ∧
      ∀ p ∈ C, ∃ γ : C(I, X), UnitLoop C p γ ∧ NowhereDifferentiable γ := by
  have h := minimal_loops_of_one (T := adjoinIdentity T) (withOne_leftReversible hLR)
    (fun _ _ => rfl) hw hc (minimal_adjoinIdentity hmin) hnt 1 (W := C) isOpen_univ
    (inter_univ C).symm hnt.nonempty
  have he : closure (convexHull ℝ ((adjoinIdentity T).map 1 '' C)) = C := by
    change closure (convexHull ℝ (id '' C)) = C
    rw [image_id, hc.convexHull_eq, hw.isClosed.closure_eq]
  rwa [he] at h

end Publication9.Revision20261222
