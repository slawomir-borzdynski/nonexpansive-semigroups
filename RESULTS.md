# Index of results

Each entry corresponds to a LEAN link in the paper. Entries following a numbered result also include its applications and the intervening arguments. See the [verification instructions and scope](README.md).

## 2. Preliminaries

| Paper | Lean declaration |
| --- | --- |
| 2.1 (a) | [`exists_constant_of_compact_max`](Publication9/Revision20261222/Convex.lean#L14) |
| 2.1 (b) | [`le_on_affineSpan_of_constant`](Publication9/Revision20261222/AffineLowerBound.lean#L44) |
| 2.2 | [`HasStar`](Publication9/Revision20261222/Trees.lean#L212) |
| 2.3 | [`hasStar_iff_separable`](Publication9/Revision20261222/StarSeparable.lean#L69) |
| 2.3 | [`exists_farTree_two_halfSpaces`](Publication9/Revision20261222/StarHalfSpaces.lean#L89) |
| 2.3 · Subspaces | [`HasStar.submodule`](Publication9/Revision20261222/StarEmbeddings.lean#L60) |
| 2.3 · Products | [`hasStar_pi`](Publication9/Revision20261222/StarProducts.lean#L108) |

## 3. Distance profiles and increments

| Paper | Lean declaration |
| --- | --- |
| 3.1 · Generalized Goebel–Karlovitz lemma | [`generalized_goebel_karlovitz`](Publication9/Revision20261222/AsymptoticProfiles.lean#L98) |
| 3.1 · Approximate fixed points | [`semigroup_afps_radius`](Publication9/SemigroupAFPS.lean#L14) |
| 3.1 · One map | [`goebel_karlovitz_of_minimal`](Publication9/GoebelKarlovitz.lean#L158) |
| 3.1 · Flat distance profiles | [`flat_distance_profiles`](Publication9/Revision20261222/Profiles.lean#L183) |
| 3.2 | [`increments`](Publication9/Revision20261222/Increments.lean#L38) |
| 3.3 | [`IncrementRepresentation.splitting`](Publication9/Revision20261222/Splitting.lean#L359) |
| 3.4 | [`adaptive_selection`](Publication9/Revision20261222/AdaptiveSelection.lean#L181) |
| 3.5 | [`trees_of_increments`](Publication9/Revision20261222/TreesOfIncrements.lean#L60) |

## 4. Common fixed points

| Paper | Lean declaration |
| --- | --- |
| 4.1 | [`HasNormalStructureStar`](Publication9/Revision20261222/NormalStructure.lean#L28) |
| 4.2 | [`flat_rnp`](Publication9/Revision20261222/NormalStructureEquivalences.lean#L86) |
| 4.3 · Main theorem | [`product_factor_retraction`](Publication9/Revision20261222/ProductFactors.lean#L176) |
| 4.4 | [`rf0InvLR_of_normalStructureStar`](Publication9/Revision20261222/NormalRetraction.lean#L66) |
| 4.4 · Image hull | [`retraction_of_action_imageHull`](Publication9/Revision20261222/NormalRetraction.lean#L81) |
| 4.5 | [`product_factor_retraction_on_retract`](Publication9/Revision20261222/ProductRetracts.lean#L37) |
| 4.6 | [`rightAmenable_product_factor_retraction`](Publication9/Revision20261222/ProductRetracts.lean#L56) |
| 4.7 · Szlenk index | [`SzlenkLEOmega.hasStar`](Publication9/Revision20261222/SzlenkTrees.lean#L52) |
| 4.7 · Factor criterion | [`product_factor_retraction_of_rnp_or_szlenk`](Publication9/Revision20261222/ProductConditions.lean#L36) |
| 4.7 · Schur spaces | [`hasStar_cZeroSum_of_schur`](Publication9/Revision20261222/SchurSums.lean#L142) |
| 4.7 · Subspaces | [`rf0InvLR_of_bounded_below_cZeroSum`](Publication9/Revision20261222/SchurSums.lean#L155) |
| 4.8 · Absolute sums | [`AbsoluteSum.hasStar`](Publication9/Revision20261222/AbsoluteSum.lean#L67) |
| 4.8 · ℓ₁ | [`hasStar_lone`](Publication9/Revision20261222/LoneStar.lean#L34) |
| 4.8 · ℓ₁(c₀) | [`lone_cZero_rf0InvLR`](Publication9/Revision20261222/LoneStar.lean#L43) |
| 4.8 · Counterexample | [`not_hasStar_exampleX`](Publication9/Revision20261222/ExampleRows.lean#L88) |
| 4.8 · Schur assumption | [`not_hasStar_cZeroSum_lone`](Publication9/Revision20261222/SchurNecessity.lean#L67) |
| 4.9 | [`AbsoluteSum.normalStructureStar`](Publication9/Revision20261222/SumNormalStructure.lean#L31) |
| 4.9 · Maximum norm | [`rf0InvLR_pi`](Publication9/Revision20261222/ProductFactors.lean#L194) |
| 4.10 · Simplex | [`not_hasNormalStructure_exampleHZero`](Publication9/Revision20261222/ExampleSimplex.lean#L58) |
| 4.10 · Product | [`example_sum_of_fixedPointFree`](Publication9/Revision20261222/ExampleSum.lean#L221) |
| 4.11 · Countable cover | [`example_cover_of_fixedPointFree`](Publication9/Revision20261222/ParamNoFiniteCover.lean#L173) |
| 4.12 · Absolute norms | [`strictConvexSpace_iff_normalStructureStar_normSum`](Publication9/Revision20261222/AbsoluteNormsEquivalence.lean#L140) |

## 5. Lipschitz curves and the Radon–Nikodým property

| Paper | Lean declaration |
| --- | --- |
| §5 · A compact set | [`exists_isCompact_not_rnp_differenceSpan`](Publication9/Revision20261222/CompactWithoutRNP.lean#L138) |
| 5.1 · Dentability | [`dentable_iff_stable_slopeFamily`](Publication9/Revision20261222/DentabilityVariation.lean#L329) |
| 5.1 · RNP | [`rnp_iff_stable_slopeFamily`](Publication9/Revision20261222/DentabilityVariation.lean#L335) |
| 5.2 · Curves in a convex set | [`curves_in_convex_set_tfae`](Publication9/Revision20261222/BasedLoops.lean#L346) |
| 5.2 · Based loops | [`exists_loops_of_not_rnp`](Publication9/Revision20261222/BasedLoops.lean#L336) |
| §5 · Goel's conditions | [`goel_conditions_tfae`](Publication9/Revision20261222/GoelConditions.lean#L44) |
| §5 · Complex scalars | [`goel_theorem_1_1_complex`](Publication9/Revision20261222/GoelConditions.lean#L208) |
| §5 · The simplex | [`not_lipschitzCurveCondition_exampleHZero`](Publication9/Revision20261222/ExampleCurve.lean#L187) |
| 5.3 · Local loops | [`minimal_loops`](Publication9/Revision20261222/MinimalLoops.lean#L83) |
| 5.3 · Minimal sets | [`minimal_loops_self`](Publication9/Revision20261222/MinimalLoops.lean#L96) |
