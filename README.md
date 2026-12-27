# Normal structure, the Radon–Nikodým property and common fixed points for nonexpansive semigroups

Lean 4 formalization accompanying the paper by **Sławomir Borzdyński**, revision of 27 December 2026.

[Theorem 4.3](Publication9/Revision20261222/ProductFactors.lean#L176) gives common fixed points and a nonexpansive retraction for left reversible semigroup actions under a local factorization hypothesis. The proof uses a tree condition and [a generalization of the Goebel–Karlovitz lemma](Publication9/Revision20261222/AsymptoticProfiles.lean#L98) for asymptotically equivariant nets.

The [index of results](RESULTS.md) lists the 47 **LEAN** links in the paper. Each link leads to the first line of the corresponding declaration.

## Build and verification

The toolchain and Mathlib are pinned to **v4.36.0**. With [elan](https://github.com/leanprover/elan) installed, run the following commands at the repository root.

```sh
lake exe cache get
lake build
lake env lean Revision20261222Audit.lean
lake env lean PaperDeclarations.lean
```

[Publication9.lean](Publication9.lean) imports the full development for this paper. The first build requires the pinned dependencies or a local cache.

- [Revision20261222Audit.lean](Revision20261222Audit.lean) checks that the 1,203 named declarations exist and inspects the axioms of every loaded project declaration. It rejects any axiom other than `propext`, `Classical.choice` and `Quot.sound`, including `sorryAx`.
- [PaperDeclarations.lean](PaperDeclarations.lean) prints the dependencies of 172 individual declarations.

The verified build passed the audit for 3,646 project declarations. No proof uses `sorry`.

## Scope

- **Lemma 3.1.** The same minimal family works for all asymptotically equivariant nets. The proof allows any nontrivial inner filter. The audit checks the specialization to directed sets.
- **Lemma 4.8 and Proposition 4.9.** For a general absolute sum, Lean uses the coordinate properties in [SumCoordinates](Publication9/Revision20261222/SumCoordinates.lean#L18) and [AbsoluteSum](Publication9/Revision20261222/AbsoluteSum.lean#L22). The identification with a completion is outside this formalization. The finite sums and the stated ℓₚ cases are instantiated in Lean.
- **Examples 4.10 and 4.11.** The constructions take a fixed point free nonexpansive map on a nonempty weakly compact convex set as input. The paper cites Alspach for its existence in L₁[0,1]. Proposition 4.12 and Section 5 are independent of this input.

## Sources

The [index](RESULTS.md) follows the numbering of the 27 December revision. Some modules also document alternative proofs and examples from earlier drafts.

Four supporting modules adapted from [openai/math](https://github.com/openai/math) are included under [Publication9/Vendor/OpenAI](Publication9/Vendor/OpenAI). Their [Apache 2.0 license](Publication9/Vendor/OpenAI/LICENSE) and [source records](Publication9/Vendor/OpenAI/provenance.json) are included with the files.
