# Reused code and provenance

All paths below are relative to this directory. The complete proof is present here. The [published source](https://github.com/h-lu/single-residue-quartic/tree/2ebf9f1dc77aabd19a17ff2c3f3bcefe58f1a434/formalization) is the baseline for every original statement, definition and proof. Its manifest is preserved [separately](../evidence/public-formalization.sha256). The original licence file was absent. The owner authorizes Apache-2.0 for original Lean here. See [rights and credits](../RIGHTS.md).

## Local sources

| Material | Immutable source and use | Licence and verification |
| --- | --- | --- |
| PaperLib | [Google DeepMind, formal-papers](https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886/PaperLib) at `91adefe6461210c45db016e24d90cbff62062886`. The five unchanged modules supply affine Bézout and isolated-zero results. | [Apache-2.0](vendor/paperlib/LICENSE), [provenance](vendor/paperlib/PROVENANCE.md), [checksums](vendor/paperlib/SHA256SUMS) |
| PlanarDynamics and Probe | [Haibo Lu, quartic lower bound](https://github.com/h-lu/hilbert-numbers-quartic-lower-bound/tree/73b99b9b0e9de810eb5eb2ce2385637cd2f86519/formalization) at `73b99b9b0e9de810eb5eb2ce2385637cd2f86519`. The five unchanged modules supply clock changes, angle lifts, radial graphs and transport of nesting. The body of `OneNest` from NestTransport lines 16–21 also appears in the independent statement with a new docstring. | [Apache-2.0](vendor/planar/LICENSE), [scope](vendor/planar/LICENSING.md), [provenance](vendor/planar/PROVENANCE.md), [checksums](vendor/planar/SHA256SUMS) |
| Tau Ceti | [Chris Birkbeck, residue definition](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Analysis/Contour/Residue/Basic.lean#L96-L103) at `aa3cfad1274c06cff25f2b58848498b3c3f68d0f`. The independent statement includes those lines with the type parameters in scope, shortened documentation and attribution. Target 53 in both files repeats lines 97–103 as the right-hand side of an equation with adjusted indentation. The solution imports the actual library, including analytic and ODE results. | Copyright 2026 The Tau Ceti contributors. [Apache-2.0](vendor/tauceti/LICENSE). The package licence and the included copy are byte-identical. |
| Earlier single-edge work | [Haibo Lu, Waterdrop](https://github.com/h-lu/hilbert-numbers-single-edge-quartic-lower-bound/tree/ab60c6806c7ffd17a090160d274102164e7dca54/formalization) is the public packaging identified in the historical record. Development commit `84dbbc8072c30252596b8d3a39df5134a856314b` is the reference that pins the planar source slice. Existing credits in ActualReturn, ReturnFlightIntegral, LowerDiskTransfer, LowerCycles and LowerRationalLift concern earlier arguments. The local adaptations are fixed by the published source above. | Owner's Lean adaptations are covered by the grant for this candidate. No Waterdrop package or separate Waterdrop checkout is used. There was no top-level licence at the development commit. The terms of a separate Waterdrop release are unconfirmed. |

The historical reuse notes for the R12 development (SHA-256 `f5986791efd902270f50fab325f5b4ce4b1e37f6553a8174c54904a2ef65cdc7`) distinguish early searches from direct adaptations. The following Git blobs were checked against the Waterdrop development commit. Paths begin in `lean/Waterdrop`. The first two transfers are identified down to the relevant compact-slice and coefficient lemmas. The last three entries identify the arguments used as models. No claim of line-by-line identity is made.

| Source | Blob | Current use |
| --- | --- | --- |
| Analysis/CompactBranch.lean | `1717dd42fe9e441a5aed84afa29825e11ad79930` | LowerDiskTransfer, uniform slices and derivatives |
| Algebra/CoefficientFields.lean | `41d48b089663d3a906b99d383e52d69196fc99d0` | LowerRationalLift, complexification and univariate descent |
| Analysis/RadialNest.lean | `44903d1b9e9c7ab9a00638d3c587eab01d71c508` | LowerCycles, nesting in a chart |
| Dynamics/CompactFlights.lean | `a2fc9fa91cd70ada8dfdb2b400494349cd4e9690` | ActualReturn, compact exclusion of early hits |
| Dynamics/ReturnVariation.lean | `f7883af6a789cf862c07e79239350b675fcaa341` | ReturnFlightIntegral, normalization |

The same notes credit the endpoint repetition idea in ClosedFlight to [AscendFoam, hilbert16](https://github.com/AscendFoam/hilbert16-power-lower-bound-lean/tree/45c42d03ac134216ecc9f448831e73edfd129331), revision `45c42d03ac134216ecc9f448831e73edfd129331`, reported there under Apache-2.0. ClosedFlight proves the first-derivative case locally. No files from that development are imported or shipped.

The preserved [reuse index](reference/lean-reuse-index.md) includes possible leads and references beyond the actual dependencies. Its links do not add any modules to either environment. The manuscript and the previous reference are distinguished in [the statement comparison](ALIGNMENT.md).

## Toolchain and dependency closure

Lean [v4.36.0](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` supplies Lake, the exporter, Comparator and the checkers. Tools and package caches are external prerequisites. No compiler or prebuilt dependency is distributed. [lake-manifest.json](lake-manifest.json) is unchanged from the baseline. Its exact commits control transitive resolution, including the Mathlib requirement inside Tau Ceti. The first two packages are direct requirements. Each licence link refers to the inspected commit.

| Package | Commit | Licence |
| --- | --- | --- |
| TauCeti | [`aa3cfad1274c06cff25f2b58848498b3c3f68d0f`](https://github.com/TauCetiProject/TauCeti/tree/aa3cfad1274c06cff25f2b58848498b3c3f68d0f) | [Apache-2.0](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/LICENSE) |
| mathlib | [`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/LICENSE) |
| plausible | [`054b228ce0ac61d767c6e71ba73a24728f191b72`](https://github.com/leanprover-community/plausible/tree/054b228ce0ac61d767c6e71ba73a24728f191b72) | [Apache-2.0](https://github.com/leanprover-community/plausible/blob/054b228ce0ac61d767c6e71ba73a24728f191b72/LICENSE) |
| LeanSearchClient | [`4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9`](https://github.com/leanprover-community/LeanSearchClient/tree/4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9) | [Apache-2.0](https://github.com/leanprover-community/LeanSearchClient/blob/4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9/LICENSE) |
| importGraph | [`8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0`](https://github.com/leanprover-community/import-graph/tree/8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0) | [Apache-2.0](https://github.com/leanprover-community/import-graph/blob/8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0/LICENSE) |
| proofwidgets | [`2f0f3520daeac2d9310ff25b7a877a0e5cdaa203`](https://github.com/leanprover-community/ProofWidgets4/tree/2f0f3520daeac2d9310ff25b7a877a0e5cdaa203) | [Apache-2.0](https://github.com/leanprover-community/ProofWidgets4/blob/2f0f3520daeac2d9310ff25b7a877a0e5cdaa203/LICENSE) |
| aesop | [`66ff77cf0c4c898799e4b94d14db55f7a02d0c5a`](https://github.com/leanprover-community/aesop/tree/66ff77cf0c4c898799e4b94d14db55f7a02d0c5a) | [Apache-2.0](https://github.com/leanprover-community/aesop/blob/66ff77cf0c4c898799e4b94d14db55f7a02d0c5a/LICENSE) |
| Qq | [`ff055a2fcc835935e0ae607339b455a5f5896b4b`](https://github.com/leanprover-community/quote4/tree/ff055a2fcc835935e0ae607339b455a5f5896b4b) | [Apache-2.0](https://github.com/leanprover-community/quote4/blob/ff055a2fcc835935e0ae607339b455a5f5896b4b/LICENSE) |
| batteries | [`b4b25a3886a16daacaf6615c2eea7170a6e8f458`](https://github.com/leanprover-community/batteries/tree/b4b25a3886a16daacaf6615c2eea7170a6e8f458) | [Apache-2.0](https://github.com/leanprover-community/batteries/blob/b4b25a3886a16daacaf6615c2eea7170a6e8f458/LICENSE) |
| Cli | [`50810f72af7618bee62fe9800dc26e806c188703`](https://github.com/leanprover/lean4-cli/tree/50810f72af7618bee62fe9800dc26e806c188703) | [MIT](https://github.com/leanprover/lean4-cli/blob/50810f72af7618bee62fe9800dc26e806c188703/LICENSE) |

[DEPENDENCIES.tsv](DEPENDENCIES.tsv) also records the SHA-256 of each upstream licence file. Only Lean core and the pinned Mathlib environment, excluding Tau Ceti, are on the independent statement search path. The other direction excludes the compiled Challenge.
