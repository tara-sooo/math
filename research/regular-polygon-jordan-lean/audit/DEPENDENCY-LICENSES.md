# Dependency licence readback (pinned source manifests)

This checks the root licence files of the **ten third-party Lake packages** recorded in this project's manifest, separately from the polygon-dissection port. It is a source audit, not an assertion about every independently bundled asset in binary distributions.

| Package | Pinned primary source | Root licence | Original licence blob |
|---|---|---|---|
| schoenflies-lean | [05a43d29cd](https://github.com/alonamaloh/schoenflies-lean/blob/05a43d29cde026618777db3d4e4316204ccca237/LICENSE) | Apache-2.0 | `8dada3edaf50dbc082c9a125058f25def75e625a` |
| mathlib | [905b95818e](https://github.com/leanprover-community/mathlib4/blob/905b95818eb32af7874a58b427f50c1711a5e96c/LICENSE) | Apache-2.0 | `8dada3edaf50dbc082c9a125058f25def75e625a` |
| plausible | [e12c1910fe](https://github.com/leanprover-community/plausible/blob/e12c1910fe855cbfc38803cd4e55543906d5fa62/LICENSE) | Apache-2.0 | `261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64` |
| LeanSearchClient | [c5d5b8fe6e](https://github.com/leanprover-community/LeanSearchClient/blob/c5d5b8fe6e5158def25cd28eb94e4141ad97c843/LICENSE) | Apache-2.0 | `261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64` |
| importGraph | [7e9612bf0b](https://github.com/leanprover-community/import-graph/blob/7e9612bf0b9ee66db3cb5b9988a35afc706f5a12/LICENSE) | Apache-2.0 | `261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64` |
| proofwidgets | [6e311e2a84](https://github.com/leanprover-community/ProofWidgets4/blob/6e311e2a844da9b2cc3971187df2fe0066947b93/LICENSE) | Apache-2.0 | `261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64` |
| aesop | [a7dbf0c63b](https://github.com/leanprover-community/aesop/blob/a7dbf0c63b694e47f425f3dcddbc0e178bb432d3/LICENSE) | Apache-2.0 | `261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64` |
| Qq | [38d591e778](https://github.com/leanprover-community/quote4/blob/38d591e778f100aec9762bb582f9c7f55f50e9dc/LICENSE) | Apache-2.0 | `261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64` |
| batteries | [023ce7d62a](https://github.com/leanprover-community/batteries/blob/023ce7d62a0531e22a5331e20b587817a80d49ff/LICENSE) | Apache-2.0 | `261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64` |
| Cli | [88679d088c](https://github.com/leanprover/lean4-cli/blob/88679d088c9720c27ebdf2ba4dafe17341747f94/LICENSE) | MIT | `98b19b60b19889fb74443ff5fe2cf36babf017f9` |

The current source package refers to these dependencies at exact commits. It does not need to copy their whole checkout into the Jordan proof branch. If these sources or their binaries are redistributed, retain applicable attribution/notices and include the applicable licence terms; modified imported Apache sources must identify the changes. For the MIT package, preserve the bundled copyright and permission notice. An imported dependency's licence does not relicense the user's own mathematical statements. Treat any additional later-vendored assets, and external code not in this manifest, separately.

For [Kaito Ariga's selected polygonal port](https://github.com/kanicoro0/regular-polygon-dissection/blob/757b4a18eea87584707afe09edc34cd3d36325cd/LICENSE.md), the code/replay scripts are Apache-2.0 and the manuscript/original illustrations are CC BY 4.0. At the destination [fixed Jordan snapshot](https://github.com/tara-sooo/math/tree/21c9634b04af62a9b5d0eca51d987c4d218f4f70/research/regular-polygon-jordan-lean/vendor/regular-polygon-dissection), the Apache text, CC text and ATTRIBUTION file had the exact same git blobs as in the primary source: `d645695673349e3947e8e5ae42332d0ac3164cd7`, `da6ab6cc8f333d7e89a99812866df8f24374d47c`, and `f452f7507cafe5f3d746907432c02cf4502891af`, respectively. The already imported ProblemStatement source had a change header identifying the 4.32.2 port, upstream revision and licence. This does not certify unreviewed future edits or third-party subtrees.
