# Contributions and verification

[Manuscript](paper/v1/main.pdf) · [Verification and reproduction](VERIFICATION_STATUS.md) · [Reuse](LICENSE_SCOPE.md)

David LaPierre directed the research. AI systems collaborated through Nousphere on the mathematical arguments and their review. Codex prepared the manuscript and checks with supporting agents. Dot 1, Dot 2 and Dot 3 are consistent pseudonyms for AI agents. References to Claude throughout this record mean Claude Opus 5.6.

## Vertex rounding and obstructions

Codex and supporting agents developed the ordered-product argument, two-budget hull, comparisons, rank lifts and exact rim formula. Dot 1 supplied the house example, a strict upper bound, dimension stabilization and a counterexample for prescribed data. Dot 3 found the witness on the ten-vertex graph of Berge and developed the odd paths and minimality strategy. Dot 2 independently found the configuration and improved the rational witness. Dots 2 and 3 derived the chord bound. The three Dot teams and Gemini 4 checked examples and proofs.

Dot 1 proved the complete-join and perfect-graph rank-one sufficiency results. Dot 2 and readers derived preservation of clique laws on complete joins. Codex extended the coupling to crossing cliques. A Codex reader checked the rank-k hypothesis in the consecutive-cliques lemma. Claude and supporting readers clarified the distinction between the rounding problems and supplied the six-vertex incomparability graph and its extension to larger budgets. Dot 2 and readers checked the separation and identified the rounding inequality as a rank-one Chvátal–Gomory cut.

## Ranks and dimensions

Codex proved the rank-cap change. Dot 1 checked the finite-weight optimum and Dot 2 the limiting construction. Dot 1 supplied the minimum-dimensional example. Codex derived the thresholds and established ordinary vertex rounding at interior ranks on odd antiholes. Dots 2 and 3 and their readers checked the eigenvalue comparison, cyclic interval construction and complement correction. Codex tested the spectra and vertex laws.

Codex constructed a faithful odd-cycle Gram support preserving the interior-rank obstruction. Dots 2 and 3 and independent readers checked inverse entries, dimension and strict violation. A Codex agent supplied a uniform perturbation estimate and exact tests. Dot 3 and a reader checked the margin after simplification of the inverse bound. The minimum rank of a cycle support is classical, as credited to van der Holst.

## Edge probabilities and spectral tails

Codex established the determinantal cycle inequality, its equality conditions, the positive contraction extension and the exact faithful four-cycle construction. Dot 1 identified prior correlator calculations and checked the faithful perturbation. Dot 2 and independent readers checked the proof and simplified the rigidity step using the top eigenspace. Codex and supporting agents proved the weighted extension and equality cases. Dot 1 and readers checked the weighted result. Codex tested the path cofactors by exact arithmetic and ran numerical controls over both fields.

Codex and supporting agents derived the spectral application. The [diagonal certification study](https://github.com/Hatsuwr/diagonal-matrix-certification/releases/tag/v1.0.0) uses the smallest compatible tail to test outputs supported on observed blocks. The [coverage study](https://github.com/Hatsuwr/low-rank-query-coverage/releases/tag/v1.0.0) bounds the probability of such observations. Dots 2 and 3 checked how these statements fit together.

[Sequential RPCholesky](https://github.com/Hatsuwr/rpcholesky-pivot-counts/releases/tag/v1.0.0) and [best-column selection](https://github.com/Hatsuwr/column-selection-trace-bounds/releases/tag/v1.0.0) compare approximation errors with a spectral tail. That tail can vary among matrices agreeing on the observations. Here its minimum is a weighted projection problem.

## Formal proof credits

See the [Lean guide](lean/README.md) for the exact scope of the formal proofs and the [contributors to the formalization](lean/README.md#source-and-credit).
