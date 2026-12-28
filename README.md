# Orthogonal representations and colorable subgraphs of perfect graphs

David LaPierre · December 2026 · v1.0.0 · 33 pages

[Paper](paper/v1/main.pdf) · [LaTeX](paper/v1/main.tex) · [Checks](checks/README.md) · [Lean](lean/README.md) · [Release](https://github.com/Hatsuwr/orthogonal-graph-representations/releases/tag/v1.0.0) · [Series](https://github.com/Hatsuwr/approximation-and-recovery)

When can squared projection lengths be realized as inclusion probabilities of colorable vertex sets? Theorem 1 gives a rounding law. Section 10 asks for stronger edge probabilities, starting with a four-cycle. Theorem 17 treats the cycle bound. Section 11 computes the compatible spectral tail and Proposition 19 examines the rank cap. The appendices give weighted versions.

## Reproduce the checks

From the repository root, use Python 3.12 with the [dependencies listed here](checks/README.md).

    python -I -B -S verify.py
    python -B checks/run.py

The first command checks the file inventory. The second runs examples and arithmetic tests with assertions enabled. See the [recorded output](checks/results.txt) and [verification limits](VERIFICATION_STATUS.md).

## Lean verification

Lean checks selected rounding and obstruction results, the unweighted cycle inequality and the attaining frame. The weighted extensions and spectral applications use written proofs. See the [statement guide](lean/README.md) and the [printed types and axiom reports](lean/statements.txt). To run the automated proof checks, follow the [rebuild instructions](VERIFICATION_STATUS.md#rebuild-the-proofs).

## Related papers

- [Minimax risk for low-rank matrix certification under a diagonal response requirement](https://github.com/Hatsuwr/diagonal-matrix-certification/releases/tag/v1.0.0)
- [Low-rank recovery with required coverage from column and entry queries](https://github.com/Hatsuwr/low-rank-query-coverage/releases/tag/v1.0.0)

## Citation and credit

Cite the [versioned manuscript](https://github.com/Hatsuwr/orthogonal-graph-representations/releases/tag/v1.0.0) using [CITATION.cff](CITATION.cff). See [contributions and AI assistance](PROVENANCE.md) and [licensing](LICENSE_SCOPE.md). The paper is offered under CC BY 4.0. Original code is MIT licensed. Third-party rights are unchanged.
