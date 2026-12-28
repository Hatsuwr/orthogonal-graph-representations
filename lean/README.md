# Determinantal cycles and graph rounding

## A sharp bound over both fields

Theorem 17 concerns the excess of the closing equality probability over the sum along a path. Let h ≥ 4 be even. Consecutive unit vectors must be orthogonal, including the last and first. The sharp bound is

    (h cos(π/h) − (h−2)) / 4.

- [Projection](P11C/Projection.lean) proves `P11C.projection_cycle` for orthogonal projections in real and complex inner product spaces. The proof controls a signed path by angles.
- [Contraction](P11C/Contraction.lean) proves `P11C.contraction_cycle` for a finite matrix P assuming P and I − P are positive semidefinite. It obtains the bound by a factorization and uses the actual two-vector probabilities.
- [Attain](P11C/Attain.lean) proves `P11C.attained` using a four-dimensional frame. The same construction works over both fields. [FourRay](P11Z/FourRay.lean) gives a separate scalar calculation in `P11Z.raw_margin`.

The argument in Lean supplies another proof of the inequality. The spectral proof in the paper, equality classification, faithful constructions and dimension thresholds are written proofs.

## Rounding, witnesses and decorated rims

The P11 modules include the signed support and incomparability results, nonconvexity, both ten-vertex witnesses, rank lifting and an induced-minimal family. For the decorated graphs Gₖ they include the integral and fractional clique optima, the exhibited lower bound and a non-strict geometric bound via exterior projections. [Poset](P11/Poset.lean), [GraphAudit](P11/GraphAudit.lean) and [HouseAudit](P11/HouseAudit.lean) are useful entry points. The entry module lists the declarations selected for the axiom report.

The weighted cycle extension, theta identification, exact optimization on the decorated rims, strictness, five-vertex reduction, interior vertex rounding for odd antiholes, complete-join coupling and spectral application rely on written arguments.

## Reproduction

The project contains 168 Lean files including the entry file and supporting modules. [The entry file](Paper11Check.lean) prints the types and axiom reports for 378 named declarations. These include intermediate lemmas. Several declarations can contribute to one manuscript theorem.

The [toolchain](lean-toolchain) pins Lean 4.37.1 (`6be762c4573d467cf3159beda61a8e74cc269a36`). The [manifest](lake-manifest.json) pins Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and records all other dependency revisions. Run the commands from this directory with Lean and Lake available.

    lake exe cache get Paper11Check.lean
    lake build
    lake env lean -s65536 Paper11Check.lean

Compare the final output with [statements.txt](statements.txt), which lists the types followed by their axiom reports. [AXIOMS.txt](AXIOMS.txt) gives a shorter, dependency-only view. The listed declarations depend only on `propext`, `Classical.choice` and `Quot.sound`, or a subset. [SHA256SUMS.txt](SHA256SUMS.txt) lists the distributed files in this directory except the inventory itself.

For a separate kernel replay after the build, use the following command. The prefixes cover the project libraries and the entry module.

    lake env leanchecker -v P11 P11C P11Z Paper11Check

## Source and credit

Codex and supporting Codex agents formalized the graph rounding and obstruction results. Codex formalized the cycle estimate and frame. Dots 1, 2 and 3 and additional readers reviewed the mathematical arguments.

Original Lean code and configuration use the [MIT license](LICENSE-MIT). Dependencies retain their respective licenses.
