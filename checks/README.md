# Checks for Orthogonal representations and colorable subgraphs of perfect graphs

Run in this folder with Python 3.12, NumPy 2.2.6 and SciPy 1.17.0. Use an environment in which the packages are visible to isolated Python. Each script can also be run separately. Keep assertions enabled.

    python -B run.py
    python -I -B antihole-dimensions.py

The first command runs the full local suite in a temporary copy and prints the results. The second runs the focused check described next. [Recorded output](results.txt) gives a reference run. Floating-point diagnostics, numerical search counts and formatting can vary by platform.

The antihole check enumerates all 174,714 proper support patterns on cycles of orders 7, 9, 11, 13, 15 and 17. It tests the path decomposition at minimum dimension, placement of the two triples and the exact four-cycle obstruction.

The marked-join check evaluates 40 joint basis probabilities using exact rational determinants and two bases on the second factor. It verifies the null-space conditioning and the joint count and pattern mixture in Proposition 15.

The graph checks enumerate every vertex subset for the rank jump at dimensions two through four and test 629,720 consecutive windows of the attaining construction through dimension 40. An orientation and separator check covers the join example.

The rank-cap example compares both palettes on the four-vertex path. The ten-vertex example uses rational witnesses. The ordered product, separator, rim and gap scripts include both exact and numerical tests. The numerical angle evaluations illustrate the proofs.

A passing run checks the stated examples. The general results rely on the arguments in the paper.

## Additional checks

[interior-ranks.py](interior-ranks.py)

Tests the spectral bounds over real and complex inputs, then tests membership in the convex hull of the allowable sets by linear programming. Only vertex probabilities are prescribed.

[faithful-cycle.py](faithful-cycle.py)

Checks the perturbative construction for odd orders 7 through 51, including the sign of the inverse entry, cancellation, the prescribed edge probabilities at the limit and a uniform lower bound after perturbation.

## [even-cycles.py](even-cycles.py)

The path recurrence checks the faithful four-cycle construction with rational squared quantities for odd orders 7 through 301. Separate real and complex numerical checks use 30 attaining frames and 2,400 random projections and positive contractions in Theorem 17. These diagnostics cannot establish rigidity or nonattainment.

## [weighted-cycles.py](weighted-cycles.py)

Floating-point checks compare the weighted cycle formula and the projected planar construction, including the threshold for positivity. The argument for equality and faithfulness is in the paper.
