"""Rational checks for the faithful odd-antihole obstruction at interior ranks.

Check the endpoint cofactor against elimination, the exact cancellation
with the second block and a perturbation bound uniform over projections.
"""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def path(size, e):
    # Solve T x = e_1 by tridiagonal elimination.
    diag, rhs = [F(1)], [F(1)]
    for _ in range(1, size):
        rhs.append(-e*rhs[-1]/diag[-1])
        diag.append(1-e*e/diag[-1])
        assert diag[-1] > 0
    x = [F(0)]*(size+1)
    for j in reversed(range(size)):
        x[j] = (rhs[j]-e*x[j+1])/diag[j]
    for j in range(size):
        assert e*x[j-1]+x[j]+e*x[j+1] == (j == 0)
    return x[size-1]


def check(n, e):
    m = n-4  # path from d to a, inclusive
    det = [F(1), F(1)]
    for _ in range(2, m+1):
        det.append(det[-1]-e*e*det[-2])
        assert det[-1] >= det[-2]/2
    beta = path(m, e)
    assert beta == (-e)**(n-5)/det[m]
    # The second block uses s/(1-s^2) = beta. This has a unique
    # solution in (0,e), so its inverse off-diagonal entry is -beta.
    assert 0 < beta <= (2*e)**(n-5) < e < e/(1-e*e)
    assert F(3, 5)*F(4, 5)*beta + F(4, 5)*F(3, 5)*(-beta) == 0
    # Check that both inserted vertices yield exactly the cycle support.
    order = list(range(n))  # a, x, b, c, y, d, ..., a
    basis_path = order[5:] + [0]
    edges = list(zip(basis_path, basis_path[1:])) + [(2, 3)]
    edges += [(0, 1), (1, 2), (3, 4), (4, 5)]
    assert sorted(edges) == [(i, (i+1) % n) for i in order]
    # The four rays a,c,x,y are orthogonal on the required four pairs.
    cycle = [0, 3, 1, 4, 0]
    assert all((i, j) not in edges and (j, i) not in edges
               for i, j in zip(cycle, cycle[1:]))

    # Limit at e=0 with the diagonal-plane projection.
    q = [(5, 0), (4, 3), (3, 4), (0, 5)]
    probs = []
    for p, r in zip(q, q[1:]+q[:1]):
        dot = F(p[0]*r[0]+p[1]*r[1], 25)
        probs.append((1-dot**2)/2)
    margin = probs[-1]-sum(probs[:-1])
    assert margin == F(63, 625)

    # ||B-I|| <= 2e by row sums. Both B^(1/2) and B^(-1/2)
    # differ from I by <= 2e/(1-2e). Normalization doubles this.
    # Every projected Gram entry changes by <= 2*eta. For equal-bit
    # probability 1-u-v+2uv-2|z|^2 the two diagonal partials are
    # bounded by one, and the last term changes by <= 4|delta z|.
    eta = 4*e/(1-2*e)
    return margin-4*12*eta


bounds = [check(n, F(1, d)) for n in range(7, 52, 2) for d in (4096, 10000)]
assert min(bounds) > F(1, 20)
print("Faithful odd cycles, path and perturbation checks", len(bounds),
      "least certified margin", min(bounds))
