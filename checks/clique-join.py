"""The marked-join check evaluates 40 joint basis probabilities using exact rational determinants and two bases on the second factor. It verifies the null-space conditioning and the joint count and pattern mixture in Proposition 15."""
from math import prod
from fractions import Fraction as F
from itertools import combinations
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Enable Python assertions")

def det(M):
    n=len(M)
    if n==0:return F(1)
    return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in M[1:]]) for j,x in enumerate(M[0]))
def tr(A):return list(map(list,zip(*A)))
def mm(A,B):return [[sum(a*b for a,b in zip(x,y)) for y in tr(B)] for x in A]
def choose(A,I):return [A[i] for i in I]
def power_set(n):
    for k in range(n+1):yield from combinations(range(n),k)
def null(A,n):
    A=[list(map(F,r)) for r in A]
    piv=[]
    for j in range(n):
        i=len(piv)
        tmp=next((t for t in range(i,len(A)) if A[t][j]),None)
        if tmp is None:continue
        piv.append(j);A[i],A[tmp]=A[tmp],A[i]
        A[i]=[x/A[i][j] for x in A[i]]
        for t in range(len(A)):
            if i!=t:A[t]=[u-A[t][j]*v for u,v in zip(A[t],A[i])]
    return [[-A[piv.index(i)][j] if i in piv else F(i==j) for j in range(n) if j not in piv] for i in range(n)]
def join():
    # Noncoordinate cliques, distinct eigenvalues, two rotated bases for the second factor.
    U=[[F(2,3)-(i==j) for j in range(3)] for i in range(3)]
    V=[[F(3,5),F(4,5),0],[F(-4,5),F(3,5),0],[0,0,1]]
    a=[F(3,5),F(5,13),F(8,17)];b=[F(4,5),F(12,13),F(15,17)]
    def scale(U,a):return [[x*y for x,y in zip(row,a)] for row in U]
    A=scale(U,a);laws=[];cases=0
    for base in [V,mm(U,V)]:
        B=scale(base,b)
        assert mm(tr(A+B),A+B)==[[i==j for j in range(3)] for i in range(3)]
        local=defaultdict(F)
        for S in power_set(3):
            table={T:det(choose(A,S)+choose(B,T))**2 for T in combinations(range(3),3-len(S))}
            mass=sum(table.values());assert mass>0
            # Conditional minors on the null space of the occupied rows.
            Cmat=mm(B,null(choose(A,S),3))
            check={T:det(choose(Cmat,T))**2 for T in table}
            norm=sum(check.values())
            assert all(check[T]*mass==norm*table[T] for T in table)
            spectral=F(0)
            for I in combinations(range(3),len(S)):
                w=prod(v*v if i in I else 1-v*v for i,v in enumerate(a))
                spectral+=w*det([[U[i][j] for j in I] for i in S])**2
            assert mass==spectral
            local[len(S),tuple(j for j in S if j<2)]+=spectral
            cases+=len(table)
        assert sum(local.values())==1
        laws.append(local)
    assert laws[0]==laws[1]
    print(cases,'exact joint basis probabilities with conditional minor and compression identities')

if __name__ == "__main__":
    join()
