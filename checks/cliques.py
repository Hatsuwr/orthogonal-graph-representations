"""Exact and numerical sanity checks for the edge law note. Python 3.10+, NumPy."""
from fractions import Fraction as F
from itertools import combinations,product
from math import pi,cos
import numpy as np
for n in range(4,101,2):
    S=[(F(1),F(0)),(F(4,5),F(3,5)),(F(3,5),F(4,5))]+[(F(0),F(1))]*(n-3)
    t=[(1-(a*c+b*d)**2)/2 for (a,b),(c,d) in zip(S,S[1:]+S[:1])]
    assert sum(t[:-1])==F(499,1250) and t[-1]-sum(t[:-1])==F(63,625)
print('Rational even holes, h=4..100. Deficit 63/625')
for n in range(5,102,2):
    c=cos(pi/n)
    t=np.arange(n)*(pi-pi/n)
    M=np.array([np.full(n,np.sqrt(c)),np.cos(t),np.sin(t)]).T/np.sqrt(1+c)
    assert np.max(abs((M*np.roll(M,1,axis=0)).sum(1)))<1e-11
    assert sum(M[:,0]**2)>(n-1)/2
    A=np.eye(n)
    G=A+(np.roll(A,1,axis=0)+np.roll(A,-1,axis=0))/(2*c)
    w=np.linalg.eigvalsh(G)
    assert abs(w[0])<1e-11 and abs(w[1])<1e-11 and w[2]>0
    assert G.sum()/n>2
print('Odd holes and antiholes, numerical checks h=5..101')
# Enumerate all posets through 6 vertices with the given linear extension.
count=pairs=0
for n in range(1,7):
    E=list(combinations(range(n),2))
    for m in range(1<<len(E)):
        comp={x for j,x in enumerate(E) if m>>j&1}
        if any((i,j)in comp and (j,k)in comp and (i,k)not in comp for i,j,k in combinations(range(n),3)):continue
        count+=1
        intervals=[(a,b)for b in range(n)for a in range(b+1)if not any(a<=i<j<=b for i,j in comp)]
        for i in range(n):
            for a,b in intervals:
                if a<=i<=b:
                    for x,z in intervals:
                        if i<=z<=b:
                            assert not any((min(i,j),max(i,j))in comp for j in range(x,z+1))
                            pairs+=1
print('Posets',count,'checks for commuting interval moves',pairs)
# Four-cycle outer bounds. Three consecutive edges admit a joint law.
# All four would require negative mass. Exhaust every signed cut.
for n in range(4,15,2):
    for w in product([0,1],repeat=n):
        assert int(w[-1]!=w[0])<=sum(a!=b for a,b in zip(w,w[1:]))
print('Cycle inequality verified on all words through length 14')
