"""Exact graph checks for the cap change and the join example."""
from fractions import Fraction as F
from itertools import combinations
if not __debug__:
    raise RuntimeError("Enable assertions")
for d in range(2,5):
    n=d*d
    marks=sum(1<<((d+1)*j) for j in range(d))
    win=(1<<d)-1
    # Background 1/100 on all vertices. Numerators have common denominator 100*n.
    best={}
    for x in range(1<<n):
        counts=[((x>>i)&win).bit_count() for i in range(n-d+1)]
        wt=x.bit_count()+99*d*(x&marks).bit_count()
        for c in (d,d+1):
            for k in range(1,d):
                if max(counts)<=k and d-min(counts)<=c-k:
                    best[c,k]=max(best.get((c,k),0),wt)
    for k in range(1,d):
        assert best[d,k]==100*d*k
        assert best[d+1,k]==99*n+d*k
        print('d, k, exact captures at d and d+1:',d,k,F(best[d,k],100*n),F(best[d+1,k],100*n))
windows=0
for d in range(2,41):
    for k in range(1,d):
        b=[int(min(i,d-k)<=j<min(i,d-k)+k) for i in range(d) for j in range(d)]
        assert sum(b)==d*k and all(b[j*(d+1)] for j in range(d))
        count=sum(b[:d])
        assert count==k
        windows+=1
        for i in range(d,len(b)):
            count+=b[i]-b[i-d]
            assert k-1<=count<=k
            windows+=1
print('Consecutive windows in sharp constructions through d=40:',windows)
E=set(combinations(range(3),2))|{(i,3+j) for i in range(3) for j in range(3) if i!=j}
edges=sorted(set(combinations(range(6),2))-E)
count=0
for mask in range(1<<len(edges)):
    arcs={(a,b) if mask>>i&1 else (b,a) for i,(a,b) in enumerate(edges)}
    if all((u,w) in arcs for u,v in arcs for a,w in arcs if a==v):
        count+=1
assert count==0
E|={(i,j) for i in range(6) for j in (6,7)}
for mask in range(256):
    deleted=[i for i in range(8) if mask>>i&1]
    if set(combinations(deleted,2))<=E:
        rest=set(range(8))-set(deleted)
        connected={min(rest)}
        for i in range(8):
            connected|={v for v in rest for u in connected if (min(u,v),max(u,v)) in E}
        assert connected==rest
assert {(i,j) for i in (3,4) for j in (6,7)}<=E and (3,4) not in E and (6,7) not in E
print('Complement of the sun: 0 transitive orientations among 64. Join: induced 4-cycle, no clique separator.')
