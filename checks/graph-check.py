"""Exact four-vertex test for the proposed rounding corollary. Python 3.10+."""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache

# The poset compares i < j if j - i >= 2. Its incomparability graph is a path.
U = [(1,0,0),(0,1,0),(3,0,4),(12,20,-9)]
normal = [3,4,4]
E = [[4,0],[0,1],[-3,-1]]
n, d, k = 4, 3, 2
V = range(n)
I = [[int(i == j) for j in range(d)] for i in range(d)]
words = list(product((0,1), repeat=n))
def mul(A,B):
    return [[sum(u*v for u,v in zip(row,col)) for col in zip(*B)] for row in A]

def det(A):
    return A[0][0]*A[1][1]-A[0][1]*A[1][0]

def dot(u,v):
    return sum(a*b for a,b in zip(u,v))

assert all(dot(a,b)==0 for a,b in zip(U,U[1:]))
assert dot(U[0],U[2]) != 0 and dot(U[0],U[2])**2 < dot(U[0],U[0])*dot(U[2],U[2])
R = [[[F(x*y,dot(u,u)) for y in u] for x in u] for u in U]
Et = list(zip(*E))
den = det(mul(Et,E))
p = tuple(1-F(dot(normal,u)**2,dot(normal,normal)*dot(u,u)) for u in U)

@lru_cache(None)
def f(x):
    A=I
    for r,t in zip(R,x):
        A=mul(A,[[a+(t-1)*b for a,b in zip(row,s)] for row,s in zip(I,r)])
    return det(mul(Et,mul(A,E)))/den

c={b:sum((-1)**(sum(b)-sum(t))*f(t) for t in words
         if all(i<=j for i,j in zip(t,b))) for b in words}
c={b:y for b,y in c.items() if y}
assert sum(c.values())==1 and min(c.values())<0
assert all(sum(y*b[i] for b,y in c.items())==p[i] for i in V)
for b in c:
    assert all(2-(d-k)<=x+y<=k for x,y in zip(b,b[1:]))

def top(w):
    scores={}
    for b,y in c.items():
        j=dot(b,w)
        scores[j]=scores.get(j,0)+y
    j=max(i for i,v in scores.items() if v)
    assert j>=dot(w,p)
    return j,j<max(scores)

def coeff(values,r):
    # values are sampled at 1,...,N. Exact Lagrange interpolation.
    ans=F(0)
    for i,y in enumerate(values,1):
        poly=[F(1)]
        for j in range(1,len(values)+1):
            if i==j:
                continue
            poly=[(a-j*b)/(i-j) for a,b in zip([F(0)]+poly,poly+[F(0)])]
        ans+=y*poly[r]
    return ans

def oracle(w,interpolate=False):
    goal,_=top(w)
    C=sum(max(0,-x) for x in w)
    W=sum(map(abs,w))
    def check(prefix):
        h=len(prefix)
        total=sum(a for b,a in c.items() if b[:h]==prefix and dot(w,b)==goal)
        if interpolate:
            vals=[]
            for z in range(1,W+2):
                x=[F(z)**a for a in w]
                # Degree in t is at most the number of forced ones.
                samples=[(z**C)*f(tuple(x[i]*(t*prefix[i] if i<h else 1) for i in V))
                         for t in range(1,sum(prefix)+2)]
                vals.append(coeff(samples,sum(prefix)))
            assert coeff(vals,goal+C)==total
        return total
    b=()
    assert check(b)
    for i in V:
        left=check(b+(0,))
        right=check(b+(1,))
        assert left+right==check(b)
        b+=(0 if left else 1,)
    assert c[b] and dot(w,b)>=dot(w,p)
    return b

weights=list(product(range(-2,3),repeat=n))
drops=[w for w in weights if top(w)[1]]
assert (-1,0,1,0) in drops
for w in weights:
    oracle(w)
print("p",p,"signed coefficients",c)
print("mixed-weight tests",len(weights),"highest score canceled",len(drops))
for w in [(0,0,0,0),(2,-3,1,2),(-1,0,2,-2),(1,1,1,1),(-2,-1,-1,-2),(-1,0,1,0)] + drops[:2]:
    print("exact prefix interpolation",w,oracle(w,True))

T=800
counts=[0]*n
for j in range(T):
    w=tuple(round(j*p[i]-counts[i]) for i in V)
    b=oracle(w)
    counts=[a+v for a,v in zip(b,counts)]
    assert sum(((j+1)*p[i]-counts[i])**2 for i in V)<=2*n*(j+1)
errors=[abs(F(a,T)-b) for a,b in zip(counts,p)]
assert max(errors)<=F(1,10)
print("list size",T,"counts",counts,"max error",max(errors))
