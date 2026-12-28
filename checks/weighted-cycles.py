"""Supplementary checks with Python 3.12 or newer. Use assertions."""
from fractions import Fraction as F
from itertools import product, combinations
from math import gcd, factorial as fac, cos, sin, asin, pi, sqrt, exp
from random import Random
if not __debug__: raise RuntimeError("Enable assertions.")
rng=Random(112713)

def cycles():
    cases=0
    for h in range(4,24,2):
        for w in [[1]*(h-1),[h-1]*(h-1),[h]*(h-1)]+[
                [rng.randrange(1,2*h+1)for _ in range(h-1)]for i in range(20)]:
            S=sum(F(1,j)for j in w)
            if S<=1:
                for trial in range(20):
                    t=[rng.random()for x in w];a=[v*pi/(sum(t)+.1)for v in t]
                    assert 1-cos(sum(a))<=sum(x*(1-cos(y))for x,y in zip(w,a))+1e-11
            else:
                lo,hi=0.,pi
                for _ in range(74):
                    q=(lo+hi)/2
                    if sum(asin(sin(q)/v)for v in w)>q:lo=q
                    else:hi=q
                q=(lo+hi)/2
                u=[asin(sin(q)/v) for v in w]
                assert abs(q-sum(u))<1e-10
                f=(1-cos(q)-sum(v*(1-cos(z))for z,v in zip(u,w)))/4
                assert f>0
                if max(w)==1:assert abs(4*f-h*cos(pi/h)+h-2)<1e-11
                # Evaluate the actual projection probabilities in R^4.
                rays=[];t=0.
                for i in range(h):
                    c=cos(t/2)/sqrt(2);s=sin(t/2)/sqrt(2);z=(-1)**i
                    rays.append((c,s,z*c,z*s))
                    if i<h-1:t+=u[i]
                def loss(x,y):
                    p=sum(a*a for a in x[:2]);q=sum(a*a for a in y[:2])
                    assert abs(sum(a*b for a,b in zip(x,y)))<1e-12
                    return 1-p-q+2*p*q-2*sum(a*b for a,b in zip(x[:2],y[:2]))**2
                assert abs(f-loss(rays[0],rays[-1])+sum(w[i]*loss(rays[i],rays[i+1])for i in range(h-1)))<1e-10
            cases+=1
    print('11 weighted cycle tests, floating point',cases)

cycles()
