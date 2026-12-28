"""Tests the spectral bounds over real and complex inputs, then tests membership in the convex hull of the allowable sets by linear programming. Only vertex probabilities are prescribed."""
from itertools import product
from math import pi, sqrt
from functools import lru_cache
from scipy.optimize import linprog
import numpy as np

if not __debug__: raise RuntimeError("Enable assertions")
rng=np.random.default_rng(261227)

def inf(x):return np.max(np.abs(x),axis=-1)
@lru_cache(None)
def poly(n,k,l):
    def colors(bits):
        # Minimum edge cover of the chosen vertices on an odd cycle.
        if all(bits):return (n+1)//2
        a=bits.index(0)
        return sum((len(t)+1)//2 for t in ''.join(map(str,bits[a:]+bits[:a])).split('0'))
    b=[x for x in product([0,1],repeat=n) if colors(x)<=k and colors([1-t for t in x])<=l]
    return np.vstack([np.array(b).T,np.ones(len(b))])
def p11():
    spectra=hulls=0
    for n in [5,7,9,11,13,15,23,31]:
        for trial in range(320):
            a=rng.uniform(.1,1,n)
            if trial==0:a[:]=1
            elif trial%3==0:a=a*np.exp(1j*rng.uniform(-pi,pi,n))
            elif trial%3==1:a[rng.integers(n)]=0
            U=np.diag(a[:-1],1);U[n-1,0]=a[-1]
            A=U+U.T.conj()
            val,W=np.linalg.eigh(A)
            assert val[-1]+val[-2]+2*val[0] <= 1e-11
            assert val[-2]+val[0]<=1e-11
            spectra+=1
            if n>11 or trial>=14: continue
            t=1-val/val[0]
            d=sum(t>1e-9)
            X=np.sqrt(t[-d:])[:,None]*W[:,-d:].T.conj()
            if not trial:
                assert d==n-2 and sum(abs(X[-1])**2)>2+1e-4
            if trial%2:
                u,_=np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))
                X=u@X
            for k in range(2,d-1):
                p=np.sum(abs(X[-k:])**2,axis=0)
                H=poly(n,k,d-k)
                z=linprog(np.zeros(H.shape[1]),A_eq=H,b_eq=np.r_[p,1.],method='highs')
                assert z.success and inf(H@z.x-np.r_[p,1.])<1e-6
                hulls+=1
    print('11  cycle spectra',spectra,'two-palette convex hull LPs',hulls,flush=True)

if __name__=='__main__':
    p11()
