"""Finite examples for the bounds in the paper. Run with Python 3, NumPy and assertions enabled.
These examples do not establish a global optimum.
"""
from fractions import Fraction as F
from math import sqrt, sinh, cosh, asin, acos, pi
import numpy as np

assert __debug__
rng=np.random.default_rng(261226)
def gaps(A):
    return sum(np.hypot((A[i,i]-A[2,2]).real,2*abs(A[i,2])) for i in range(2))
def triangle():
    # Convert a complex 3x3 compression to a real one with rank and corank two.
    tries=0
    for _ in range(800):
        l=rng.uniform(.0005,.9995,2)
        phi=rng.uniform(0,2*pi)
        Q=np.array([[np.cos(phi),-np.sin(phi)],[np.sin(phi),np.cos(phi)]])
        A=(Q*l)@Q.T
        def make(z,s=1,part=0):
            v=Q@(np.sqrt(l*(1-l))*z)*sqrt(s)
            p=s*((1-l)@(abs(z)**2))+(1-s)*part
            return np.block([[A,v[:,None]],[v.conj()[None,:],np.array([[p]])]])
        def balance(x,u):
            C=(A[0,0]-A[1,1])*(A[0,0]+A[1,1]-2*((1-l[0])*x+(1-l[1])*(1-x)))
            T=Q*np.sqrt(l*(1-l))
            return C+4*((T[0,0]**2-T[1,0]**2)*x+(T[0,1]**2-T[1,1]**2)*(1-x)
                        +2*(T[0,0]*T[0,1]-T[1,0]*T[1,1])*u)
        c=balance(0,0)
        a=balance(1,0)-c
        b=balance(0,1)-c
        # Take a line preserving the difference of squared gaps.
        d=np.hypot(a,b)
        direction=np.array([b,-a])/d if d>1.e-13 else np.array([1.,0.])
        for j in range(10):
            z=rng.normal(size=2)+1j*rng.normal(size=2)
            z/=np.linalg.norm(z)
            base=make(z)
            q=np.array([abs(z[0])**2-0.5,(z[0]*z[1].conjugate()).real])
            perp=q-(direction@q)*direction
            length=sqrt(max(0,.25-perp@perp))
            def gapvec(M):
                return np.hypot((M.diagonal()[:2]-M[2,2]).real,2*abs(M[:2,2]))
            vals=gapvec(base)
            assert gaps(base)+np.hypot(A[0,0]-A[1,1],2*A[0,1])<=2+1e-12
            candidates=[]
            for sign in (-1,1):
                x,y=perp+sign*length*direction
                H=make(np.array([sqrt(max(0,x+.5)),np.copysign(sqrt(max(0,.5-x)),y)]))
                ev=np.linalg.eigvalsh(H)
                assert np.isrealobj(H) and abs(ev[0])<1e-11 and abs(ev[-1]-1)<1e-11
                candidates.append(gapvec(H))
            assert max(min(v-vals) for v in candidates)>=-1e-8
            s=rng.random()
            for part in (0,1):
                assert gaps(make(z,s,part))<=(1-s)*gaps(make(z,0,part))+s*gaps(base)+1e-11
            tries+=1
    print("11 triangle ",tries,"complex cases compared with real boundary candidates.")

def square():
    # Test angular completion on cycle data from actual complex systems.
    # Test the two moves that preserve or improve the middle-alignment score.
    for _ in range(2500):
        U=np.linalg.qr(rng.normal(size=(6,4))+1j*rng.normal(size=(6,4)))[0]
        for i in (0,1):
            t=rng.random()
            U[:,i+2]=sqrt(t)*U[:,i]+sqrt(1-t)*U[:,i+2]
        assert np.max(abs(np.sum(U*np.roll(U.conj(),-1,axis=1),axis=0)))<1e-11
        for Z in (U[:3],U[3:]):
            Z=Z/np.linalg.norm(Z,axis=0)
            g=np.arccos(np.clip(abs(np.sum(Z*np.roll(Z.conj(),-1,axis=1),axis=0)),0,1))
            assert 2*max(g)<=sum(g)+1e-11
            lo=max(abs(g[0]-g[1]),abs(g[2]-g[3]))
            hi=min(g[0]+g[1],g[2]+g[3])
            assert lo<=hi+1e-11
            w=(lo+hi)/2
            for x,y in ((g[0],g[1]),(g[2],g[3])):
                G=np.array([[1,np.cos(x),np.cos(w)],[np.cos(x),1,np.cos(y)],[np.cos(w),np.cos(y),1]])
                assert np.min(np.linalg.eigvalsh(G))>=-1e-11
        a,b,c=rng.normal(size=(3,3))
        a,b,c=(z/np.linalg.norm(z) for z in (a,b,c))
        q=rng.uniform(.05,.98)
        a=a*sqrt(q)
        v=b*sqrt(rng.uniform(.05,.98))
        L=np.eye(3)+np.outer(v,v)/(1-v@v)
        z=c/sqrt(c@L@c)
        t=z@z
        h=np.hypot(t-q,2*(z@a))-t
        M=4*np.outer(a,a)-2*(q+h)*np.eye(3)+(q*q-h*h)*L
        assert abs(z@M@z)<1e-10 and a@M@a>=-1e-10
        d=(b@c)**2
        for u in (t,(1+t)/2):
            r=(1-u)/(1-u+d*u)
            assert abs(u*r*d-(1-u)*(1-r))<1e-11
    print("11 square  5,000 angle completions and 2,500 local quadratic and rescaling tests.")

if __name__=='__main__':
    triangle()
    square()
