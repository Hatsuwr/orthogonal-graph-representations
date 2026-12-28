"""Exact path cofactors, followed by real and complex floating-point diagnostics.
These examples do not certify the analytic inequality or the equality classification."""
from fractions import Fraction as R
import numpy as np
assert __debug__
e=R(1,5)
D=[R(1),R(1)]
for j in range(2,299):
    D.append(D[-1]-e**2*D[-2])
assert min(D)>0
orders=range(7,302,2)
for n in orders:
    m=n-4
    A=D[m-1]/D[m]
    beta=(-e)**(m-1)/D[m]
    assert 0<A<2 and beta>0
    s2=beta**2/(A*(2-A)+2*beta**2)
    assert 0<s2<R(1,2)
    C=1/(1-s2)
    t2=(2-A)/C
    q2=(2-C)/A
    assert t2>0 and q2>0 and A+t2*C==C+q2*A==2
    assert beta**2*q2==s2*t2*C**2
print("Exact path orders",len(orders),"from",orders.start,"to",orders[-1])
def margin(K,U):
    B=U.conj().T @ K @ U
    def eq(i,j):
        a,b=B[i,i].real,B[j,j].real
        return 1-a-b+2*a*b-2*abs(B[i,j])**2
    h=U.shape[1]
    return eq(0,h-1)-sum(eq(i,i+1) for i in range(h-1))
def control(h):
    U=np.zeros((4,h))
    for j in range(h):
        a=j*np.pi/(2*h)
        b=2*(j%2)
        U[b:b+2,j]=[np.cos(a),np.sin(a)]
    return U
def maximum(h):
    return (h*np.cos(np.pi/h)-(h-2))/4
rng=np.random.default_rng(9711)
tests=0
frames=0
for complexdata in (False,True):
    def normal(*shape):
        v=rng.normal(size=shape)
        if complexdata:v=v+1j*rng.normal(size=shape)
        return v
    for h in range(4,34,2):
        U=control(h)
        K=np.kron(np.ones((2,2)),np.eye(2))/2
        W=np.linalg.qr(normal(4,4))[0]
        U=W @ U
        if complexdata:U*=np.exp(1j*normal(h).real)
        assert abs(margin(W@K@W.conj().T,U)-maximum(h))<1.e-12
        frames+=1
    for h in range(4,16,2):
        for j in range(200):
            dim=4+j%4
            # The final ray is orthogonal to both the previous and first ray.
            U=normal(dim,h)
            for i in range(h):
                if i:
                    A=U[:,[i-1,0]] if i==h-1 else U[:,[i-1]]
                    A=np.linalg.qr(A)[0]
                    U[:,i]-=A @ (A.conj().T @ U[:,i])
                U[:,i]/=np.linalg.norm(U[:,i])
            assert max(abs(np.vdot(U[:,i-1],U[:,i])) for i in range(h))<=1.e-12
            B=np.linalg.qr(normal(dim,dim))[0]
            lam=rng.integers(2,size=dim) if j%2 else rng.random(dim)
            K=(B*lam) @ B.conj().T
            assert margin(K,U)<=maximum(h)+1.e-11
            tests+=1
print("Real and complex attaining frames",frames,"even lengths 4 through 32")
print("Random contractions and projections",tests,"even lengths 4 through 14")
