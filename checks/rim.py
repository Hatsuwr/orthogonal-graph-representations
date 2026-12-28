"""Paper 11. Rational bracket and numerical examples of the weighted formula."""
from fractions import Fraction as Q
from math import sqrt,sin,cos,asin,pi
def poly(s):
    return (3-4*s)**2*((1-4*s)**2*(1-s)-s)-1
assert poly(Q("0.11288388921793"))>0>poly(Q("0.11288388921794"))
def residual(weights,tau):
    assert min(weights)==1 and tau>=0 and len(weights)%2==1 and len(weights)>=3
    A=sum(weights)
    B=max(A+tau,A+2*tau-1)
    inv=sum(1/w for w in weights)
    if tau*inv<=1:
        return B,A+tau
    l,h=0.,1.
    for _ in range(80):
        c=(l+h)/2
        a=sum(asin(c/w) for w in weights)
        if a>=pi/2 or c>tau*sin(a)*cos(a)/sqrt(1+sin(a)**2):
            h=c
        else:
            l=c
    angles=[asin(l/w) for w in weights]
    M=sum(w*cos(t) for w,t in zip(weights,angles))+tau*sqrt(1+sin(sum(angles))**2)
    return B,max(B,M)
def thresholds(weights):
    l,h=1.,1+1/sqrt(2)
    for _ in range(65):
        c=(l+h)/2
        b,m=residual(weights,c)
        if m>b:
            l=c
        else:
            h=c
    return 1/sum(1/w for w in weights),h
def run():
    prev=0.
    for n in (3,5,7,11,101):
        b,m=residual([1]*n,1)
        phi=n+2+m/2
        gain=(m-b)/2
        if n==3:
            assert abs(phi-7.071047205091509)<1e-12
        assert prev<gain<(sqrt(2)-1)/2
        prev=gain
        print("L=%d rank two %.10f gain %.10f"%(n,phi,gain))
    for w in ([1,1,1],[1,2,3],[1,2,7,4,9]):
        a,b=thresholds(w)
        assert 0<a<1<b<1+1/sqrt(2)
        for tau in (0,a/2,1,(1+b)/2,2):
            v,f=residual(w,tau)
            assert (v<f)==(a<tau<b)
        print("weights",w,"strict gap endpoints %.9f %.9f"%(a,b))
if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run()
